import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s27005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451723) (lf 57349) (lf 57349)) (node (lf 6778363941) (lf 864785693569187884) (lf 6778363941) (lf 6778363941)) (node (lf 990904631520952460) (lf 1008918473160163404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 8781397864592202580000) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479126669) (lf 102263910219834) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 123151745351732) (lf 4228259887) (lf 4228259887)) (node (lf 12691900403601495457864) (lf 765696606900404250) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244303) (lf 909828291207708714) (lf 3244303) (lf 3244303))) (node (node (lf 10537312389) (lf 123154631229526) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 5772050486) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 6375612447) (lf 9150422815860589019164) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 860233) (lf 7969885233938512265236) (lf 860233) (lf 860233)) (lf 3441003))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 15436464295) (lf 9150503889449974857772) (lf 15436464295) (lf 15436464295)) (node (lf 13893198023) (lf 119852807929940) (lf 13893198023) (lf 13893198023)) (node (lf 9445854496202495295672) (lf 7010528450110397169700) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 647179) (lf 1116998268757737483) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 119852807929908) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 1103509466550960216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8560199074089963962416) (lf 3244315) (lf 3244315))) (node (node (lf 14564139157) (lf 123152416636939) (lf 14564139157) (lf 14564139157)) (node (lf 35738356244511) (lf 1026943867054456886) (lf 35738356244511) (lf 35738356244511)) (node (lf 13134604255219359170596) (lf 999900281742016524) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3195211)) (node (node (lf 14966841503) (lf 8412634117704157593628) (lf 14966841503) (lf 14966841503)) (node (lf 125358017388738) (lf 8265123235300205346880) (lf 125358017388738) (lf 125358017388738)) (node (lf 15906480301) (lf 7453250300183650320406) (lf 15906480301) (lf 15906480301)) (lf 3408249))) (node (node (node (lf 1613957) (lf 123154631229492) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 8486511174787770613804) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 1008926169741606998) (lf 6107603027) (lf 6107603027)) (node (lf 17248805055) (lf 8560181053094384680996) (lf 17248805055) (lf 17248805055))) (node (node (lf 3288473613) (lf 7114129419) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 1117018059967332404) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034719) (lf 8781316788803793485836) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424553) (lf 1071984267011932264) (lf 3424553) (lf 3424553))) (node (node (lf 120409073885339) (lf 774704901304713244) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047604256) (lf 102260353335354) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 56631493189671) (lf 6272586620770541846548) (lf 56631493189671) (lf 56631493189671)) (lf 3424599)) (node (node (lf 12953329823) (lf 1008892085552283676) (lf 12953329823) (lf 12953329823)) (node (lf 126457663250626) (lf 1035940071326974024) (lf 126457663250626) (lf 126457663250626)) (node (lf 958515) (lf 7453205266386399789082) (lf 958515) (lf 958515)) (lf 9328574471))) (node (node (node (lf 614411) (lf 9328820278) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 102259413696564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 9150612001129799385178) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 8560145025396877279270) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 112155286896694) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018337) (lf 7969687071156861091852) (lf 53332690018337) (lf 53332690018337)) (lf 3424565)) (node (node (lf 88521223397517) (lf 1035913683047710748) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1008908578226700346) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 828753600833699860) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 11208532131) (lf 94563637575724) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1008926169741606984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763)) (lf 85767678558219)))) (node (node (node (node (lf 155655) (lf 94563637493771) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 94563771940908) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 8265123241897275113548) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2039929) (lf 909828290536620064) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 1026922978950807610) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 136347495497780) (lf 7449468971) (lf 7449468971)) (node (lf 16644833497) (lf 1103500666297057306) (lf 16644833497) (lf 16644833497)) (node (lf 3195157) (lf 7969903260431649685546) (lf 3195157) (lf 3195157))) (node (node (lf 10256777031044682629126) (lf 136348770959446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221082) (lf 7114227766) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181459491) (lf 828755799320117260) (lf 7181459491) (lf 7181459491)) (lf 3522881)) (node (node (lf 4228112407) (lf 864776896133988380) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 105558888316992) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638249700) (lf 828747003898052630) (lf 15638249700) (lf 15638249700)) (lf 3375473))) (node (node (node (lf 1597603) (lf 105557411659787) (lf 1597603) (lf 1597603)) (node (lf 1333122667527847972) (lf 1026915279752036396) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040714439) (lf 136347495612500) (lf 16040714439) (lf 16040714439)) (node (lf 2105565) (lf 828759099465662500) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 9328820296) (lf 1302673) (lf 1302673)) (node (lf 401453) (lf 136347495612468) (lf 401453) (lf 401453)) (node (lf 999920078253801626) (lf 6051198665889813790732) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 1044939579503476798) (lf 3440925) (lf 3440925))) (node (node (lf 1777849) (lf 1035953265466703883) (lf 1777849) (lf 1777849)) (node (lf 34638576148511) (lf 1035953265466703926) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474425509) (lf 7453367388276404027404) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)) (node (node (lf 35736342732817) (lf 981870486714220572) (lf 35736342732817) (lf 35736342732817)) (node (lf 125358017388676) (lf 9150566950839874437184) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449960527) (lf 972878684648833046) (lf 7449960527) (lf 7449960527)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 126453166161972) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654346) (lf 9150620983040286703660) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107586579) (lf 1026943867054456918) (lf 6107586579) (lf 6107586579)) (node (lf 140753999085790) (lf 7305703377987562766374) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 401425) (lf 136348770959432) (lf 401425) (lf 401425)) (node (lf 3557187619) (lf 102259413696566) (lf 3557187619) (lf 3557187619)) (node (lf 105784551419033653416149022) (lf 6272568601973985820684) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 8781695125257353756746) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 7527046286976412385308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 1035930175722291258) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 7305604288900155785236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681)) (node (node (lf 15100813469) (lf 1116978477548781596) (lf 15100813469) (lf 15100813469)) (node (lf 7047028807) (lf 119852807913544) (lf 7047028807) (lf 7047028807)) (node (lf 811091) (lf 6493992588950267789338) (lf 811091) (lf 811091)) (lf 85771235524636))) (node (node (node (lf 1663115) (lf 119856096297014) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 105558753935412) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 1026943867457142880) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 7453376409769309945894) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 119856096297044) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 123151745351734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123710025212121) (lf 7231844329804901122060) (lf 123710025212121) (lf 123710025212121)) (lf 3359031)) (node (node (lf 103914654638221) (lf 918820090991263772) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570617411) (lf 1116994970223198266) (lf 5570617411) (lf 5570617411)) (node (lf 7047274597) (lf 8560036929110215540756) (lf 7047274597) (lf 7047274597)) (lf 3391845)) (node (node (lf 11476983971) (lf 94565113970732) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1117012562409111624) (lf 1679437) (lf 1679437)) (node (lf 991349) (lf 909828290133966874) (lf 991349) (lf 991349)) (lf 1008892084880637963)))) (node (node (node (node (lf 286739) (lf 981879286095626284) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 1035922479140896812) (lf 125355869642914) (lf 125355869642914)) (node (lf 778319) (lf 8412724216084984234060) (lf 778319) (lf 778319)) (node (lf 1693419988130267224) (lf 8560172043696106668064) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 1026932871938015284) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275482) (lf 792724801734443046) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 999900284157935664) (lf 3162391) (lf 3162391))) (node (node (lf 1237141) (lf 1035947767908483083) (lf 1237141) (lf 1237141)) (node (lf 12685107373) (lf 125351037157430) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363)) (lf 3227973)) (node (node (lf 10805829783) (lf 85767544700956) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 1035933474257272896) (lf 46734412128261) (lf 46734412128261)) (node (lf 61030076801099) (lf 6272631657866327261206) (lf 61030076801099) (lf 61030076801099)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 112155286732811) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 1008900880974135340) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510190665) (lf 1117012562409111636) (lf 6510190665) (lf 6510190665)) (node (lf 2007229) (lf 7969786163542802956324) (lf 2007229) (lf 2007229))) (node (node (lf 1433739) (lf 123151745351687) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 119853881704500) (lf 4362477585) (lf 4362477585)) (node (lf 14832853197) (lf 828743704692031500) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 1044943977549987910) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575583) (lf 1117019159478976566) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 7969903243938975268876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375445)) (node (node (lf 10625756950164884652048) (lf 1008892084881113116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151012419) (lf 9150611986836148224064) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911023) (lf 7969885235038023893014) (lf 16040911023) (lf 16040911023)) (lf 3375485))) (node (node (node (lf 319495) (lf 136347495333899) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 112155286749236) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 1035953265466703958) (lf 46734814781461) (lf 46734814781461)) (node (lf 135255903944894) (lf 882806693175001126) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1319057) (lf 981896878281670732) (lf 1319057) (lf 1319057)) (node (lf 3959840803) (lf 105557948629046) (lf 3959840803) (lf 3959840803)) (node (lf 15101321435) (lf 6125012663782550487052) (lf 15101321435) (lf 15101321435)) (lf 3375405)) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 9150503897146556252218) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 828750302298767380) (lf 131407277777095) (lf 131407277777095)) (lf 3473755)) (node (node (lf 15100813457) (lf 981879282806980652) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7114227784) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 828753601236353050) (lf 2023669) (lf 2023669)) (lf 837755301926486044))) (node (node (node (lf 24740957888517) (lf 9329000502) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 1026926274868150324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348809) (lf 9150621013826612281444) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 8560199068592405823526) (lf 3178765) (lf 3178765))) (node (node (lf 29139004465171) (lf 7114227723) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576050203) (lf 136347495497782) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564942040) (lf 6272631652368769122316) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359035)) (node (node (lf 8117414157133615939732) (lf 1026906483658768412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624713411) (lf 981890277923422272) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 7453277320681902964756) (lf 8121032807) (lf 8121032807)) (lf 3539301)) (node (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 5167947789) (lf 1117015860944044104) (lf 5167947789) (lf 5167947789)) (node (lf 2040053) (lf 7305793443383040573466) (lf 2040053) (lf 2040053)) (lf 1116978477548142599)))) (node (node (node (node (lf 1204357) (lf 1035922479140667403) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 918828887755554860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1026932872340865100) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812360920) (lf 7453232293481722200100) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 253969) (lf 105558888153099) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 123151745450036) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350219) (lf 1044931878425788464) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 7969876242132420296752) (lf 3293463) (lf 3293463))) (node (node (lf 1319061) (lf 1117012563684425818) (lf 1319061) (lf 1319061)) (node (lf 12684992669) (lf 1026940568519524406) (lf 12684992669) (lf 12684992669)) (node (lf 57731139264581) (lf 7969786150348663422988) (lf 57731139264581) (lf 57731139264581)) (lf 3227975)) (node (node (lf 12819095707) (lf 1026906483658915868) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1008911876090413120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545428901930) (lf 7453232285785140805654) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473779))) (node (node (node (lf 4630814725) (lf 5771788299) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 8486484153190006341676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 794697) (lf 1117015860944044116) (lf 794697) (lf 794697)) (node (lf 1153055660864929980) (lf 7305793448880598712356) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1695919) (lf 125351037042699) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 123152416636980) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832738461) (lf 7453151215494289850380) (lf 14832738461) (lf 14832738461)) (node (lf 3326241) (lf 1044946176573243466) (lf 3326241) (lf 3326241))) (node (node (lf 102815008792731) (lf 1117019159478976523) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 5682272796012252938260) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 10625756967207516209168) (lf 8486484144393913319452) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13826056386) (lf 112155958018120) (lf 13826056386) (lf 13826056386)) (node (lf 860209) (lf 828750302701420570) (lf 860209) (lf 860209)) (lf 3473789))) (node (node (node (lf 1138699) (lf 4832280583) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 123151745204276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308434414017740820) (lf 136347495776342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018081) (lf 999900283486847014) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 112157300195339) (lf 1812111379) (lf 1812111379)) (node (lf 102266595197074) (lf 981890277923356726) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070879) (lf 7010456379322219577356) (lf 14967070879) (lf 14967070879)) (lf 3506477)) (node (node (lf 1279039888305635348) (lf 85766739230748) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595480224) (lf 1116994970223034426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394310) (lf 7453205263087864905748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 1335331) (lf 94565113954348) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 125351037157448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 6494019610548032061466) (lf 2023651) (lf 2023651)) (lf 918820090991050763))) (node (node (node (lf 81000833945388945089052676) (lf 102263910105146) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 112155286896692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769429) (lf 1103472078054785036) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 8781695105466144456742) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122309) (lf 136348770959444) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814563866) (lf 1008918473160097846) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564909216) (lf 7453223273088327909388) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522875)) (node (node (lf 1302559) (lf 7527109337371195686940) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 105560230395968) (lf 14161600707) (lf 14161600707)) (node (lf 860261) (lf 1044936278552674324) (lf 860261) (lf 860261)) (lf 3457383)) (node (node (lf 6778298403) (lf 864785692227010604) (lf 6778298403) (lf 6778298403)) (node (lf 121509793849485) (lf 126450951569480) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 8560027928508030550048) (lf 8121147479) (lf 8121147479)) (lf 94567328546860))))) (node (node (node (node (node (lf 155653) (lf 94567328710700) (lf 155653) (lf 155653)) (node (lf 3557072901) (lf 9150449846254446313516) (lf 3557072901) (lf 3557072901)) (node (lf 1062962225558880396) (lf 1117004865827668044) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040055) (lf 828755800662294560) (lf 2040055) (lf 2040055))) (node (node (lf 112711552868493) (lf 981886979388424203) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 125351037042740) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987498056) (lf 1103475377529241626) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260687) (lf 999900283755282474) (lf 3260687) (lf 3260687))) (node (node (lf 85771907383428) (lf 126450683002891) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 119852807913526) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 7453232280287582666764) (lf 7181492323) (lf 7181492323)) (lf 3440961)) (node (node (lf 2080595991) (lf 864776895194464284) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 8412634137495366893632) (lf 46734412128323) (lf 46734412128323)) (node (lf 136904835916005) (lf 5903651740395191353366) (lf 136904835916005) (lf 136904835916005)) (lf 3457387))) (node (node (node (lf 1597579) (lf 3624304651) (lf 1597579) (lf 1597579)) (node (lf 3288653861) (lf 94563772039212) (lf 3288653861) (lf 3288653861)) (node (lf 14966972619) (lf 123151745466452) (lf 14966972619) (lf 14966972619)) (node (lf 3113076) (lf 7231889378995314442276) (lf 3113076) (lf 3113076))) (node (node (lf 647199) (lf 112155286896647) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 123151745466420) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 8781560002974881234992) (lf 3277083) (lf 3277083))) (node (node (lf 1515681) (lf 123154631311456) (lf 1515681) (lf 1515681)) (node (lf 35738356211759) (lf 1035951066443415606) (lf 35738356211759) (lf 35738356211759)) (node (lf 107598678058756990325784612) (lf 1044936278015803404) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342667)) (node (node (lf 1318945) (lf 8486421093999130017820) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 8412697187890150195264) (lf 112163408068740) (lf 112163408068740)) (node (lf 130307430383788) (lf 7453277321781414592534) (lf 130307430383788) (lf 130307430383788)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 125351036878859) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 1008900881645305900) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933443) (lf 1035947767908483158) (lf 5704933443) (lf 5704933443)) (node (lf 16577847519) (lf 828755801064947750) (lf 16577847519) (lf 16577847519))) (node (node (lf 139277) (lf 9329000520) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 126450951569460) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 5682272791614206427148) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457321) (lf 8781623064364780814404) (lf 3457321) (lf 3457321))) (node (node (lf 102815008776339) (lf 774704901438930972) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926222913568) (lf 981886979388538938) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780423) (lf 828747003763834900) (lf 65428391780423) (lf 65428391780423)) (lf 3178841)) (node (node (lf 123708011454623) (lf 9150593952646429409308) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528773) (lf 112157300195400) (lf 4899528773) (lf 4899528773)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947)) (lf 774704900767711243))) (node (node (node (lf 1155211) (lf 5771804683) (lf 1155211) (lf 1155211)) (node (lf 1351106279510409228) (lf 1008908577555300404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641372183) (lf 9150621008329054142554) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8781505954281794551846) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 5772050443) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 5637734454) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338081) (lf 6272613637970259607564) (lf 6510338081) (lf 6510338081)) (lf 3473717)) (node (node (lf 103914386186381) (lf 1116978477548339228) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 9150593969139103825978) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 7231871355800711905300) (lf 7047274597) (lf 7047274597)) (lf 3514795)) (node (node (lf 11476967587) (lf 94563771793452) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1026940568519524424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 8191120065332397817882) (lf 1728691) (lf 1728691)) (lf 85771235803164)))) (node (node (node (node (lf 286727) (lf 94567328809004) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 981879282807144492) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 8412697194487219961932) (lf 1695823) (lf 1695823)) (node (lf 13872496543863466164312) (lf 1044936279357980704) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112711552966797) (lf 1035930175722176523) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 112155823800372) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 999883787524096026) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 8191264189316566958122) (lf 3227925) (lf 3227925))) (node (node (lf 10256777044239291965446) (lf 1008926169741606923) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855787295844155546) (lf 136347495596086) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504023779) (lf 7010528436916257636364) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 6375596055) (lf 8265006121918684200988) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 981890277923520576) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 7453178242589612261398) (lf 136355080093924) (lf 136355080093924)) (lf 3408241))) (node (node (node (lf 873787397950750852) (lf 4832264199) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 162734700625958) (lf 94565114216492) (lf 162734700625958) (lf 162734700625958)) (node (lf 16040845519) (lf 1008926169741606996) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 7010555471708161441828) (lf 2105533) (lf 2105533))) (node (node (lf 1433745) (lf 9328836680) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 1008926169741606964) (lf 35737416605713) (lf 35737416605713)) (node (lf 990912328639266970) (lf 6124985642184786214924) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 1044942878038360132) (lf 3473693) (lf 3473693))) (node (node (lf 972878685320429716) (lf 125351439925259) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11732417495893935505438) (lf 125351439925302) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 130307766132901) (lf 8560172032700990390284) (lf 130307766132901) (lf 130307766132901)) (lf 3244369)) (node (node (lf 53330676293661) (lf 1008892084881096732) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 999900282413105174) (lf 7449960495) (lf 7449960495)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 7113965579) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 1116987273641803820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569923) (lf 1035951066443415638) (lf 14698569923) (lf 14698569923)) (node (lf 140753999085758) (lf 7453277330577507614758) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1187981) (lf 112159514853452) (lf 1187981) (lf 1187981)) (node (lf 3557187603) (lf 1008908577555300406) (lf 3557187603) (lf 3557187603)) (node (lf 12913153249393756454942) (lf 6493929530858903093260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 774704903452196892) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557171361) (lf 102261695512634) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214755541699262988326) (lf 7453178241490100633620) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067)) (node (node (lf 106113677893777) (lf 864785690750517292) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973286981) (lf 123151745450056) (lf 5973286981) (lf 5973286981)) (node (lf 811059) (lf 7231862351899992031258) (lf 811059) (lf 811059)) (lf 85765531074571))) (node (node (node (lf 1155085) (lf 123151745204235) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 105558888153140) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 9150612004428334268512) (lf 53332287348821) (lf 53332287348821)) (node (lf 3482023) (lf 7969885243834116915238) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 123154631229524) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 125351037042742) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212065) (lf 7305631306099873546252) (lf 123710025212065) (lf 123710025212065)) (lf 3408183)) (node (node (lf 121506840682637) (lf 85767678771228) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644392003) (lf 918839882200711232) (lf 6644392003) (lf 6644392003)) (node (lf 8121032807) (lf 8781397857995132813332) (lf 8121032807) (lf 8121032807)) (lf 3424613)) (node (node (lf 12013854883) (lf 1116987273641377836) (lf 12013854883) (lf 12013854883)) (node (lf 5167996997) (lf 1026943867054456904) (lf 5167996997) (lf 5167996997)) (node (lf 958565) (lf 999900282681540634) (lf 958565) (lf 958565)) (lf 1008892087766876188)))) (node (node (node (node (lf 548883) (lf 1008900880973791243) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 94565114118188) (lf 125355399856260) (lf 125355399856260)) (node (lf 909391) (lf 8486511192379956658252) (lf 909391) (lf 909391)) (node (lf 141303956300009) (lf 7969885240535582031904) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7527046286980775231620) (lf 105557948629003) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 1117004865827602484) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224209946) (lf 101166210785318) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 1044936280431722544) (lf 3211543) (lf 3211543))) (node (node (lf 1319063) (lf 119853881704459) (lf 1319063) (lf 1319063)) (node (lf 12685107357) (lf 7114244150) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 828759097855049740) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 12819112095) (lf 85767678918684) (lf 12819112095) (lf 12819112095)) (node (lf 55530505150469) (lf 105560230494272) (lf 55530505150469) (lf 55530505150469)) (node (lf 61030076604459) (lf 6493992586751244533782) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 112159514787892) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 1026915279752052780) (lf 58827831894059) (lf 58827831894059)) (node (lf 630857) (lf 1026943867054456916) (lf 630857) (lf 630857)) (node (lf 1941725) (lf 909828290805055524) (lf 1941725) (lf 1941725))) (node (node (lf 1695883) (lf 123151745351691) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 1117012562409111604) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853149) (lf 7010429357724455305228) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 1071965575314260038) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 126450951569419) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 136347495776310) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 8191264172823892541452) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391829)) (node (node (lf 10625756967207516225564) (lf 1035913683047989276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98530627489893313900199942) (lf 9150620994035402981440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 8560181045397803286550) (lf 131407076245678) (lf 131407076245678)) (lf 3391869))) (node (node (node (lf 581639) (lf 136348770959412) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 5637586996) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 1117018059967332438) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105593) (lf 891813892429758502) (lf 2105593) (lf 2105593))) (node (node (lf 1450129) (lf 1008918476045942860) (lf 1450129) (lf 1450129)) (node (lf 3959840787) (lf 918839882200645686) (lf 3959840787) (lf 3959840787)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423)) (lf 3391789)) (node (node (lf 18143888236557) (lf 8486276978811053899804) (lf 18143888236557) (lf 18143888236557)) (node (lf 7121298999747529801888) (lf 1008908577555513402) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 7010483405318030360596) (lf 131407277777063) (lf 131407277777063)) (lf 3490139)) (node (node (lf 15101075617) (lf 1008900880973856812) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 136347495596104) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 7305658335394219212826) (lf 2007267) (lf 2007267)) (lf 864776894657298443))) (node (node (node (lf 42333143932933) (lf 136347495350283) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 1035933474257109044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769431) (lf 1117018059967381604) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 8781559997477323096102) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 9329000532) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 112155823800374) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 828752500785184780) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440955)) (node (node (lf 8117414157133615939724) (lf 85769020948508) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161584323) (lf 1008911876090298432) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 891813891221798932) (lf 7047274569) (lf 7047274569)) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 864785691287486508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 1035953265466703944) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 7969885237237047148570) (lf 2007269) (lf 2007269)) (lf 1116978477548142603)))) (node (node (node (node (lf 1335429) (lf 94565113888779) (lf 1335429) (lf 1335429)) (node (lf 11678310562) (lf 8043699245025388494892) (lf 11678310562) (lf 11678310562)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 9445854497302812360888) (lf 8560036937906308562980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 385041) (lf 1026926274868150283) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 125351037141044) (lf 16040452267) (lf 16040452267)) (node (lf 122610379350171) (lf 134705745166440) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 7969885249331675054128) (lf 3326231) (lf 3326231))) (node (node (lf 14563942549) (lf 1026943867054456843) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 1035947767908483126) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 882806691430170636) (lf 55531981545509) (lf 55531981545509)) (lf 3260743)) (node (node (lf 14966579355) (lf 1035913683047874588) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 1026926274868330560) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1630361895557480490) (lf 8560036930209727168534) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506547))) (node (node (node (lf 1155205) (lf 119852807651335) (lf 1155205) (lf 1155205)) (node (lf 90068884532267570048622602) (lf 981879283881033772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644405983100600336) (lf 1117018059967332436) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17249001711) (lf 7969876235535350530084) (lf 17249001711) (lf 17249001711))) (node (node (lf 927837191354318986) (lf 125353654517832) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 97318457409680) (lf 1117015860944044084) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 999917876880851032) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 1117019160754192486) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 9150449853951027707962) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 5903633724897170210836) (lf 61029942616135) (lf 61029942616135)) (lf 3539285)) (node (node (lf 10805829789) (lf 9150566931048665137180) (lf 10805829789) (lf 10805829789)) (node (lf 126457663250626) (lf 981896874993221704) (lf 126457663250626) (lf 126457663250626)) (node (lf 202317522337840) (lf 7010483408616565243930) (lf 202317522337840) (lf 202317522337840)) (lf 3506557))) (node (node (node (lf 106507) (lf 4832280587) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 125351036895284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544308436063486509076) (lf 8486511200076538052698) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249018049) (lf 1044936279760633894) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422724115) (lf 112159515033676) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 1008911876090232886) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008928926708908190) (lf 7231817308207136849932) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 1279039888305635340) (lf 918820090991247388) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933327044768) (lf 9150566947541339553850) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342687)) (node (node (lf 2885984291) (lf 1116987273641361452) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 126450683002952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 828755800259641370) (lf 2023635) (lf 2023635)) (lf 918820095219302428))) (node (node (node (lf 81000834017446539126980612) (lf 918836583665713163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 5637734452) (lf 1433647) (lf 1433647)) (node (lf 66526426865737) (lf 1103472078591655956) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 828759099868315690) (lf 3326221) (lf 3326221))) (node (node (lf 10182836931262867980292) (lf 119852807929867) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414162721943142426) (lf 1026932871938015286) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214430691488) (lf 7969732107153134878732) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3277119)) (node (node (lf 2214846491) (lf 8264979100320919928860) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1116998268757803072) (lf 15235342531) (lf 15235342531)) (node (lf 8121032805) (lf 1071957876316946452) (lf 8121032805) (lf 8121032805)) (lf 3539303)) (node (node (lf 29140078338083) (lf 8043645201829859950636) (lf 29140078338083) (lf 29140078338083)) (node (lf 130305886871693) (lf 1117019159478976584) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 828753601639006240) (lf 8121147447) (lf 8121147447)) (lf 94567328563244))))) (node (node (node (node (node (lf 286725) (lf 918828887084204043) (lf 286725) (lf 286725)) (node (lf 6778429477) (lf 918828887084433452) (lf 6778429477) (lf 6778429477)) (node (lf 1062970472097464460) (lf 1008918473160179788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130791) (lf 7453250305681208459296) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 1008908580441292858) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 126450682888244) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449987481672) (lf 134702523695130) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293455) (lf 1044936280029069354) (lf 3293455) (lf 3293455))) (node (node (lf 47832446984211) (lf 9329000534) (lf 47832446984211) (lf 47832446984211)) (node (lf 102816351084699) (lf 123151745450038) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024067) (lf 8560036924712169029644) (lf 6913024067) (lf 6913024067)) (lf 3473729)) (node (node (lf 4228112411) (lf 7527136358968959959068) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 8486421113790339317824) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093924) (lf 6051225692985136201750) (lf 136355080093924) (lf 136355080093924)) (lf 3539307))) (node (node (node (lf 1335443) (lf 9328574516) (lf 1335443) (lf 1335443)) (node (lf 7046832167) (lf 981879282807242796) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 125351037157460) (lf 16040714443) (lf 16040714443)) (node (lf 2105589) (lf 7453250307880231714852) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 5637734407) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 126450683002932) (lf 4362477615) (lf 4362477615)) (node (lf 999920078253867210) (lf 5682263784414951669772) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 909831590682116158) (lf 3293467) (lf 3293467))) (node (node (lf 1777825) (lf 1117015860944044043) (lf 1777825) (lf 1777825)) (node (lf 35738356211743) (lf 123152416636982) (lf 35738356211743) (lf 35738356211743)) (node (lf 13134604253569890156580) (lf 7453340366678639755276) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490125)) (node (node (lf 35736342749213) (lf 9150503880653881835548) (lf 35736342749213) (lf 35736342749213)) (node (lf 1026932878448541828) (lf 8486484164185122619456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 882806692101259286) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 125353654517812) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 9150593961442522431532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 119853881704534) (lf 6107619411) (lf 6107619411)) (node (lf 16577716415) (lf 7453250308979743342630) (lf 16577716415) (lf 16577716415))) (node (node (lf 3288604689) (lf 136347495497735) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1117019159478976564) (lf 3691421747) (lf 3691421747)) (node (lf 52232909938767) (lf 5903633720499123699724) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 8560199086184591867974) (lf 3522857) (lf 3522857))) (node (node (lf 120409073901723) (lf 7084324429206577840156) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389105) (lf 1008908577555415098) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 7010456383720266088468) (lf 61029808136231) (lf 61029808136231)) (lf 3211609)) (node (node (lf 10805813393) (lf 9150611967044938924060) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 1117004865827602504) (lf 48933166964805) (lf 48933166964805)) (node (lf 974931) (lf 6125057707475405668378) (lf 974931) (lf 974931)) (lf 774704907143184412))) (node (node (node (lf 1269899) (lf 9328836662) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1116994970222805044) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 1117012562409242714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 9328836692) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 5771952182) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288929) (lf 828750301761896460) (lf 6510288929) (lf 6510288929)) (lf 3506485)) (node (node (lf 121506572230797) (lf 864776894657511452) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570601027) (lf 9150611983537613340730) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 7453232284685629177876) (lf 66527500755045) (lf 66527500755045)) (lf 3539297)) (node (node (lf 12013838499) (lf 981879282806997036) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1035947767908483144) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1108019663920054450) (lf 8781415875692177211418) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 981870486713761803)))) (node (node (node (node (lf 155659) (lf 94567328825388) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1008900880974020652) (lf 125905692565637) (lf 125905692565637)) (node (lf 647243) (lf 981896876067078220) (lf 647243) (lf 647243)) (node (lf 1693419988264583272) (lf 7453340377673756033056) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6346382602072256233604) (lf 102263910383674) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 112155958018100) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 909828291610361904) (lf 3277077) (lf 3277077))) (node (node (lf 10604437650) (lf 1008926172627337306) (lf 10604437650) (lf 10604437650)) (node (lf 846779546229620890) (lf 119852807929910) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789635) (lf 7231889365801174908940) (lf 15369789635) (lf 15369789635)) (lf 3457347)) (node (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1008911876090396736) (lf 55531042054213) (lf 55531042054213)) (node (lf 16644907238) (lf 7453205264187376533526) (lf 16644907238) (lf 16644907238)) (lf 3441009))) (node (node (node (lf 1089541) (lf 4832264203) (lf 1089541) (lf 1089541)) (node (lf 162734700625956) (lf 1116987273641623596) (lf 162734700625956) (lf 162734700625956)) (node (lf 1071978770998051014) (lf 1026940568519524436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007277) (lf 7231916400593078714404) (lf 2007277) (lf 2007277))) (node (node (lf 1695889) (lf 119852807815179) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 1026940568519524404) (lf 4362477613) (lf 4362477613)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 972886383511928902) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 1117018059967332359) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1117018059967332406) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 7453376395475658784780) (lf 128108474179749) (lf 128108474179749)) (lf 3260753)) (node (node (lf 53330676293649) (lf 1116978477548601372) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 8486511185782886891584) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927727) (lf 1044936278686892054) (lf 7449927727) (lf 7449927727)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 9329000500) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 105557411676212) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569875) (lf 123152416637014) (lf 14698569875) (lf 14698569875)) (node (lf 140753998954686) (lf 7969786164642314584102) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10805715085) (lf 112159514869836) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 102261695397942) (lf 3959873587) (lf 3959873587)) (node (lf 12913153249393488019486) (lf 7453160222693544607756) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 774704903586414620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1116994970222919738) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118569510) (lf 7969687075554907602964) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3391835)) (node (node (lf 123705863938193) (lf 94562832252972) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028805) (lf 125351037141064) (lf 7047028805) (lf 7047028805)) (node (lf 679987) (lf 7453223280784909303834) (lf 679987) (lf 679987)) (lf 85771235541020))) (node (node (node (lf 24740957921293) (lf 123154631229494) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304007577741) (lf 981890277923356724) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106603593) (lf 9150621011627589025888) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 8560181054193896308774) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 125351037141003) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 126450682888246) (lf 16644571321) (lf 16644571321)) (node (lf 141302345490649) (lf 7453205258689818394636) (lf 141302345490649) (lf 141302345490649)) (lf 3424567)) (node (node (lf 6936696433977169445004) (lf 981870486713974812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97322144410151951708749891) (lf 105558754000960) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7047274569) (lf 7453250299084138692628) (lf 7047274569) (lf 7047274569)) (lf 3457381)) (node (node (lf 15235080355) (lf 837764093523214380) (lf 15235080355) (lf 15235080355)) (node (lf 5167996941) (lf 1035951066443415624) (lf 5167996941) (lf 5167996941)) (node (lf 958549) (lf 1044936278955327514) (lf 958549) (lf 958549)) (lf 1035913683047514123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883859898412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 1116987273641525292) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1008918473831350348) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456441) (lf 6272640672762163413028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139275) (lf 918839882200645643) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 5772050484) (lf 16040468655) (lf 16040468655)) (node (lf 1558295504352788506) (lf 134702523793446) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 7453340386469849055280) (lf 3227927) (lf 3227927))) (node (node (lf 1515671) (lf 119856096428122) (lf 1515671) (lf 1515671)) (node (lf 12953559213) (lf 136347495612470) (lf 12953559213) (lf 12953559213)) (node (lf 1035953273856082082) (lf 7010555458514021908492) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162439)) (node (node (lf 14966595743) (lf 981870486714122268) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 1116998268757901376) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 828752501456273430) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 5637570571) (lf 2483200005) (lf 2483200005)) (node (lf 58827831861283) (lf 1116987273641639980) (lf 58827831861283) (lf 58827831861283)) (node (lf 794701) (lf 1035951066443415636) (lf 794701) (lf 794701)) (node (lf 1941693) (lf 1044936279626416164) (lf 1941693) (lf 1941693))) (node (node (lf 1433759) (lf 123154631229512) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1026943867054456884) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305037) (lf 7231790286609372577804) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 972888582535184458) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 126453166194790) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 864793388674187322) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 8781559983183671934988) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)) (node (node (lf 87046201075363972919820304) (lf 1116978477548617756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 1116998268758081600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909417) (lf 6125039693076896153626) (lf 909417) (lf 909417)) (lf 3416479))) (node (node (node (lf 1187973) (lf 102263909990454) (lf 1187973) (lf 1187973)) (node (lf 24741897609229) (lf 5771804724) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 126450951569494) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105569) (lf 909828290939273254) (lf 2105569) (lf 2105569))) (node (node (lf 11879587985) (lf 1026932871938015243) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 105558753935414) (lf 12550824099) (lf 12550824099)) (node (lf 15101321375) (lf 6493947545257412608012) (lf 15101321375) (lf 15101321375)) (lf 3440941)) (node (node (lf 15944730714125) (lf 774704904928591900) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 1116994970223018042) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805324288199) (lf 7231844334202947633172) (lf 135805324288199) (lf 135805324288199)) (lf 3539291)) (node (node (lf 123708011454609) (lf 1026915279751774252) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979639883) (lf 119852807929928) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 7453232287984164061210) (lf 2007251) (lf 2007251)) (lf 85766739034123))) (node (node (node (lf 42334217805837) (lf 136348770959414) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 105560230330420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882121) (lf 1117019159479009382) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 8560262118987189125158) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465157) (lf 136347495596039) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414164371814629418) (lf 112155958018102) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9445746397716005191840) (lf 7010501415318493364236) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473723)) (node (node (lf 8117414155484147122316) (lf 1116978477548355612) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 1026926274868215872) (lf 15235326147) (lf 15235326147)) (node (lf 8121032805) (lf 909828289731313684) (lf 8121032805) (lf 8121032805)) (lf 3408231)) (node (node (lf 1351717) (lf 7527136367765052981292) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 125351439925320) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 6272631663363885400096) (lf 2023543) (lf 2023543)) (lf 1116978478823964700)))) (node (node (node (node (lf 1597573) (lf 1116987273641295879) (lf 1597573) (lf 1597573)) (node (lf 126455515504802) (lf 8265060173910305767468) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 6494019616045590200356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 647185) (lf 1035933474257109003) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 7114227764) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 1103509465208782916) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 8560181059691454447664) (lf 3162395) (lf 3162395))) (node (node (lf 1515669) (lf 1035951066443415563) (lf 1515669) (lf 1515669)) (node (lf 35738356244535) (lf 119853881704502) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 909828289194442764) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 12819095703) (lf 85769021095964) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 105560230510656) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676941) (lf 6494019608349008805910) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 1220741) (lf 119852807651339) (lf 1220741) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1117019159478976596) (lf 1728595) (lf 1728595)) (node (lf 17249001695) (lf 8560172045895129923620) (lf 17249001695) (lf 17249001695))) (node (node (lf 1187857) (lf 126450682888203) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1035953265466703924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 8191020978444014092300) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 1044953873154637912) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 136347495776267) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 918836583665827898) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 7453160227091591118868) (lf 61029942616103) (lf 61029942616103)) (lf 3359063)) (node (node (lf 106113677910173) (lf 8412724189696705167388) (lf 106113677910173) (lf 106113677910173)) (node (lf 15436669122) (lf 1008918473160097864) (lf 15436669122) (lf 15436669122)) (node (lf 958563) (lf 7231844337501482516506) (lf 958563) (lf 958563)) (lf 3539325))) (node (node (node (lf 221195) (lf 112159514787894) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 7113982004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775721031) (lf 9150593986731289870426) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 1071957877524906022) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 1117004865827602439) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 105560230330422) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 1279038238836817932) (lf 85767678754844) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602263833815416992) (lf 8412724206189379584058) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 7231862348601457147924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 6644080675) (lf 864785690750533676) (lf 6644080675) (lf 6644080675)) (node (lf 120410416455883) (lf 7114244168) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 7010528444612839030810) (lf 2023603) (lf 2023603)) (lf 85767544340491))) (node (node (node (lf 81000834017453136398098442) (lf 102260219002891) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 5771952180) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769417) (lf 1103478675661520916) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 7453277332776530870314) (lf 3162383) (lf 3162383))) (node (node (lf 10182981046450943836164) (lf 119856096297046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105016045559963) (lf 112157300195382) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 8560027917512914272268) (lf 1859683) (lf 1859683)) (lf 3350935)) (node (node (lf 2214846487) (lf 8486340029205837201436) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 918839882737614912) (lf 14161633475) (lf 14161633475)) (node (lf 8121032777) (lf 7453340371076686266388) (lf 8121032777) (lf 8121032777)) (lf 3359083)) (node (node (lf 55528894275619) (lf 8265006130714777223212) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793800333) (lf 136347495776328) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 7453232291282698944544) (lf 7986798679) (lf 7986798679)) (lf 837764092583575563))))) (node (node (node (node (node (lf 548869) (lf 918828891312324652) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 94563637723180) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854107422429315212) (lf 1117004865827684428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 7453277327278972731424) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093893) (lf 1026922976333217803) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 7114129460) (lf 4228243499) (lf 4228243499)) (node (lf 16711950553) (lf 909811794976522266) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 7453340383171314171946) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856606773254) (lf 136347495612427) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221098) (lf 125351037141046) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7181459523) (lf 8781397853597086302220) (lf 7181459523) (lf 7181459523)) (lf 3506497)) (node (node (lf 6375596059) (lf 864776895999770652) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 9150503900445091135552) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355080093924) (lf 6272586621870053474326) (lf 136355080093924) (lf 136355080093924)) (lf 3285391))) (node (node (node (lf 1597587) (lf 102263909990452) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 1008900880974118956) (lf 7046832165) (lf 7046832165)) (node (lf 14966972615) (lf 7114244180) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 7969759141945038684196) (lf 2105581) (lf 2105581))) (node (node (lf 1187979) (lf 5637734411) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 7114244148) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253867162) (lf 5903624713299868942348) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 972881985465417790) (lf 3375389) (lf 3375389))) (node (node (lf 14564139169) (lf 1117015862219309152) (lf 14564139169) (lf 14564139169)) (node (lf 34638576148527) (lf 1117015860944044086) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604255219358924836) (lf 7305793435686459179020) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3178833)) (node (node (lf 53330676293663) (lf 85767679016988) (lf 53330676293663) (lf 53330676293663)) (node (lf 125357547602052) (lf 981890278997311552) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960551) (lf 909828289865531414) (lf 7449960551) (lf 7449960551)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 126450682724363) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 9150611975841031946284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107586627) (lf 1117012562409111638) (lf 6107586627) (lf 6107586627)) (node (lf 16040845503) (lf 828759099599880230) (lf 16040845503) (lf 16040845503))) (node (node (lf 270353) (lf 136347495497739) (lf 270353) (lf 270353)) (node (lf 3959857203) (lf 136347495776308) (lf 3959857203) (lf 3959857203)) (node (lf 12913153249393756520526) (lf 6051207673089068548108) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162411) (lf 8781560015069509140550) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 774704902646890524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 1026922976333332538) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798918) (lf 7231817312605183361044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227993)) (node (node (lf 12953329821) (lf 9150620974244193681436) (lf 12953329821) (lf 12953329821)) (node (lf 5973286983) (lf 5772050504) (lf 5973286983) (lf 5973286983)) (node (lf 974899) (lf 6272631660065350516762) (lf 974899) (lf 974899)) (lf 85765396856843))) (node (node (node (lf 1400971) (lf 119852807667723) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 105557948629044) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 8486529217773582450784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7969876236634862157862) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 119852807913483) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 119852807815222) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401457315872) (lf 7010483400919983849484) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522869)) (node (node (lf 88521223348365) (lf 85766739247132) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 9150620990736868098106) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 7969741118750436147220) (lf 57731273498697) (lf 57731273498697)) (lf 3375461)) (node (node (lf 15235063971) (lf 1008900880973873196) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 119853881704520) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 7453277323980437848090) (lf 2007157) (lf 2007157)) (lf 981870490002604060)))) (node (node (node (node (lf 548875) (lf 981879282806915083) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 1026915279751938092) (lf 94569074278532) (lf 94569074278532)) (node (lf 647239) (lf 9150566957436944203852) (lf 647239) (lf 647239)) (node (lf 1693419988264583256) (lf 7305793446681575456800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7526974222789667537028) (lf 1116994970222805003) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 1008918473160097844) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224275530) (lf 1103500666968145956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326229) (lf 972878686393663536) (lf 3326229) (lf 3326229))) (node (node (lf 10805764245) (lf 1026940568519524363) (lf 10805764245) (lf 10805764245)) (node (lf 12953559227) (lf 123151745466422) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (lf 3178821)) (node (node (lf 10805829787) (lf 918820090991411228) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1026926274868314176) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644907236) (lf 8560009908611962896406) (lf 16644907236) (lf 16644907236)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 9328721972) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 981879282807259180) (lf 1400875) (lf 1400875)) (node (lf 6510207053) (lf 1035947767908483156) (lf 6510207053) (lf 6510207053)) (node (lf 2007261) (lf 7453277329477995986980) (lf 2007261) (lf 2007261))) (node (node (lf 1302667) (lf 119856096297032) (lf 1302667) (lf 1302667)) (node (lf 532529) (lf 1035947767908483124) (lf 532529) (lf 532529)) (node (lf 15101305051) (lf 6493920523659648335884) (lf 15101305051) (lf 15101305051)) (node (lf 3522845) (lf 999907981276201030) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 1117018059967332363) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 126450951569462) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229124) (lf 7969885229540465754124) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342673)) (node (node (lf 10625612834976808796176) (lf 981870486714236956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47834057990211) (lf 9150593972437638709312) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040911055) (lf 7305793441184017317910) (lf 16040911055) (lf 16040911055)) (lf 3219847))) (node (node (node (lf 188423) (lf 136347495333895) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 4832280628) (lf 1417261) (lf 1417261)) (node (lf 119860928987282) (lf 1117015860944044118) (lf 119860928987282) (lf 119860928987282)) (node (lf 140753462083774) (lf 855785095410728998) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 11879456909) (lf 981896874993221643) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 1116994970222805046) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195727) (lf 6051225687487578062860) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 8265060181606887161914) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726957799) (lf 6272613642368306118676) (lf 135805726957799) (lf 135805726957799)) (lf 3440987)) (node (node (lf 123708011454621) (lf 94563637559340) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047159881) (lf 126450682986568) (lf 7047159881) (lf 7047159881)) (node (lf 13651122103079349665842) (lf 6272640667264605274138) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 837755296490422283))) (node (node (node (lf 42333143965709) (lf 126453166161974) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 1008911876090232884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882133) (lf 1117015860944126048) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7969903258232626429990) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 126450682986507) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7114129462) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 7969714092754625363980) (lf 123710025179297) (lf 123710025179297)) (lf 3522871)) (node (node (lf 8117288054694580748428) (lf 1008892084880850972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13356277955) (lf 105558888218688) (lf 13356277955) (lf 13356277955)) (node (lf 860263) (lf 828759098391920660) (lf 860263) (lf 860263)) (lf 3506533)) (node (node (lf 12013887651) (lf 8264979109117012951084) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 123152416637000) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 7453340374375221149722) (lf 958517) (lf 958517)) (lf 85771235967004)))) (node (node (node (node (lf 1138821) (lf 1026915279751708683) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 918828887621337132) (lf 6912663591) (lf 6912663591)) (node (lf 6375989323) (lf 9150593979034708475980) (lf 6375989323) (lf 6375989323)) (node (lf 136904835801273) (lf 828753601907441700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 139271) (lf 105558753935371) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 119852807913524) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350227) (lf 891809491094913072) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277079) (lf 7453367408067613327408) (lf 3277079) (lf 3277079))) (node (node (lf 1777815) (lf 1117012562409111563) (lf 1777815) (lf 1777815)) (node (lf 12953559197) (lf 1008926169741606966) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 7453277316283856453644) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 10671579287) (lf 1008892084880998428) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 981890277923536960) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098538) (lf 828753600967917590) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424627))) (node (node (node (lf 4630683653) (lf 9328820276) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 8265123224305089069100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 630801) (lf 123152416637012) (lf 630801) (lf 630801)) (node (lf 1810621) (lf 7453340379872779288612) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 125351037042695) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 1035951066443415604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 7305577262904345001996) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 999910180299456586) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1117019159478976519) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 864793388808405050) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041038983332) (lf 8560262104693537964044) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473749)) (node (node (lf 10625756967207516225552) (lf 8265123215508996046876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 112155823800392) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909361) (lf 6272613645666841002010) (lf 909361) (lf 909361)) (lf 3441021))) (node (node (node (lf 1179780) (lf 105557411676171) (lf 1179780) (lf 1179780)) (node (lf 26941055082509) (lf 119852807667764) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 1117019159478976598) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105537) (lf 972878685722574886) (lf 2105537) (lf 2105537))) (node (node (lf 1543675923) (lf 1035940071326973963) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 105558888153142) (lf 12550824083) (lf 12550824083)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (lf 3457325)) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595545760) (lf 1008908577555529786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 7305631310497920057364) (lf 131407143297191) (lf 131407143297191)) (lf 3162463)) (node (node (lf 8265006124671624773776) (lf 1035922479140732972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 123151745466440) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 8781397861293667696666) (lf 2007219) (lf 2007219)) (lf 85771235688476))) (node (node (node (lf 80999653353768227677749252) (lf 102259413696523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1116998268757737524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332425) (lf 1103466580496564236) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260685) (lf 8560289140584953397286) (lf 3260685) (lf 3260685))) (node (node (lf 46732801187861) (lf 136347495596043) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 981896874993221686) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1153045214564941984) (lf 7231862344203410636812) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506491)) (node (node (lf 8117414157133615890572) (lf 837755297430192156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624729795) (lf 1035933474257174592) (lf 13624729795) (lf 13624729795)) (node (lf 7047258185) (lf 972878684514615316) (lf 7047258185) (lf 7047258185)) (lf 3424615)) (node (node (lf 3557072931) (lf 864785692092792876) (lf 3557072931) (lf 3557072931)) (node (lf 112713566560397) (lf 1117018059967332424) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7231862355198526914592) (lf 8121147495) (lf 8121147495)) (lf 94561490010123)))) (node (node (node (node (lf 1204363) (lf 1116987273641295883) (lf 1204363) (lf 1204363)) (node (lf 15436406946) (lf 8412634126500250615852) (lf 15436406946) (lf 15436406946)) (node (lf 7449862223) (lf 1117004865827848268) (lf 7449862223) (lf 7449862223)) (node (lf 9187586568371679461560) (lf 828755800930730020) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 253963) (lf 105560230330379) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 136347495596084) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 1103509465343000646) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 8191264192615101841456) (lf 3195163) (lf 3195163))) (node (node (lf 1777813) (lf 1035951068926492768) (lf 1777813) (lf 1777813)) (node (lf 35738356244527) (lf 1117012562409111606) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134604255219359170628) (lf 972878683977744396) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162443)) (node (node (lf 14966579351) (lf 1116978477548503068) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1116998268757917760) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 828755799991205910) (lf 15906676909) (lf 15906676909)) (lf 3375481))) (node (node (node (lf 1351813) (lf 119856096297012) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 8412724198492798189612) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 136347495776340) (lf 5839167571) (lf 5839167571)) (node (lf 17249001663) (lf 7969885242734605287460) (lf 17249001663) (lf 17249001663))) (node (node (lf 2214731789) (lf 126453166161992) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 125351439925300) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034767) (lf 8559955859918876213260) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408169) (lf 1044957171689521246) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 136348770959466) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 102260219117626) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 6125012668180596998164) (lf 57731273252903) (lf 57731273252903)) (lf 3408215)) (node (node (lf 123705863954589) (lf 8486511165991677591580) (lf 123705863954589) (lf 123705863954589)) (node (lf 15436726471) (lf 1026932871938015304) (lf 15436726471) (lf 15436726471)) (node (lf 958547) (lf 7305631313796454940698) (lf 958547) (lf 958547)) (lf 3383707))) (node (node (node (lf 352267) (lf 5637586955) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 136347495350324) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 1026940568922259546) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 7453340380972290916390) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 1117004865827602443) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 1116998268757737526) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510338137) (lf 7453178237092054122508) (lf 6510338137) (lf 6510338137)) (lf 3391797)) (node (node (lf 88521223397525) (lf 1026906483658752028) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 8486511182484352008250) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7969732111551181389844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993)) (node (node (lf 2886000675) (lf 94562832269356) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 136347495612488) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 7305676349792728727578) (lf 1859795) (lf 1859795)) (lf 85771235786780))) (node (node (node (lf 95118293082253) (lf 102260353220619) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 119852807815220) (lf 3288719399) (lf 3288719399)) (node (lf 12691792317210438565960) (lf 1103500665894404116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211535) (lf 7969786166841337839658) (lf 3211535) (lf 3211535))) (node (node (lf 10537312403) (lf 123151745466379) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276715) (lf 1117004865827602486) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 6272640659568023879692) (lf 6913040483) (lf 6913040483)) (lf 3375425)) (node (node (lf 4228128799) (lf 837755299711893532) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 918839882871832640) (lf 15235375299) (lf 15235375299)) (node (lf 991337) (lf 7453367392674450538516) (lf 991337) (lf 991337)) (lf 3391851)) (node (node (lf 3557138469) (lf 8412580083304722071596) (lf 3557138469) (lf 3557138469)) (node (lf 1062970472097464516) (lf 981896874993287244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986798647) (lf 8560036935707285307424) (lf 7986798647) (lf 7986798647)) (lf 837764098019508268))))))
set_option maxRecDepth 524288 in
private def p27005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bf20b7c6550c71000e001816f022a3a927fcc59d0c713fde127820e9feb017c6818d6504a603640aa823b0d4604d27d5c05d01b2054409a46d78dc61b3e3c886d682df000c0b781151d1905be00186cf1f563fd20b6c16f0c6e05b27fac1151d013eae0898faa9fe73fcc0a9815119713fce67681551ab13eae7d58ff1822a37a27d5c1df05023eac3ac80d91fdb04540888d749f5704540888e959c1205446ba475980be06141788fab02691b3e08a8e548007000c72f8e951bde3a1c13f805d03be3eb470680c51fd23494129815304721b3c3ac867900ee00bc7f2cd7d023a3a927d6c1231d49000e0018de71c9639f46d1805d05e20a2c0ef8ff080073fa47f680031bc2368468780c11fce381419d8153030a19fc7d681ae80070a0402f81df1fca362c666818505e20304129823d0d9e1d6433c86a51b4e048c6c6815300ee000c09a4fe583be017c140818905ca3fcc66f825304723f943654ff383be017c14082f11fe308f47f7c6cb0d2b1e7434a867e9fdb0a047228dd51b32340c02f818505e20374129823b0d9e1d64352813502a605546fe81191ac93fae2d083fe9fd300ec06580569fcf048c7404fe58f3a37a40288695020e3ed608e8d4a8d93048c6f4467f830a01441728fb4814b1b2c364879d0f5e1a5433f8109098a02927d5c23d0d473eac351435b8c5218dc1aa435386b618ac1a947238dfa1c8a7f1c6710d3b1eb434e410781ae041a7f0c277019e0afa7efc1e11fbb0a7c10d4f859f0a08f2775c0671dd51a0e34180a49f8301447e04fdb887e3bb27bbcf7700f51a363c3868c9fb30cec0d747178e2e1c863d787209faf019c14780ba87cb01a41f24f6f814a3dbc08443e780d20f9a7eac0ad01720aea7e9c33b13053f463008eec9f9f02b415f4fcd849e0aea7e5c0a9016a0aea33ec67d01491e563da87950b9d3f261b783a29f8f11ac0d84fc586720afa37dc7870df53f0e19c824f056d3f0606e818300be0bc417281351f6a3efe7b886a09ecf00540528f670cc13ef63ac86ce8e231e74388471d8dfa1c727ddc345057d3dde7bb80a49f73078c1074fb78cfe02927b4c0a51ed204d27dac0dd020d3ece22284bd09213ea605a8fa8846f017c11b4fb1852609c27d7c2a706853eb67b886b49f571e1c3664fa981520afa7d3c0d5057d3e9639786fd0cf53e8e36787590cf13df603180cf04d63df27d0c1d309f53e7e3d187029f3b0a4410d4f9b8c1a3e6631187a10f6a1eca7cbc6e30d871e443614f9581ee2c227c9c75f09cd1d363da874c9f230abc19e47a38f4a1e8a342c68501491cce3da87329f1f17bc16382de8de30cf4337c66f0de13e360e783589f170b1c16e4f8988823bb27bac0cb1ee93e0e2f782c71f053e1e11c8f85814a3d9c36446c78f5a1b1a35dc79d0d753e0e16e81ed05ed3e063df86f08ce71ebc3394eed8b9e188c77687929eff1484784c5cf1e121d9a7bec04501193dee3d786c89ef305ec0a980a500f23dde33e87ad0ce13dd6031803b01191a0634080a48e331e7438c4f73807e015a7b6cf6d01493dc63ce86949edf1a543ce86809edb1a0c34b81068d231eb43484f6b8f0e1a8a34fc7af0d3d1c563d687149ed31a7c7b3c7af0cfd3d9635881b09ebf0ce420581af014a3d7c358414b80ca052a7b1c6b30d131ebc3444f098f7e1e4a10ac06704291af60348f088ccf199c35e477f8f6a1dfa7b0c0c7035d085614c82488423084400d8214829b0194073814c9ebf1eb433e4f5d83c2086a3c7c5bb0cd719ac3c74f5b86de0ef27acc01d0052083a3d8c7b10c453d26032814c8ddf109c278466d8cda1bba0f6cf490de107ae0f581ed0bc93cbe18b84b91e5d3d5e09781588dbf1ed436f4f558bda10fc22b4f538bfa0eb42324f5183ce00aa337c66f0dfd3d3e37f86e98f7e1ba27a6c2af1df53d2e39987b50eb93d263df86dc9e1b0b7c370c6231e1a1b82307c5e90c1d3d1e162821705cd152e10b83ad05ce172c2a547978f2e173a7a2c6a90e6b1e9439a474b8e961efc3534f438c06192a7a0c7311e7f1efc3a54f3d8e961efc3cf4f3b839e13ea39ec7bf0e793ce6184830b05aa091a79bc6a91e6b1e943704f33897202040e681729e6307c414d82469e5f072c04081729e5b0c5c31c4f2b852e091a794c44108920e5c00a870f0f5a197a3afc7a30f4a1d7a793c6530c353c962f6846d087e1152791c019004e0e8a790c309061a019c0f18299048d3c7e19683089e3b01a4210837707cd188632c86208c3f180c30f4f1b8cae3c6618a86389e2f001c0018001081e0f1c23083b302123c5638d86978f0e1a5a789c19f02193c462f585271e1f188c3b58f0d8f4a1eda0f3c1e503ce1792785c42107713c2621183e69e0f03942274f05896a1012781c19509b53c0632d86208eaf1eb43ab4eff8be2180c30e4efd81a6015a2c2c6030c0e16121ddc36f07753bee311833d0f661ed43804ef98b42175477bc4b9063218e277ac4b90c713bce1e98ef1891e3bbe311874b1ddb1efc3d84eeb85360922774c3d30b313b9e2f4860d0a423b963d087698f6a1da2771c25b1dc3188c36b87910f713b7e25a86389dbb0f4c24a4edb81da052276cc5e90bf6183a76bc5e90c1e171c16e4ed5859a0c7417a4ed3897a3b46222848e9d9f0ab412d4ecd842e08a2305c5e90c153b2e2198439182d) (q (ReplayFast.packedGroup 6 0x7646ea8ea3050a077c72f82bf03be0a140a78f75049e08e436686fb1d1a0ce41958e0d02a23f92195c28505e20caa751c14f03b20a1474fc1df1d3e3494178823d0d963dc433f811319993a7e14281df1eea093c11c86cb1ee2044c0918ea50cfe369a6eacdd503b1397e72f8d249d1b06140bd8e0c9cbf3fcc1788111047a3fbc6664e19829e3dd26eac28503be014400182951ef2017c6928d3505e206142098f849acb0a4c1a482be8d4b068419b41d99baa000c7468e551a06034c72281d91cbe08ee1a28e9e83b3076408e8d6483b3055406c828705e206143cd813503b2076c3528e191f7a00fc7fb823a9d3f0a4c15f4e8d8016000a725c4e50875381e1b083b28017034c7bc40038006002c7464de7809a0e8a6d1c027077135c60d880791a5319cc359400b8006002c7404d17884e0f023ddc427077d002e0018de90016077c13f87bb04a608e47de86790d9a1adc060805f00a23e8c0bd8153036234a434247bb80063fa468e44c586de0ebe21383b885e704446d3400380063fa41d78e7d0246047468b8e4b050a379c7038153017e1ee46b8802f1c960a140bd81df01b21a8c179805d00a20c6c80586910d3a19f409b84c5021204546d144c5898a3a7c32384131d451ee612a87ba875f3fa4001800b201a0ebc13f8de119be077c7da80c502ae00bc3dc4e89858e0bd21d7c3af1d12404608a8da09d130ebc6878e89005e04746b64e8981ba0ebc687815302f60314028831b044604740948d6d1d1213940d886b50d661a2c7b8869f01f6041c09a82c51f1607b417a500f87e201e27fec0ab01520cda1d7c1df02f60174062827f00a20ebc808825302a608e43668f7b1f7a1adc7db86791e2f06c4694c42f00f90ebe028827f03be088c1d7817b018a34a4129815304721b3435b82af035d34a667c811d02f632e401b8d291ffa02b40948d311e2e400c69643af818a403c67c83af2023045466643af82f601740d180dd1ee602b40948d3109ca0ebc08e8ff303610ebe35a86b11ee2198c33e810906be0ebc1dc8d2ca01f03140a987b984a61ee2806d00d02463702806cfa302463812005cdd500163912805c6870d6203ec0d7900985ba1b7c380833ca00f0b3417b90059f021ec2801c36f077140062ce83fe9fff19f47b24ff59ee637327e3c45301f939be73783368d1b1a343324fa38016077c13e8fe91f4633b47048253018208e47de8679023a09ca7d1c1df023209f40918d1d1aea094c0608155005e1ee27bcc03b00ad3dde35182ef066d1a8e09a86a304793ca633486dc9cdf0a843244dfd86c20ed2139cced1fe609cc6ac4d998e12188a139c02f00ed09be139863504dd1efe25c831702e11e96393843a80171e940058dfc8f7b13940d847b79e7e123a005ce550f6e047400544bf81ba05ec33886770d3a1adc09a81af05de0ce419b400b84fa0314681825302a61eec0bd805f1aca3fd406c802f00ee19d433886770d161a7436386b701fa03ec09b8239036211047c5800b0dba19f479f84bf091d1ede06587b68f7700c40ed87b980ee3e8c11c47b782f6045408e81291b32359473780dd02a21edc7b98e188f6f031413e825103b600d411c86cb0d9a1a2c7b886b701fa3f1c08443758c461c2419f437386ea0dcc2f247b5830e19f23d7c6531dfd1eb617386e90db91e960918e548f3705543cd479d88820e2422a479b81b21d62052c18b01491e5e02d8f768f2302fc7bc4787888e3ca23acc2870eb1187e2f8861e820f05f408347838092083a291c5eb0a4514962f58524826b017409a407b80b601ea11cc05f047104de02e8136876b014c1da407780b601da1edc06107b50ece02983b2876f014c1db421980a20862084c04f0211042e027810a87b301841ec407980b601e203ec05b00f90b862f782e085bf17bc16f42e38bde0b8a22dc5ed08b511662f6845888af17b422b42dd8bde0b7211ec05f047918362f4860c8c2317a430844558bda115211dc05f0475149e2f585268a3f17ac28f45218bd614823bbc7a50f2d1dae3d287768e831e943a046ed8f4a1bb2360c7a50d811d8e3d2876a8e8f1ed43cd46d38f6a1b4a331c79d0cc51c7e3ce87468d171e74345467d8f5a19f232fc7ad0cbd1c2e3d6871e8e131c2c38446f98e161be2373c70b0dcd1b6e38586da8d8b1c2c36246af8e161aba3b0c7630ec11d4e3b187528e731d8c39c47258ec61c92356c7630d590db63c8836c8efb1e443c147798f221de23b6c7910ed919a63df86688ee71efc3be475b8f7e1dca37ec6fd0eb51d2637e87488e5f1bf439747138dfa1c4a35bc7870d6d19863d786608c471ef431147b38f76188a3cdc7b30c451e663dc86228f271edc31145cf8f36173a386c7990b9d19a63c985ce86db1c341b640158cd20052332c6650029198e33180148cc3198400a465f8cbe00527d5c17b1f553e2e2f78f8a9e63019c7984f2b80ce3caa793c5f11e4d18862f886209e0317c47804ffd809a015a1f0c06907c1024e03180928123018c04845318be614c21f1c06907c50936033824c848b019c122424780ce091a124c0670491092e033824a8c3317c430c408f80c6023a046c063011914be2f9852e8a6f17cc29b45338be614ca29ac5f30a69186e2f8861a8c3b17c430e4edb80ca3b6a0a4c0650291051e03281469e170ddc7854ffb807e) (ReplayFast.packedGroup 6 0x129c6418309190a322426c84d705321a8c40cc12102e11d6635786228d57016c02f875906221aac40c88470d9e07fc1304d599ab2017402f8d8a9adb017402f8d6d1116211c6bac5ef1ae9362e4238d758f620b1c7c082fa9adb34cc3dc830f0c72179c2f885f311de24e4494890308f217e42ba8d659f32182a2e0c7b91a6617043f6805d00c2359431c85e70f6223bc79f86c69acb01740308d651afa12526b2c05d00be16fc2e687b10c463e0435782fb0e1a222c187889c8b831ee4699805d00c21704676c6c711dd170602e805f0eaa3cfc37c87b10b82179c17d86390626222a3dccced0f721fb2676cced113a0174030870d0d4e1abc79f8d6d122212542df862299db33b46b2888b065a193425d8d7500ba01842498d7d8ea635643d947b989721ee26b2cced00ba018402f8d6505f20bec18d85c10c9a1ec425d8f3f092635d64888d6d886a12c446b4d658df2188c6acc5ed11dd352e16382fa9a7b078c1234d339a6610d446b859d126624a469ac06100be1b22699c77d0f7234b62ce89290bd61e62694c64d0c960c1c14d842b0b6534963d1878099db240c301893908e617a42fa8ccd9f32183a3dcc43511ad1e6e32283088e1b017402d870c8eb3017402d83130fda1c360d5815a8d9b3ecc366874e8df71bcc366c7a30c1d1b2e02e805f05f51b26280859a8d8f110424a46a380c6033405d46998032083a34ac4b91e5e0c5c05d806302e519fe25884aa8cf315243bc870c8ccf06bc69480768c43011c047450582ae01da27cc4b702ed13ce69a85451a59110e25784b502920064047437b8076023a1b6c0650693134c05d42f38b42101a142c49f1db509ae27c862909e508f603b8d29036108ee780862103ad08e606981df8082015a0ecc147029603b4252409b8916136a005c37b06f21792001c003001602f404d8e05017e3de4687409b9fce000e00580bd03b2000c04d81df1bde110c66f80bf0509077e3cd81df19be02fc3648dc083bf352c05e86c91b8238dc0a7826b1b9a362c1728e5e8137002c0ec80030136110c0ef82391a3a02fc704423983be044c68e823b0692369a0efc293017a3eea04dc09b03be076408e8ea51f820bca04dc1d90016077c08e809b01de3a347d1814f022208e20efc1d903be002c04d823d06da110c282426b80763df41358091097205c418b82c08a0b141406c87591a4a02fc70645059ab202fc65c4443817a3de21b6c1d90016026c11e81230df508f60ef850506da0bc411e86cb1ee219fc22181151d2914160a78ea31d3d08e60ef8d1d1eea093c11c86cb1d4a1a546d344439b1a054469e436d9afa054470641858882123a052c21300520e9a005c0a51bc2000c0c28e810526034c1a28115023a002c15b8da11ada343c6b2824f0306037401781551c0a01dc33a86710cee12fc7b8869d0d6e06840848137036212f47454185800602940ec8e871d0237840c282a3023a002c6b68d0f01b200bc0aa84430ce61a2434f836d00ee03ec09a8f8b0dae096a221c6930cfe40421b6c02f0ce61a2403b81ff01f50cae208867c84e73d3c19e40a583b2000c19580a501a60a4c13982be850b35946e04273868a37a2052c0d3052602940358d6504e6067408a836d022205b4142817b1c110a1614281df00be014470484430d6206bc19c82b7049e08e43f78f7b0176102c7db44438d8e1a621b6c11506d909ce6b2828503be0144221827306da1ee47fd8e3287631a447b2436d82a63822139c06b0526017c1a2811d056e3fcc12782390d9a3dec7de86b71f6e19e478b82728477055408c8d74814b0a140ef83b1014a08ec676817b02223fcc65c80d90d460bbc68e819d05260d1419b423b833a0a4c14281df00be014403181150176102c704817b06da1a14341814f1f7a1adc0d78fc30471029614281df00a2110c11d8ccd1a3a0374149805f068a0adc1278239023a3fcc35180a505de1a94699423b888608ec2828da700c60a4c14281df00be014406e86a305de199c0d08eb7014a1a667e682388ccf0a1402f80510cce3822282c23b08860a4c14281df00a2053c70c836d049e068411c86cb1ee214146d3466781763d7c19b450581ba04247048eb708be054475a811f1ae902963668f6b01ba029409b444382f6060c6c643b182260ec40a783490246369a1a4c19306920a4c14281df030603747bb43b183260a4c0918da7050a077c02881831a3a0db602f80631eea02ec127840b1f0d0cae00180d303b20cac6f78d8b1baa337c3648dc102fe321c14281df00be0144172879b1a9600bc0ab810701ae1a4c34c86970cca19cc34486670d0601e407e82190706110c28283b106da1e626eacd8b0d9237047fa82e51c6e053c6ea8e5f850a077c0288107006a035c34986891ef603ec0ff82389c6f0a140ef8f75049e08e43658f711c6e362e7f88d8a9c6f014417281071bab352c3cdc11d1bd10cae0ec8003065637547d182850f721e6c7fd8e368f37077c3cd8fc11cbd3e8e035828503be054c7f98e0d05e208f43658f710cfe04446c64dd59d4637547d64f85852a0aea6eac1df0f363f046ea4ea382aa3a367d6828503be0bc411e86cb1ee219fc6eac113023234f2195c32b03b2077c7bc8dd49cbf3fb469e811d1b4d375669287591f820364666811119711bee75281df0eb203646ba432b8006))) (q (q (ReplayFast.packedGroup 6 0xbac3c18e87107e074c1a5435184aa094468a434b86960d441a3834d0162008410d8e2b1a1621344224d0b8bd220940ff8cff8dc23e2a422c24f002e0084107806300ce368442285f30c7216747f2807519fe33241728d0a9c3b019c1548e1c99e3368467887cc909b08c481381ff109940a63ed812f11a1409e43885fb1fee183c4268cd58f421b7c7c54ccf99aa083c6674cd580c6019412a825119a938ae12780170042083c058821b00c6019c3e687c903fe333c6d082f119eb33d41298e2aa04b1f242fd81ff1f16406637387ab1c2921160ff820110893fc611890209fcb07fc4194e8785d61e0c41f900b1d0e338c1188df510e13a1e6fa87cc9c8b1bcc3d18e149c4b14042904df58bf638826a7c06900ca13442544ce380ce4064671815302aa353a671d01900c6019c656815119c533c6031806719e2054c6fa4e218bd23e6470ac57f0c19354e6a987ee908312dc0e78172907f0c5c0318065038e3fc40b6817301de12cc41b8f8f0dce17a431148378bd2210441b8fe5107d37161e985949b4338846c882e51c2934ee2bc85209a730f4c2474cd18882115a484c457088221a247ccd391946054c69d47839a7e224443a8cd10f061fd409789191b4212bc49388f910a60b3407b82df0dca1ce470289089b43224469f8cd10f061fd4097891910ea0b3403480650952242447c885301ee0b7c37287391c0a1344493478390ea02c40108e250436371418b82cd00c6019c032863311f217b43c1882104ea0d340b680ef1e1a214a3c1c4b3123212e4470806900c6019c0108065049e1e0c0b68347127e08c41e98da11d0d38966c188211b8a12e425988e1123201a40338853127e07fc11883d31c4936866d082e51c89408e22b8f8385be3726373873a999f018c0338065199e371c1298dc89b8b0c5c03180651b6b071c0b94d83862e018c033806504de09dc1a6863302e533466688d8310a607fc7c14cd19b0621d4058802100ca36d410d8cd103fe214a6dac24f002e00841074d8390ea0b34058802110420c546da821b10a617bc6c181f51b0b1b8416e4d8380c6019c03282770b3e24c41028cd19b8a0b946c24cc399a20b9469c8d8302ae330a6dac31500c6019c4298f8303ea081413b859f126134fe057801f0219334603180651b6a34fc0ab8cd0a043019c03282fb1902401280fc23105f6165c3be86f4a03b17ac3c7c78f0f31406e3cc876d0a3d4066031806700ca334c6db81571a81405e3be8596a02b02c480a4ce78a02339a80ac0a7057d3f1e00b8021042536ee36585969aa704bc48a4ce78aea148266cc06300ca33647e38d5302aa339a66cccd91b7535163738d44a027018c0328db919ae055c6a150119ff60d72806c2c71e19402e00f801702053fde479847912453fd6430847910d93fc60318065096e3fbe0e481729fdb02c405382ba9fcf19ac3cc4fe588f2110446bc8d70f253f3667684549acb17a46b24d458f56183266ccd4502ae33627e3c15102a632ca677c15519dd3f0e11887b11f020bd20f7c1ef03e217927e0c62b0c4a0b547dfc5e503e20c32342c05f04fa1a127ddc0d5069a0ada7dac545076d3eb606e8e8a9f47018420b867c9f3f137c2664f8781aa3dfe0c980ba9ef703540ca80ba9ef310a41df4f779a4600bc6bc4f6f888212427b2c5010a493d7e1f683eb19693cbe7cc8ed89e2f0ab477d4f018b7619ac3d34edb80b63a2a75bc48d07b13ad62ab821c9d4b1d843d94ea3806e3f1a74fc067053202ea74ac0d701ba32920ebc4eb02d6075a746c0eb1e913a2e0278f6e9cbf060c09a8fbf0211020e15a83150b42020c13a4d8d832e039c08642c188423632136c26d019e024215cc2c101560ae271bcf350e0538ce25c808b02ed38662bf8579158138362b785ba9c1313fc2904e05887e11ac22b4def89fe3dfa6f4c487096e13d26eac65b0c71373632d8da785d618726c6c3770781362e357815c9afb1d8c3c043a98bde1e621d0c3a1003a0ea26b6c0471ab30fdc699c371074534b616286e705b933b639c87b2991312c40458c85828205d2641c7b10ee6166263bc65d09e124e639a845492671e643be859a92531bcc79a8f8e923b12cc488c141094d240e287802a91df1ce43d4860e91af1cd422b48bd8f42183a44ec5c30a3d222e287850d00550bf649982fd0ca624e42f48655123a018402f87b10e8e1dcc3d0859b0b86183c481846b11dd0bf66be82fc8f730c4431c47598c1e07367cf833e837f07340df80ba8b830ab412f42fd8b8224743ac87b912220bf446b84331179211e07b815c8fdb11bc30746fb88de333217ec8ef0b82247426887ed094e211c32485d10bea180c481893908de1bec17e48478b82247426887ed094a24cc1ee84a700c2017c2d285b30b320a843c2864d0df2174430182fd12711fb62e0891d09a2176c326864905421fb41ee85b28fdb170448e84d10bb619242d2843d11de018402f89330b321e043be84f10e6a11a422a83811a5a0ffa17ec5e90b822474268893305fa1b2e3be879885fb018402f85990b3634d42d285cb1252193c2ce86390d960bf444547b980ba0184676475980ba01842578ced12211aae18d833e8d473e0435345c19a66017402d805f0f7217044888d6d113a356444586ab0c7217542f385f10bae23bc49c84790eb21c343f6814118ee) (ReplayFast.packedGroup 6 0x12348104003816201a4033802100ca23cc48a80030bda12341a847cd842e19e21a5c317068e196c301861b09760d2a3e2c4ff0bd63bb21a5c65b0be218e405980b1069616cc324434b8b0619842d1432980d2019425984a885a70b4c18b83470cb602cc05780a70c060ca426d8649038e3e141ae4329862e018c03284b31b690b4e3018347016602bc16984db00ca0d2c3ef88eb065223a23c1c12f1bd50d2e1a382d105a61e0c32d861d08d202cc05784db059a01a4031843f0f8a1f343f5890d025e0d2c3268661063618cc17b84030de60e0449c47cd897a10e445747c580c6348405380671d06094c7488f850c911f06058802104351e0e05980af09b6019440a87c510220ca609784bd1bd50b4e168834700d201943018329095212ac25d843d05a51cfe40a8435100d0b4e32d861b0c3a198416988eb119610c445442d38cc20b4c39f466180d2018c01180170cc201a4031859d08091cfe2f684690c020b3445a834b0f06247c7a9873f0f2a140c491478380d2018c01180170b0619861d38400869722d42f688d307123f32194c0630046005c03384b107460ca445a88150fd623ac469838900ea34341188922865312c41a3865b0c06187423483291016201c2f6843f0f661ce422a838910050ca6258834700c6019c19482d30fbe23cc03a82311a110b4e2f68ced05a50ca625888cb0bda1ecc39c8e0509621f6c07b883285a710fc2358e0508aa0b4c07b87db07121f5a169c833071220ba168c34700d20194168886d05a621a443085ed0f661ce443283291c0a12ec25484b30f9a03dc41243298bda1ecc39c806300ca11ac21f83270346115c077816d0f9a054480943279d4a139a169c2d30f9a0c5c436806300ca21842f68865064e05d40778ced1c090c9e4368865097a218422085ed09722174779887085a704bc436848b016602bc03284db10ca3ecc25e875319161eca168c06d10ea0d1c16888410f9a04bc3c187fa85a3196c1a3806900ca21a425784ab0bb601c6243861c80db34fc1a58327106e0ca43e6886d00da209c434406d90c217a409784410f623cfc3b986c70922105c09787c100c60164033806510e208c41eb8cd31b0e408403680710316172c16982d10b2e19842d58fb68f07019c0328ddb046221c21adc1d302550d461668d890c461be417b82e504363742194c34b064e0d1c41b8329204a0d441ad88eb04620b34810812f1a9e23a21adc231059a018c033902106b634240a981d31c050d6e2f487470f4217ec3f6890086a323cc2fd85e90e8e1e84307847b11850ca61a3834b064e20dc034806706a212bc25a832904620d6c3f387830fb50d6e16685e904623f0c311902106361b6c1ad902886530d2c1938347106e0d4425a84af0fde018c03288db1aa60ca21a8c7eb06a212c4486812f12460b347f84351868e1fac469807500c6019c0328d0906a2335a41bc841106e21b23c1c3d31d01173e2e7834f8e721152193c3270f060d3c26e8836910312e4202434f8f0617ec2f4834f0fbd20de16685e900c6019418b81c702e605b425980ef1e1a20da3c1c4dd0bd2018c03287cd062e3fd443087b30e72071c0b9816d096603bc48443278f0621841a583471a7e0c9a3fcc4db0c9d0d6e1ad80750546097a193c5fb0bd201a4031805900ce01943a387a10c1e11cc1938904865301d466b4327859a08c47e18ddb1b3e34247408329064e01b42068fac8f0717a423c8f2f08f217a43a387a10c1e17e4432434b868e1fec405834b0f8a17ec031801f002e01943c188150ff2040c07b81d310df35446a181531961209e2578d4e8f0717a41a7c47919990d2e2fd8317108220541a58441110212cc408434b88f201a403180650c1e1e84399845708aa03bc0ba84b9100e0fc41f58d1c868f0bac3c1834706960d3c3fd882710dd22060348065087a1104255881090df0b342fd880b0f8a21bc237880c90df1fe407b82df0dce1eac30748278ff617ec18b8841102a202c23c860f0f421ccc0e3806300ca05cc0b684b301de3344408434f904e0a8c1a783450afe17a471087470bea1e2c2dd85a50c95209e18a806300ce09d4137859f1f8d1ffe29087d18eda1b8a1a5c2eb0f0621542fd834b0f4238521a5c3470ffe21bc69f82eb0f06215441387d1062a17ec058806300ce00840328769043615fc70a87a70d8619ac44081f5111209d41518345069a08a466c834b05ca23e40a88155198922262cf888d19ce2222440c8270fa201a4031806704de0a8c1a2834d19c60d2c4468ff30afe164c2dd486f85d61e0c42a83470ffe209c805483f858a0b7a413c8411b0622140fa883f01de209c16282e10dce1eac437483f862a018c033806502da05d41a6863304e90d1e1758783068e20fc42a4841862e018c032884090df3b642398880907f17ec41387c983fe0b1480c82dc868f0bac3c18d3f107e0d1c010824f002e083c3e4824f1c3a01940338dc70162008410d83451f7633c23e4c1ff0246047467187c8868f02c412780a705760d1a426cd8b0c450d2e0318065198633621a3c231069618dc31482eb0f060d1c1ac831b109a21c42fd82cd1c8a0bda426c83f06a308c41a848458bf617dc43743518bd221c46a985fb095e3fdc6664347849e018c00b8021068e21141788351041e33d2422c24f002e0084667434b9a7e)) (q (ReplayFast.packedGroup 6 0x3bcc407843509a2204a40dc5830ab6156414e842720063d7429948058bde1b2a382c5ef00c2017c641805b00be3b842db825e8da717bc313806100b6017c382859f0b3a236440286cb0b321f7c2cd85a505fa172c303864b0da6205e770825e8da70c6c15688951f861b4a382c7050bde189c02d805f11aa168440b892b1dc2097c156889b0d960174030805f0b321f7c2cd85a505fa172c3d886071f02192c17d832d110d1c16418881b0b421c1446c483180be016c10482610db617bc311481b90361c1669a85010f021d8c36ac2051a751b4e196887a84bb0974369882d0b4210cc41846d385521fda12ec84b1c561e1436d86d304ba0bf2369ce2b0efe1e2c2d38e0c84bb38ac3c0876304ba1fdc2cf85a1108620c428085790e0a147a12ec6d310a2016c02f86d504ba24341008583108538ae369885100c21f7c69a82fd1086160c2cf890d0daa1fda382c38f10691b4e42586d30f021e8c70a85f910711b4e030805b00be34d42cd88430b86167c70a86d30fed1b56030805b00be1c14428825f0daa1b443d187731c2a170c2cd46d38f421b4c12f4e1d865a192a382c62700c2016c02f82eb1052097c70e86d10d9e1dcc38287df067a0bf418d86050c953876030805b00be169470e87f704be1b443b98599109538762cf8843109634d42bc877f1c071e2c2dd4ddb8ad208047044291852208826e3c1e1043d3496692860e9b87109414d85b29b7f195432640498092040a2c9ceb91d82164c7424cef871e3d92670cce119de370a6dac0d3057d25465418bcd01ee2662436c5810afe2fda3f3c7e70b7503b6076886c86f7032c1bd494b929225441c7894a9b4317941b98d9f8a2600aa6c5c4791ac9361e1b183eb07b1360e2a8888c92bf07a4795403980720f3428e83989283257c4a0820512a1257e0ff820112bd35c66b88b8d08de2eba6b8c46b08e62e526a9c1c7062e195c1ab48218bee13fc410860c9aa30b147764d4f897205da308cf990c21346e0ab8d1a9a87110422a4d09805e342269fc4a102911a161078534846f08dc7de86848ccf055c05f866699c3055c0a88ce0899b118c2668d218316347623181089a37095c03b416982d218e268ac157017e01e2686c02f02aa03f2685c0fd0d161a8243cc03710f134260ab8d7099ff095c03d4cf58a1614ba264c4c90dfa1a6a678c709067933ae1188ed499cf1b9c17144cd8d361bf42664ce38bf2183a66ec7d10a4d33663018618999f05f40db4cc58b8e0b7a661c60b0cd21e7a645c71b0e321a5c340800d021124fe28585308f2301743c8493b927636fc0aa8cea9277055c0a88cdc927316840458408926b0d9c1ec492783063eb2491c7a1123f1b7c16e4919840a3e2a48ac2090a4d24363018f26921310fc7a949058b3e3c6a47ec59f0c7123e639c88f3887e1152475c2eb0f5d23a6162900891cb1c04470c2af0685236e79482dc91a73824468c7d105b9233618c8e3291970cb41878358918712cc31c48b59b923e3a455c50b0ab922a6188830890f3030c0c38155091a403c7f1887891230d841e283b2911b10a41e0488987ee22161b883e090f303640aa813690db127c7a4486983d6086a432c3131de921861bf85e490bb012429a485583aa13da424c31902e613e40708f48908b10941bf83e2906f06fc3fd48338f321df42ca482f8efa1d42412c12f203d20863d087690a3d056e3a5815a902b0c3c31c48118c0e1922406c65d1e31202e1c688078a02147a401c5c50b8e408a3fdc4b709ed1fbe31a86271f191fb60c98e9e8fc7172422885248fbf169c28185948fb70c642d0808b04e91e9e02380928b1307d4059c5ef19fd01b60018315014e018c033806d0b3e3dcc13b406d868e01b4059860300d902ce2c482d080db1f6c058806d00060c541a380b300c6019c3ef85870b3e16cc13a8277054607d4058802104361e9c49d8875127e085c2d38e5c8f4f211430687a10f4e1b7c3618f8b104a3b3442447df8fb60d1c05980b100d2019c3ef8e851d7216cc49a85931d811f7e3ed80b1068e02cc2d980b10042086c3ef87e31d811f9e3b1878c8fc7169c43847df842e396a3edc7db0b0215bc45f47db8c0e15fc1a3856105a201b4001831500c6019c43a82cd0af224c42cf827710a607d42f78d848faf1814168c65b0c3501b642a806d1bea2242001c00305a222446fa88548f8317a47cc47839d0a348c1298e9285a3000c036c783110a10e443c4003868e000c32e82d100d91e0e1a3865d05a3180c038406d80062104168806d068e20843fa8783096a1f046a789188f83208442087f5059a04bc7f8893e8f07238403a8783046224fa3c1c06300ce3422001c06d0006249c21c88c88e7f17fc2818eec8cc317d41a8c31b0c950b4e12b8d0880070b4c0018351062e2404472873f0bda018c0328661064e11040d188fd096605ca39fc65b068e11a477f46618bda018c03283270f66068c39c816d01de115a1a8c2d30fc6000c169834706a202cc057806511fa136c3c14351868e018c0118017101a2394455834b119a01d41c483a31a350d2e258866080070b4c03480650976000c25489010962233421888aa80070b4c1a38003120a23f4406806700ca08c43f1812f1bb5000e1a387c105a234fc1a584b900060d44486843511a10d4639f82cd00d2019c1188e810462) (ReplayFast.packedGroup 6 0x136c05790d6a2170f94884c423084a3e12880c12d2201441e28185a70b2d44162fd85f914a918462f48610a2070c24185806721f1440625d9062a1ff0194033830aa1fb0c4c87c802b21f704f485650f985aa0b5c01550f780ca018c0ba50ef86160c2403385dd21dd3c362f78f0ca0c7418c87250f5865a0d5a879c2ad149543c658f8b1515fe2ccc25e8ef2a1af066c86b4adb93ce3c5c56d50ef8cae0cb479c830b21db0a6c32550eb8bf217ec5874fc1828243541ef863d1f8200aa874c0b909b5439e1838f310bc9439632b832d0c99438e3d88f3f1db943861b883e2a1bf17cc16a850f0bc9437660b843317e1436e0e58358a1b307fc16e455d8aba156c21483b8a1af02d40d08f38a1ab17cc2ce88649deb17ec77a420f83ce083a869c12d09290d0618d81a3068141f683e80baa1a30b1416f90cf868603bc866c1a302e1432e23b9092a19307fc83a50c788fa43162fd9060a1871d1c3808342a18316942dd50bf886a307a606c435181936863038da0a17b41d459950798e821d3a7c2c65320f115f62ba857d17e920c61878f850cae20c285dc5f920c142e65d38a3b18be2c74156820911d142de77387a10b96247a85ac5c711a142ce1048d2ca16307fc76650af947a41dc58f40938f021e8c04950ad861a0c2414c82469fcb17a47f250ab9f26183a7f2d0610f26171c7f2500ba016091a854c4451445429e7d5833ea0f70a8c83d50a5888a30a262ac5f70bf231521a7c34f100d1dbe1c6880b069f0d3c3b750a38882428621f8c46a13f17b43a3509d82ca09da787cf0f100d426e1c7838d1785402e287900a8a3314647765099871e3f3284bc477071a115284ac12d045e0c32849c4411f9942461628795117934ee2b088c1841241722acc5d10ba61562125c6331182092c2128d3a8d9308bc3644831865a20c27c1cf8308b53e7600d8f9ca11f051419a84a70bb61932819c46d087e40ca846c2170a991e7e3ad879ea1170b142ff8668a113085c1d68e48920714dc298839f1205421e83a8b08a08f411c61950858fa20b8a3f6c31309620f740a08895094e177c2f18f21061214d41fb817320fa1fb2841c7091f5d4206237847b17ad3f362f68fcca0ff01ac131492392463b62837c313028241ba83ec081038a05ca83dc1a3068541e630186488acb16942ca40938bee1592022c045012541de1049075858a0b72839c38f0bda1ecc3c98f190e4a1d8c1f9825519dd22562598313112921861be886099cf339c311507188de11e4624506f894e175431c4d2d9a5a188a836c425017541ae022808ea0d311cc4d3506783560dd2832c2a304e1418e2ee8e2a8acb15943064ff381ee3fca830c5ef199933b6676845aa08b411463548319062193282fc12d092526c623789b0a0bb1404787852092470b1449148338a0220ca82dcf451c091d7e273875f0c153cf679e8494a0b3009c1f350578aea15dc5fe4dd5862a375282ac5e90bd62b02829c6531e8541462fc8ef4a09f0094013824d01720f9a81dc0b5016e40ea826c12d1a95412e21f8776a09317c432c8638a08f11cc612504588d6314a821c37f07cd410632a8810a07f195c324503d83da3a22806c5ef201924ce39c876e9237109414d903a8b7f246c2de85bf0b3620bc24a491b8f6224cc79f891a83e307c40f18530a077093401483e69a4b17dc69287dea07311e42378c4ca06f15f43055035832e039c0a44f1f8f421b7c3998f1ea067372422b503183ea0e0429a4f419da63d047024f85865a3e12817c5750c2133163a387930f423cd4662860ca05b172449950298b06142c814501b89fe158c80d4cf58b0633d2815c5010da940a630285589af716dc6bd50278dba0b72812c47308fa2f1a80cc0f72031408e7c3846d1545408622086c71e82115280cc1ab107e38de71b8342a027174431c4f858cae3e126eac5f11ba936666cc8340a01f0eb42a3500b83c614d27fbc0f71c093fd61c68f248abf0ee42af4ff38dce20fa7f8c39f041a14d27f2cf3505bd3f8e2f485ed153d3f1e0c780ba9f7b3cd441f4fbb873e10227dac2050af23c427d6c47708f22fda7cfc28f057d3e662f58f189f1b15dc4054f8788ee11ac53e4f858c9e19343038dc29e87180c3264f2b81c2040a793c47708f211ac5ef4f1f88ae173416f4f198a0224ca426c5ed01ee213277fc47708f22a2277ac4731999234e2b188d2909312dc424423d817e08f2410c5651041346e0628d1a9a1302fc6844eb588223e7a1b6c19b06d9343606c8d0c99ff00c467f4de9839237a2752c41d1f693a1e061900e83af06540eb4e8585263e1a72fc0dd1cbd110e25b84428a0b00bc2824c898626322246ac4b311a9361e2068d869d07066c69f4d15805e345249cc4b9127139162b18e089c670a7c75a4107809e041a715c30f1e3d03b60cd80ec99b3194c66c428583360a12488c6531e85092e1f283e300520df4488824a9c1b006c00e824701720f8a69dc6330c4e192432785db0606129a48dc5c9092923560a084a8918318d431988958282129c2f1830c90f7017402f8d4a909710ac14d80ba9063177418346d38da60972382c20904c11b4e38286d308662302402c1cf0ff51c1636987050bde189c030805f100a34d42cc87df0b36169417e85c9102220c425d8ef3121e10d4268891a9063189c40884bb0b3e)))) (q (q (ReplayFast.packedGroup 6 0x16ea5c2c2ad0f1d1fb679f84908c7f1d3c39a8d4285a30bac168404783e2011c18988c4808f07c418980470966050431f8127921a049c66c463f8fda07c432990d50b0615842f7863f0e8e1afc5c2463f8fda07c432990d50b0615842f78edb1dad011e0f8865321aa1fb478380470c7d286e25d831b20a518fe21a8a1a808f194c86a8ed70bde194c86a87b10ee61ecc3a98047025a2bd42f787b30ea63ecc31186e71431011e2f786230dce0c4c31f8c0105863c3416e80ef03ea14c429986331d4e011c0ba4a1b8bde188c3738a1b21922bda57ac3d31dba124c2e484bb0b2a16947c24a199432432457a4f078ac2160c76b85ef0e8e1afc76d8b85886a27d45698b8503fe0aa47664edb8e8e1e2c21a8edb0872281276dc2ad0b7610e42d38bc09daf10d421c8bc29d1f0e247e64c018c7e42b4790801b00520e8c2994b8d855e16ea56dc0250052113a3f6c1f106261fb4462c8ef0282435a3f6c1f1062623144868cd91e0e3b6c2f7865321aa1ecc3a986230dce231466c846906262b6c16282dd03ea2e3460087ed21263a3c1c0812d0c7e14ca600c1ff14392e362f787b10ee61ecc3a986230dce1d1c3808a2718022e3461582ad07a63bec3ef831b186a414c28584bb20be3b5a56dcb0515f22c5c56d844106363bcc25d90529e0f290c40c8b249db712cc0a08126903317bc3ce4127824e2062462c65321aa17bc2b08583118a1d1c35f8edb09821d1c3c585bb0866169c5f64edb943a2be476d90b118253bd63ad87889db70aa450e4ed7858a41d41a182df03ea068c07785310c6605c2463c2a70b75130615482af13f907c60f888c709822a4c21a8aba898307c44638fe31dae3b6c23c84c09db7294c77a8a949daf231c54c8fe31161231e09a81410626231c477c32d21dd231e0f888c71dae23bc21a8b8691df07c418981350282231c76b84b3086a17bc51088ef15fd3b5e46385ef026a05042598313148a2ebc15687470f261c0479a90d1164d3aee21183e29c1b03bc0b848ef858a0ab43a38f0d0e02433a463c13503e23c9c47785ef118e1e4c862873515a62b5c5688a5187123c92477c8c7218a2b52463c5ef028212cc1898fe50c4603bc3848ea702e2006c0d190ad067e178c18d84ab1c1a0c2a462cbef08663052346c2cf0d1a03ea458c6fb154521761628f0c8df717e437d485b89761932350c5ef0f263cd483a8035058a1ecc3a98d510a121a823cec2c50f261c9679a90d88d433bcc3bb8edd030e141c1c8c0d91d7504d60f8813507221a84549843115111a8609a81f107220af47f184c1898210c47978a4e89833cbc52843f3891e440424a43cf9db2294a1c8c2bd151e2a0452c8abb15321c94555413583e204d21c1c4bb091d04d6177814f079e0fcc1c8813517d210c460741358bde188c37387b30ea61ce40a7879d1e4e11042f782ef08ae424c07980f907120e0c57888c7118a28545fe8ef31dba130409a86a10cc607ec83a479d9d962f121c8c5ef08f21e741c887470f423b6423c85ef15ce1ecc1c4873908aa171483043918f3a110423c85ef05de1d1c84987b30c4643143d0839107120e0c39c87530dce216c42c8aef13be115c76e8ef301e6130409a86a11dae07ec331479d88f2431421c8ae08e4b0e242fd88ee87e743742f786230dce1ecc3a9879d08f640e41218bbd17c2283445888b307a60b142fd84410d8e3c3416e8ef31dda036407c81fb030e141c75d43cf879e0fcc5e9843118050fce76d83f31606431c5e443f38bde1d1c3d087b10ee6188c37387b30ea61c94783847d15c6281c5e882c50bf60f4c16e860d03ea15841f983810a66142c3ef885c87e70f4c1f984df04aa40b42474f07a18a10c45714edb95e6431c5db43cf8bde30e45828bcb0bf633343a387a1079e1832477c8ef1a853aee09a8f6b0cc91e762f787b30e72431457c8ae90f3a2c5a756ceef1edd3a9e0b88175019a0242747c4411db936a600d80290745368631186e705ba171c6664d778b1a14ba68fc39d0a6921765e7847d18691fb686c8a368d0b12e42ce80871f751906154825a8c7f178428790ac873f31742208c38857b0af4544910d15750af615e8eff08fa29ea15eca8108f62a62121cb0508f62ba20f8d0d50972167418981f10282090c32083090616178c2f082d700ce12ac7e08087073e21740ba42438b3a1fb446a41f1a1aa12e42ce85f30d0a0e741cf82431e0e18ec87c90fd057a00940f88da10b1918ee03180690809090e12190d50cae0bb2216c43f1f990af618990f921fa0c1c31f90de84871a14189839d073e12e487b90d50cae3c9c24490f921fa009486f86070c7a18fc31d83bd22060c1c8898139048610b46a781c5057a02ec2058d771b523a3c7538ebb1d5a347c06b818b01860a042318eda885b02046b6842d01753c9e8408f27204a445286fc025089e437a888d0f9060d07ce0f982430175420688c9081222144666118c3908ea2f2a88bc065004242b2342c59d0d0944465f8846d189d1a163429110a227363408680b51e71444686a84b90b3a0c4c204911100c6021c2ee863f22260c1a888c4b90b3a10248888063010e437c87e5115985211c45e95113a016090c87e51118626177c2f1844f0a6a04f47904685805200742868684a21f10d421c8a78a21b11c455450d78c060cb487289110856) (q (ReplayFast.packedGroup 6 0x146e2f58127062621d43c98f35215e22dc84985010a3642f245bc5eb0f263cd43d98739215e110422b80ef116e41d462f8209146922de58a907921e212f409684b9219a0c9a43ac5eb13b62aa45598eff158e1ecc25e8a8d0e721d4c1938f6f152638140d1812d09723832080c9dd184e049c1898141140204045998a4b21e60b1410488e91dca0b72080c127184e28042f585010f263cd43b18101041228d460c89ea8203049c0a084b3184e33bc83a8aff10ea22dc2f18101095528062f58a5f15523bfc5638601087e14047e68eed071e0b0c45b8a9293bb309c6b884790bd633346c589f9140227742fc843f0a020b142ba8cc29b1717ac2ba8d8b118217ec56e4ccda20a33326b8cc270bd6049c5cf8bb514ee10fc280879318be2b7a613c1271ae2309c83e4ee7841214042ba85f91dcd309e2f5908308e62a546138a23210f15d446050838bd640ba45bc141116d41f62f58313185228b454f820921020ab483e5081825a05044998c30a0fb2c2c47490751dcb0c6c371830b0d9e08bc12d4d71972a2e2453489f7172635c42fc82090aea182c7728e24999b17ac6665079962a24cc58f50739b92116282fc7ed0db9412e86d80ba9b0b0e3c6c2446788ce12426c2c38d17790ba61748cd88f6f1dc43628ecc826b1edc3b34127826a049c0238b21186604d40938047147e17b43c98f3521922ad209ac127026a2ae45928a4304120b142f58d848fcf15e415787e71c4940863b887690e121e2c80bc33d1e0e16ea46dc209058a236a7dfc313004a43ea794c6011e5241d27b4c6690ece389272fc6531e8622e426d467f98be1e4a09ac1270a0204d472f85eb0f321db47c6867f1501397e2f58c2b1532308c5828e5f088a3c6630082c51e51397e513907716090406259814106260f7c08090f89a771d8c7224135896617c402383130ca618e409a85a298bf0b14300877698330b14300904a981b04b40b84afb85860c22546c3d320e527562f58746922b14042cb48c5840a2bd20e2cfbf2159069e104891504c21b6c3b841018202021c0ba41278626231402381a7026a07144ea8a8d024e10e45074127897217bc329831315e63c5c2b0831b024e3d0c45c813909b52a3621c8b7493ab10e433fc5ef0f26433c3b1902a838b071421c8a82838b2a342bc81c513aa273a0e2c5790bd62bca09ac6530be2219425c83130282216445b85e3026a19fc48e830b00d20fec26c833302e6071405d4af5a0ea1f4471243d787aa0f5c7b348d191a238924eac9d913a22734220908313a92bce1568f1715a71d1c18d878b05ab4304488413585aa0bfc09a4a9185362442546ca6714ea29b45388a6908ee2a2e1c6857708820d3a50fc7990a02405a50cc5030bfe169c50bc2170a9124ce7778fb29173194c488842b1e8522de25c88590626445c186830905320cd483e485989ae0f742544467a0f2119a374c42309b51a86212886107cd1a7e363863f905e16522b2c4591266201a0d3c313118a069a240c2091b0910be31f8f6e834f069c2b28047085e2a6c21885ef0d4110be5418a0f10322baa174c2dd0ac21ffa0d3c565034e17ac54e87931e6a28ac144c209210d069e2b282890aca069c2f583130f263cd453d82e9028212cc0938d3b140d0ba657390771415069e0d38289886217ac3c98f3515162bcc83b8a16834f22dc2f586090626053c17787b10e8e1e4c79f86e90ee61c0479a8d35218e0f4c8108af51e3220cc76982c3025a08bc2d2828906163e1418d84bb1de617142248a7d1cbe0ba40d384810e8a1a7c8538f0c834f0c9c063842f034e3da2174c05105d2216245bcb6d14d217ac3c98f35086227d483b8ad28acb011c2f88653062628642b28c1917ea0e2423b909320be317a2b2ca190bda17c43298313029e0bbc2b288b720be10c460548b79506283c3ce8aea8acb17b4220856508622a44350cafb0f3a287a2b2ca83177e22e445b8aeb07a60b1477987b11e1a12ec3b986a11f0a170c2b24a198be2194c18990b11432417c6064a19a19611dc50c8577210128661c685ed0f263f3479a843f14322a32865c5ed0f263cd43b190c719de0e3c403856119b211a47e6843f14fa0824504505f8966417a858c5ed2162426c86590cf95de284c8598a86a16342c422085ed0f263cd4863838f1de6137c84950c7940a2b8483b8a78a16311dc84ac38d212540862f583d30f623c6484a8af48d930f4c1c78d4320421cdc096877d0d920c32841c4770edd42062f6838f1e1d417e2d18638a0730e3c216502d8bd62302812c4bd09cd3f96856830d004a00a422781ee9f7717ac82e4af59e7e1dcc57a4f879266149a0f8c38f069d04d6488829b048d011e0238135153204d402381f10ca643547f24135808e04d47c3902315013e1e09a81f1008e194c55190d5087e2a3c7e68389150104d60f881350ca6435209ac1f1026a011c7c38313096617cc32986391f7612ec2f684b302820c4c3d983270e72068c0b880ef1c0a10d45464fbb8966050412584a8826b3eec86a865302693eee023831303e2443c55c8aab151e2a6422085ed21ae274c3298a6f055a3eea7f2c4351515206e285881a9f83169425d8f849f771d1c779870109760cf418d8f428ff3195c3fc4f218c0e192a783c5a50636244276dc2af13e53b5e84186229d4f108c1f24c018552) (ReplayFast.packedGroup 6 0x2c7c78c90ae846f072427d4087810e0c4c1258261046e28b452586c9144108de125808704c21a342f58313069214041a086230f261b9c1c386c9046d0e1e3468c2918be2c2a1a4cc3f2132307a1a0c24b010e09841898a9f0d922a4a125c087049609846188c472072303a186c8f90dc909861898015096e168c82441f3871a2eea043c24b002a19541899117096e0d04043860309861a340f981cf11de0cb41ab835902720c1c147880509f6134c05d80810242353a0f9c6030bea17ac0f98a4b13d614046a841f38bd6092c30187b11e7e130c00a86550626445c10481f3025a04e4248849509760f44130838106920ccc183829b0c9d09862f587990eda3f347b28c3e83e7180c30380150caa0c4c184831b0c8a165a043c24b002a19547df8313222e07cc1a08387010e09845169093071a2852130c5eb0f623cfc3cc86cf0eda1a3412580150caa3efc1899117041209840968491092a12ec1e8864d06660c3431684b70ff60584202430d8272119c2f284fd0a4a0e041a442618496005432a831306120c347998fe5066a08bc74f862d04c2134c0358649084a3c12043c313002a17c488b8fbf04963f9423385e509fa04e432a85110666146c366859b010e145400d869e8d9b1104854469f825a17ac3d88f3f092a0f441d383488a3717ac10487990eda120429043878682092c2f583870496005432a8fbf0626445c2f585f11fca119c28885e5063613f485c851b13ca289451782c50c023f6a28dc5eb118212062b0848719b10d0612580150caa3efc189911709020d040f9c1cf11de0cb4872835902720c1c32584d312be0a3c79882470052078c0f9844f07ce0204288862d1e0912063018607158e276c2408ac48683146c00a86550626445c2f584b70d3e2a7c4ed868d14ee1ecc39c87530e8e424c22b8701070203bc1568341025a04e4363849107a212ec1a483330c990d061898309068205c234fc24b002a19547df8313222e17c47f2812d0272119c28885e5066613f436689d9139e11042cd808713ae158c2d3834f0df61a7a366c313002a19542f891171f7e092c7f284670a220ccc18d86cd0bc91bee1c083d106911b3609c8313002a17c412591170bd6166c0438f1714ea12045394087802a04e4189851321fa021c36684d3037e410c6a7804b06911b3632a86490ff616bc0df468d888242922cbc59703461fea2cbc5eb06ea165a2cdc37306fe0d222cbcbb509022eca28dc24b15422a5c21f8fcd071a29fa288d0e70c95130e301860718ca28f463184818ac6169c08044678272195418985db089e0dcc1be8349085f0ccc87683068693195425b840102c202041a487fa8497005432a8313222e12dc0a084d10612423c46a906f0666092c7998859017510664178edc87af07fc49143cf81de21721cfc5eb09010aae85a852083f714446cf412784120b1479440478bf217ec5864015802a011c0fd8127186617a437d8c4883f7049c00a804703f60aac2f486fb14650aae0938047002a07ec2f484791e5e296c0ff8da083f72a6c58385e90f3a28a2093c015024e011c1898c6b187617b40fd88ef025a05046308eef1f66314a0fdc047024e2b046358a4718e617b41558c6108820e7c3a387010f263cd43d98753176224bc4968931165a0b1483a873f1e1a081c0fd8c7101de03cc30382ad1e2e0d0c1918325034606b41e7812d07ae1b1a1e7c31302e23ce4185862921d90e7e1cf8bb0855717b43a387010f661d8439c8793176224bc4968313028212cc6298b2d08d610fc7028c5f01de03e407985070a1205c433181a3067e139c1a18323064a130c1558680873f0c6c78b43959f4a10ea1c3c6e1215d0b3e22b845501de147483f8d4e846f2a4c83b8afe820b3cfc7b741018bd61d1c3d8905d0f161dcc2dd82511229036e13e8236802b036c189810111de050400a85eb020a43ac1678c4d15462c3c6208501058a3e22167c101002a0c4c477814101b604142f586fa820b17ac0938c6f189e2aec1cf8b270a0219fa06dc313020223bc0a080150bd6049c61b8c39144e308c6158b050a0243ac22288db15310056080831311de05041e7810508f2005406d82cf218a2c4a167c5eb0a020b3c2208387210e278a1c3c5fb21210b3e8628b0c81b711e485d401588f20c4c4778141025a0cb432b85eb220a00545538aa10a02110445e874d0efe1e5424882c309760c1c327822f0b4a165a00ac4790d9a2ac452b8501087e11e419685eb062620ec41e8ed90f421ccc3bf87951c0a115416182cf01b60e3c1c38395060e005411787230b2e166c20c83d8820b0f3c080831311de050409685eb024e053c082842f146a42cc58a442f887e17ac217850112663192217c7930f66317c3a98fb3163d04162f58aa9156621444278ac714be3bfc21f84bd1f661404300842f08ce1d3c1c38395020a1cd43bb868d1c090f3e080831311de050409685eb0a360f3c2f590510bd6288c8598b00879f2a5c54a84731f661d3c3d183ce8a370c4c4778127210230a2080c101024e146c43a88b10bd61e4c37d8f35146241dc58748b18202049c28d88750bd622c243ac5eb024e31bc5228abb0af2230228dcc371872289c54c8ee71845040661385eb020211e48174101984e17ac0938313020221d43c98f350ec6146c2358c59146a08247b2845305c5))) (q (q (ReplayFast.packedGroup 6 0x2c7620a836707652c4e06c817b026d2c260738e8295f70d841e28453072d2bd67c78acd9b92381242dc31b10b5234e10288d2956305042f183088f3717742ed8141123a0c4c3cd4a9d82820c4c1844a8d825e3eca545c0f7107d294e41884a494770b1c17b42e7859a0b9a519c479215519a61638668945f0b3418e82e6945700bc68d49cf8cae273a179c08b05e50b5625982d4900b19744024a298b423fc2060c0c119fd289632c8de883af03340eb4505817e141239bc6530e6d24b62cf892c944717bc82a4a018bde35424f1c04f1ed9206e0278c8a8807181440d4401880618cc20049d782fa22c2499c03f1ea122f671b8f8e90e317b467647c1856a0acc05d47ab8caa12bc4eb47a9865a0d6415a88ee8e7b1c047c847378c0619241508f428c1f181c2d8864a89df1114097849088cb17b47a643ab81ee3e3a0e8c1d10caa2c4c3e083ab09ee13ec2688487163a2c245998aef088a17e43d543ab94ba12dc4b98b13095e2c742228b090f8203dc22b88030e6e1cc439d87390eda1cf437387a905be172c57783ab0c1e2cca1d5cb09096a2bf41c484ef162612bc58e84450f8219543018f85090e186425d856108ca3d4c28f83ab165e40a459547c1962622f458444ef83a219542778b130f822ccc82984870976134427d8b1d0c6e12dc2228b0912e6297407b887108ae22f62368aee90e31cc439d8f3f0dce12447c782df025a2bec56647c19626074432a87c109f609ac25784b509762c74584893315fa111443887330e9a350c1f5848e90e317e445e47c1962617e42348b0915de10fc3d5c7ab0f4240da3d5c1d10caa1ccc3a687ab09ee12ec2688b1d1a86123c1c08389071a0f4457e900116551eae25a845507122bf23acc4d509ed13be0e886550c8e13dc13584b515de11a42438b0915fa2ccc58983890bf23c9439c87a9206d074632a89e309de0744599848709e107463d584ef1b7e064c32a86490542074c56e831b13c6068c43881d1017616bc27884690eb113be2778b330f822c4c2fc89330c1d27a67ab88219e6e3e3a30ec64b053610bc18580eb029113be32a84ef0f56048c30e475998aa1d623d5c6031666074c56e8607165e17d42e889e3034619542b5860d0f421eac36f87091f5e27a4410863906321ee44b98acd14ba3e547c748218b3e16845958afd140220820e6c1cd0c1928061c78b0893c7074c58485ed03462b744f1831b06e9278e2758b090caa36fc7a18b130bea181c599846f165e15ac6b249e186aa277614a8f7a93b30cc419780ba8fdf1954197864b052a1fba4ebc4d109ed273e18790f492bf06ac2734933961211bc58940918196024227cc317039e13e2496c50f041614c2493c02b027a440a12dc23104b50d061a0846f08f62dba491c22f1d112456315817685a739ec1698e1e916f01a445b48f983420c22474c8e91cfe346412a8e3091d323a412882571a2123a667d82531c4d236e11882f491ab00cc74348c183323d2234cc0250d3122de1b8802a88fb11f45a2847b16a511f623c847c9163035c0844875853209323b0c76113b521662f78fe2909329dc0ff8a0290830a7410e483b88c6249a417c68d214230c209dc13b094d1fb61638fc28fcf07fc114447d88fa2cfa3c4c1ff1f151d865328231158d1cfe14f821c8e47047c0b646ff8116220237dc1c904d51b2625b904881cb038c07285e485e712e417945a3858e0b145654597842e31b20dfc1bf017601fc42445259f2e3b3228dc439086a2eea23ac2af0f1d0e7e25b865d1e750d3e14a864a86832db423a8b8885d30ba423d846f17a90ba66108475179108de1c68f0e810f021c23480150caa12dc11b42d5828212aa167c4f109f6134c0df42618aee2a22125c5010b29021e8418086824f0e3c1a04087810e09842eb8015096e0c4c09385a302dd049e2ee8127002a210432e81cf096e0c4c19690e509aa134c1ac864b06ae0a5405d84fb0102048427c41278586178c2f580150626166c16a8127149642cc599412785aa049c2f5850104961a340e485250f261b2431182ad0e6a230436d82ce8497311c21f824a824f30a45168c3f161630c4222812685ab17ac5598ac71552297c34682898a023f42130c26105d200542ee85e30b360e1c14482d5069e110428d434f974e28ec5f38209055a0e342bb90210a4d0b56553843f0a350a265c98bd114562a7458482ad0aee082414488e90dc60c6c33582d485d300542ee83870b2e005416185e30b360ba4220839f069e1b2622085010bd6424c3c9838d1412317c4ef434f869e27321cfc39f088214042f5909514fa3f4452742e98a0217ac1748a2f13ca1b2450542e98df61404104848705d11bee28085eb1542295c53f86c9887e18047848f8c8b37134448e4597802a177416185970a0217ac2cd8a250d9a288c4e789e10c0219a43b386d48d3f169c807459b8a0219642f5869f090e18642b0859b152a29a452982ad088a180433486ff0f12405a34fcb03152e082457a85771791166e10482e88b2f005418984b72092178c0a084ab07f63fba292cba915162dea28dc5eb1f9a0e34867451584021f9a288c7ed0f61130e28085eb04120b147b444678346430a1a7c38d0aee0d3a1c3c659090e369a093c501024d0d26189833502720c22093c5eb024d0d061c68bc483e70e3c0f9424b8bd6) (ReplayFast.packedGroup 6 0xe465f819d803a3bf465781e91e3a329c0628377197201841b78cb5004e00442008557081a3c1465d84e5079610ec45187271e6219f201cc3af06ee32e41b78cb506be155c2068f05079a329478e8ca71976139421d872b0e2200e46548ffb1e510646008827b05063cdc65740118022103465c827f1e1632da008c179002232cc0ce81990342328c74a8cbd1e0a32ec22f81090d361bf475a4011994a1d2438e8191194e3d44655805102f20a2c34186b70022328c0cf8cbd09c606dc05480b506720cec15f8cae80233d446558051194a1c740bc828b0d021aec17282190022278a38ec27f196e02dc0308cb906ee0ee20c8cca51ea232ac0bc8191031e064c38e8ca2994b031c7ab47498a7209fc65b80b7077d09fe13f8ca3022e1d2255ec3c31c0d1d2613f8ca30322329c0cf8cbd09c632ec13583c708ba2f5a38eccb3194a3a5414582e500ba278a13fcf091eae11841e3840f1ea232ac0288179018e139468e869b1ee21c743a483b3076e3a94241800f0d0209fc55e4d1d9ea232ac0858d1d1ec93db61bb8d829ed307bc1264f6585ca32ca7abcf1d194d34760bc819d033206846518e951a3a32f27a9c69b0e3a0eda7a8c0b50436006c0548056821b06740864f43881a0d8c1ed4f3b867606da79cc5b5197d3cde06980ba9e6705fc140867c99af16e465f4cad9e66031c029840d00c2335c65781e9195a1a040bf8181196632f42db86471981335e66b82391ebe034c78480c700a6103403084e5184e1c9c396867d0d6e09ec7e281b6995b10341b38719076a14e458e8f0519761184651858d022a1eba04dc09b1b0d07a613d827d04fe0a0c6568cab03d23302799c3c71e113cc60be810d1945089e6548227195d3cbe1dc80ad00ad3ca62dc8cae9e3b048c6584f199f3a015a1bec42306f9335e0be817b19ae328a784ccbb1e0b04a46584d9389423c7266bcd8d1949332e08a8cb0925324a451d486f99ae21ba663ccc704aa09446654cc7998e094c6c94eff972a263407b8a76827712cc09d4e33888a18fa2abc3f107d632e21e0c4291c66155c01483c0821705f4230810a9def010c0814eef8096040a773c46f17b13b96745881b1db3004c1d94ecd890e18620a3c0eb028d3b265ec89511c090fd61fa84990aa5346e07b8f0c99c3338468d4e4b896e05ba31fc3d30c7e123a419c5eb106538de2d08ef68de308c43784003862a0c3c0014ce5888a124249dc93b19c902c6053801700ad02be05880af00060cda70fc06700ca37a6187830a9207167448142d98052009c16c4d718b3a14ba3c0c5ef088a0f4c62f87810b2915ee2bd8d70984b0c6471b42cb860a1792078c2cb01e20b7a55ec5e90ad61e3a54ac38f100d179e2f38a9e8c4b15d42b58abc8bcf0e3c54942ab8c4a17c41558ec915290aae6f482ab08a617cc2f885e718a608142f985f11e22314a2f3c62508f2179a155c5f30be20aac61447a189423c0a155cc251c960aaa312c6250392387c7668de91db21e845804d458bf6351483a4ed98c4a072470f8ecd08f603dc4c94ecd8be22a54554847b14f93b2677f8aa29d8f2b0410089da9d8b2ad410089d2814b01340524e87840a07fc51f4e7f840a3c4273dc5cb05b91e862fd860d0f421b7c72590748cdb19b43bd4e738be617c42c74e4b8be630941028a948c4b18947254e718be600fc10981e3042218c43168fe91ff609d2734c7150e85392e2f88f268c4b11a4317862509f538de3e0904a98933c2428f4c2381ee2a4a2f3c5f30be2179c6118c4f1892114c29e8c4c9c3f17c470f4e318be22f4c5448e2781ee267a70fcaa90be230a407b89b4839b17ec0e64e0d938603dc61c4de98be617c42bf857918a52bee01b8afa9b7b0b1c11882fa942f17fc50b49e19cb636b41728ea88fcf3e5c3f348b9865a22e48298911061e195c4f04db98eb61b724f0c9e1139d369e18e8ed5067a08bc8324d9f8a02280224ec2011c490df61be849d07cd362e196835486a316941a84d71840a0aaa6adc59f0a61100e48884031f09277621589dc91f3066c47c42e7842e0b9a34fc56d0d3d355e014802100360c4c8884d5582f608f26a8c4af096e05226a4c6330c6e09d2048c03b012104d62208501071e147c1e981349a73111469c4d118bf6385266bcd491a22335a6a6c59d0a6d35260ab8cd69a8f16cc215864c85370a6c1264a2f8bfe085c51746f19daa0c743784ce98cae2764326453d8aea3c3a29dc53b1ce23b142a28ec88a7714f4734853b1ce514f629f853d1d8d336e66d815502a233a266dccdb02ae36f2672cce5196d346e65d8d4d02a6356a68ccd4702a63552672cd5702a6352266bcce502a2335a688c1551b7133ee2bf8cfa99ff07fc1008ac0841f00fc1074cfb8af215bc6384cef862e05ca676c1ef0489154e211888483d307a42a9821c999b0a2c33e4cc38bf617e45724c8b859a0bda62ac05f00ba334a33dc7130cf526fe32c84fa8f7b031c3de496f92de085c4df4c2b8a16160c298429783d20a5c10d4c27878e392a60fc3711d75306625784d1094d177e14f82208557177c2e182aa8bbf42dc30644ab8c4e33d21bfc5df094e12ac1bf8eba97ab108c1f04207840e3e2a50fc5eb143d2eee2a2853d1d6105ae11f801482d305ac0b44ba78316117c4584891883622425a9c40f08c22242597c0d109f5)) (q (ReplayFast.packedGroup 6 0x1b6c12d486d8af221b210dc21b01720ee2128c25119e51aee1b786ba9e63078401f803899bf016c0308cde8f433d4c084441d89c61e821dbc41d076d3ca6188830680f710341f6843b1f4a01ea38ec05d0e393c8e79184da889b1794225c44d089600aa791c6550c953c7628185a70c7d188632a84f080930124777853487fb0ff4310484b884a0f8a3dac06710951e9602e87b48f43103406387a10f493c660cc8301028d3c265748b23075a2c3a66accd50c153c161968f01861e0c1a6c7c1810316363a772c04f00a2366a01cc03900ad133e10480b2895312bc26784a893bb192c4ee864c9d6f05b40bb84b311811c5e49a87171639372632b832d033935de7cb822c885b0c644da842d0c0225d2216c319062a263418889811b920c644d689b5133e11b421f842d1f9a0c644cf8315131a26b44b1831113020b1c1c0838d138a142c1da82af03ea4022216c319135a267c4da843f12c60c444c082c70bde18d44e387c5138a10b41c08d7709fa3bb2216c46d0859221621288849b930c744ba4cd78af2335a082c12f10420eac27081050db928be6e48cd084e70c741398a2e998b066c0a541598de61bdc39a86ad0ea633440ac84e11edd07b641f81ed1b4117a62f48cc49d6b142c1da4e2b818638aa377c1a306e9073618e81cc8c5718dc31586ee904304bc07b88209d5b04bc82f8f8e9c8b3c8c7774e2b87da10343cb48b5916a33426d2c0bf00f536566d68d950a3a36926d0c31d191509862ba826099c70b1c468c20511a132f607b900c904320840ac428b9f7a1aa2143c28b050e390a170cdc905c104362ee85d70bc63da2074c0e9021932ee21c84331811003e063800e810f145c0434935882a24d2651c3eb1e8524562e98914802f12d400b4abd881e2af262fc0d31e31224622e8890962705445894855896a215262ac6551979057e0af8ca2958f016c62a414d832e053230ec3330c39173e2f685ce924f0c4c4934ac38bde368255fc5ed0dc1157e302855e957317bc62f48ef861e23ba553c4d9211d215632e88548993132445844558942115248ac5d90bc2245214ec29d04412a1e00a88658b42219253ac2af2185297617588b8893f178c2ed90e5093e38aa2a5c54b157210e454347a98cae0c3c3d449d58cae32ea173c5ff05cd1dee7c98ce28ddb181481488ab1fbe24fa2a5ca8714ba2a9c75b8ead1c8a2b1c32c8601090e0e1c30c8a750ef60abc2d2891106360cf438087030dda1dac4ea85830a962b0a4eac9d5157d1dee75b8ead1c8a2b1c32c8a751d9a0abc3bd8ac30b06407455f477b855e085c75a877b0d8a08aa75ac6011d693ade7228603158d3ad61d6908c9d5b16045434ea58c060e1a74ac1c9096e121c4df4e7b87f63aea737c4b502dd39a609785109c8b2a9c711c5f91c41381e780860c9bfb11046688491181b03bc60648fd8b421ee2203c5f311f9056607b815887bf12c42ce83df073a101a664c5eb0bda2f32289c5130499331e02583a6997332e46638cc8943315bc50c4dbda10a391236ac205210a1b5220cc3d3083216526cec5ed11ad36460a88326997732ec3264d8b8bda366450d83268bf717ec68ec5e91f3533c61968cbb21c9194618d8650923f0b1448f86bf0451335e10285209997195c1878d8a8cf700cc1cb867b00f114862f787990c461db437385208ed308243b486df0a4339ec2904cc188d6089a65fc17d036132f630384d30b5e192265dc65706ae0d544ee864a997301ac6638d9104ae367265bc06b04a60b4a005c00b077132d614e86a4996700940148da912060e9a051c25704a6388a04ec47f0e861c7c38a86b50766028c04e81b09963106c270845d076639a423f4caf8c0e1932656ce6f0c9932ae3de8f631d4532a620b8eb6808705cc0218170994f08c4883466d85ce19b450b4ca581c20522651c0e1031e05224f1c043011d245600583bc802f174400b4523840a148c17147d18bde3bea28fc38f0a3d17162e288d68dff0c640b845238fa2148a314c069053e41b222ac19b0dd1104e16382091b7a08c4382815505c10ed62cf853486570abc67842e588de089e21f838f08a908962f68eac8433168437f41e985423dfa0cec31706b1064631489148163031c19540398156086a00bc5a11019004600b8539043200e40088cae807300e466b4017807232fc0f48017196e00e465f819d195614fc0088225195d004600b8cb70322330401c8cbf01623c746538011052a32a415f80bb19720ce4652840f079210ac1b38cbd076a0604271871b0d6e06da10cc039197e07a60698f28802f00e465f81911982005c794419d807232fc1488dc7044d064679c80398432330401c8cb7033a360a01cc039195e07a46658ca31e3a329c6528f09001f103c0be83c708c206440078ee4843300e41724191878e278a01cc0b10322330401c8cb083233c746538011002e32a465b8cad197100e60588239196a332c651812919760644230845f196e00e465e419199760f2c78e8ca709ca104c6528ccb194605f45eb826b007232dc6568361043232e421181909953109414a8f3693c705f423082189147103c1e18dfc90770dbc6c147a183023e8a3a4c4230f411c7620d883a8d7702b41dc469b88260a3434040178852004414a8f37002e3bf2172c5b7195d09fe14a85b28433206c1d94039875e) (ReplayFast.packedGroup 6 0x12c41668da1025a129c5ef843d05122ff217acbd309620bd44cf853d1f3e1ddc23485c48eef03dc54442f597a62dec578831d0eee28545fe82f5087e2f7a17ac50104620bd23bbc65509a238dc77c85d1112914f65bd87930f623e0457882cd1b4204b460c843d17fa14043bb41cd8a420734793908289eb16943d141cd812607341a0c1d30f550736290853d01261bec172865509a214842ba84b10f7e11a423784f503460d040e68ae48f7f420c29047a387a220ca2bec4af1f3d0b96290857d0a420b9466487930e6a1e8c5e28bf119822f7a3d1ccc91e4e40ba172c52119920b9404984af19922f143c987351f3e11a41138bde85cb15d42fd87930e6a2b841728ae48a4304d45e644a98b4237520ecc4b10c0613448298855066233a488484a9100a0762082c10511690ba610284ff058a422c8134299849a0a6c14c864a83db0c6404582f302ea0f44869415989763bc2049c09319920ba42f886530c0607b40ac8bc9167e2f3453d82eb070e2f1c4868bcb088a12f42b08e69132238dc503902d17a105660f682e9012633240ac85210f462f8c53f84cf14151e8e30183871b9a11a43df88bb05d61e8a45dc44105d624342b086031b9a11a41c38653062e12e40e3882b058e22ec48c89990f621ecc3308f3f0e722f7425e8dfc93332f5c5f78601098524665048289142522ee4ef902d15dd20ae52782cd10551efe2208bd917d612f473488d7044a0c9c4cc80ef025a068c3df482b939a19842a547a38c060e1c486856108821e8c48c89668f470b3432987a3128e19844ce4521968e27b45308b4b05d624342b0902c82b307b417486530be2024c18a85a11c6e39bc29081591056194c2f88e370b420c547378cc9088224644ac89930f26259c55c8501133905663018be311762a0c4a8899917d60b1c097815905ee0bac77a49198f4639a457484bd15c914862f886531c6e25dc5308d1b058a2b220f6c1ed083b2f3466b8a7a83db0ba4049841d0a4215e42f8865319922f8c0f68e3716ea283c575831d1e2d14862bc8b46883b0ba40498cc90df6107450d891913e6299c10485209233188c3738af31232273250dcb75141e2a0c5c282c70b4a244418d8f56883b17c43298e37083a20ae53f8cbd13291e8e09787b11cd23e043d1441d8be2194c71b81ed07d23324452812f08821e643d88e690cd63cfc7c084bb0d8e3e1482985a5063616ec51d82f904fa299c415841d06e922962f88e37113b335c4ac41ed96ea25445418999025e07b45754437886e3892403c31d20cd1e8e50d8c8a8df72d1c66b8a6085eb0b3417a86f31eca1dda330c50102023f0c77685a50cc10ba617485e9979a15f65e9853d8af629ea174c53d05d22f8a29ec86d1992024c29e81350bd22ff47dd8f0f07020e14544857d08a63c322bec4410afa235a328c5a1011609da2f4ccc9026a170c817846f14f9170e3cc876d0b86227468e45c38bd2114c817413590da2fdc09a86108a7b332429e8b4685d32fa42ba8047808e0ba46b2457d951208247138939142914f65a68cad205d10de679877087270b1c53c4385859a2bc2125c5a5106507ce1e98d7c826b3b9c5fb409381262f0c5df85791f76081453c40939992092c0498bc903e62f9c2bc8f0e8127092c0498cc9070a04d41e987b110663cfc2d283931f09106621a8bca870b092c0498bd121361104150cfcd08d233642b08f11040a152a125c093049633245e68bf517c60f4c22087b121c63bcc3b9812f09761f7c4cc82a117e5092e5a58b47167e2d0c09ac579071e0f4c09a8fc11af9024e0498bc5176e2efc2ba8ab10bf22ee2049ccc904962f2459f88a717a222945e68bd307a6024c5e7860707090e4e25d8ed1178d0e161e987b10a7a3e644198f3f1f020e141c98235046616942d484370832438c24985cd0976194417b4419826204cc7b3409381261f7a125ccc908321bec692838f04962fa429e8be68497332420c86fb1a4a1ec43cc87930ee61db43d185c30afa0f4c2da824a8b870e3c403851f17fa170c70a4d2597ea2f8c22090e31de604bc25d899905430a8441bc43517d50a8645d86070caa410462a8dbf054220da37dcb4b168e2d0c5a684410aea32b40f8441999f63ef420c838f1ef62fe429e8bfa88332f8c5fa8bf717e611041e985a71a4a140c78e841908d23eb425d812f17d61bec4cc4fbd96962d1c5a18b4907a60e3c2d38d7c9f4b335c53c4ab19aca11bc5dc42d586262ac416a4621890e18827d1c3131185049e5e9812717ed32161898c849f3f13443104e279c4e2f4a7cec32d1f37387c52e4a53a1ca176c2578a52995b2d042378b3e912b04ec656444b912a2474120844a8d3f0c0c0a540d581aa3e7a0dcc5030d3d06ce21f8d9c813306e404c81b2918f169c4634f95881e0eca2fbc56b0bee3e527cbc5a70a953e562d38e069f2711cc3bd4f898632022c2d082789eff0c642cf86c89e43195479045198a323f327bdc5eb203533b62f2830519d933c6187832d21fe33c27b2c60117bd3d8e4ec89d49eaf2fd47e18a0e821b0a640864ef586362752298ca191dea16ea0f0c50f03c214c26bec8071afa092a762cd4f097218d42044e879d0e3b127a9c37b1eea12d47f5457d8afa415c6394f5180ca3f1a7a1c4af089d3ce64368c9a9e5f348c0ab8e0a84373cbc00d821a99e7))))) (q (q (q (ReplayFast.packedGroup 6 0xe347c38ff491df1afc11648d78966101a45dc13f005522d61f583f11a6118466fa857f1c4217e45808cc308f61842455c5f30b3e0c6472548a5853e192a44ecfe904f122562e48458911b17cc2cf8e4a83db33446a180ef03d9215618e8f90906f3fa411c82789067081483a482b855227e206acf8901aa0d023dbc21714e519a649c88b70431050e10282011395007e00f8142889717bc33440af865a02ba194c329089507c625c81f0804300843db451f818e147a413c5c312051a7e0cc869e900f12cc64245c38a1a170a17fc05d19bd043617f810c8cdb17fc336461d8cb23b3205ac0b50c391bb62c186ec8f7f0a8c65b47b7803632ca062c0c51e6502c60c080b08f4717bc845451f881e309a0dcc5fd037111e628f847920d11dee74c85b71d851dde32b8763865a07ea37dc1cf096e13e40708cee83db0e040f646d58cba3e82330c657065a32ba121c24308f211cc5804331858a0cc20a1c311004e00648889103047e050c05d4651859a407a320d071208d146628c8270866303dc7c14275819a09d216bc30f0cba181c19688ef06624394325819b05ad04862f9859d1cdd046e08d812106ad17a605a90e88bab0c6420345c5911a345c32445c3873a35c22d8c7c103aa0c541ac457d8a1622ac1b7855c8a7b12dc32e8f2c88df189c23745218b3e203228fc9b113551466835827489cf03dc6ce44cf879a3f32253c019010a3ada237c63309f5119e2158c2488b716c42d780ba85c310fc07b82e108ad107625a84fa88330c640b9c08b097205ca0cec65d039e06720f6c4b903d9104e3db8dda84c311cc130415b82b612520fdcd470c95072e30381fb0bc906f60e581bd1e061ed40a08de8872713fc36a40af815e27620dfc4d5037d0e3e83a883f03ea03bc1c2c8cd20f63e221a0c3190ca10a267f08270826b0b64005409381260a241968f9b026a17a216bc28502920b5c873433189a2294a113c4b7044d0b967a5902485431dfc3ba4289883a332415082e516e60a2415082e516ea04d432985f101262a1c5b5838f1f6a299a172c2a116ea04d4533848719b22b442b088c516f10a8615082e519920cc444e8341069706ac53a434199ae2a02198c2a105ca0d2a17bc1ab11c10b9609a8cc90e8e1e2c2438cd90ac23d3418d89110b4a2e32150c1350be2024c32982e5150e0a846648fa50af210d41a042a18be2024c3298a8705410b9674a8134859f1e4c79a9075107e07d40778f89119a0a8c2334261897a1dea0eccbc5086a2fc209accc9026a07641308cd7151109862fc846f20c209846b242278caa0b3a0f8c8fd010d07665ef85750b8629f20e6c0f715e9024e20e8093039a07c411381d905ee12c425486fb0ca63324198890d0ac20e1417287930f62188c79a87351f021b6c1c9841913262f742098a7c883310fc702882b01ee40b44ce4393928e27347fb8a0885cb12c425482e4870b073404981f1044e076417b834b99922fac3c987351d910cc60e682eb044d0bde0e6809303e2089c18b86030ca61bec66487470f621e2c7c082eb121a15841a589d506360cc419781c706ba0a8c2dd85a51f0a135c34a812d1476322c52742e5941a2fbc11886230db6080432041d9904e0762144c7b30e72260c53380f71c0a2dba113c2890df6332411389830c461b9c1d58a66844f0bdc11386fb039a33241c982e507090e4e0f886fb039a332411382f70c461b9c14483930832264c1d58a7c8833332432987b30e72381420c80f7114910664ac8807149d0e4e54083ab132d0bde1138beb05121bec541895115ea2f62144c1cd0ca607c411386fb19920a2417b85f11c6e27cc2678a6685ef332437d82f7070b3d3418e8ae485ef089c0e68cc90df607c432985f11c6e0a24172c2e5097615e43a3875d0f163d3418d89110b4a2e142dd8a0d067611ac27342e5a0a60c6c7a642898ca617c471b8b7517d6283c15686230f661b6c39c8bd90ca617c471b8a0f08d623cc7028d8b070203bc0d18ec517ea01ac118825e844f073404981f10962121c7cf41f1883a0b9411381cd0512180c37d8cc91b9a0bac234890d0ac207c45dc839315c210fc3008eed0a022f0a0f8c2f7087e07c421a8bee854320dc5df4289844e3a940e6422781260a242688385039a0b94049828909a23324113846919b215847d287930ec60e3c28f8f0f0b920a82113c7930e6a3e9411382f7886a2f5a144c1cd01260a2417b838588322eda17bc2e51992024c0e682890e8e1c04829831b05ee11a466c8561068210d4272833f16d50d066c28f0f17dd0bde04981cd05120bdc5b5843516e50bde04986fb039a0b94664828906822ee43d88f810f261cd4829831b071e3f3422d843d0b9a0bdc09684a709660dd421a8151132d0d063c98735044e3e9217ad10907c50b960e68093177e20dc144c4870af9073637d80931992148417284b1039a2f4c144865705ea12ec2688bf11e4e2f7c193843f0346235c5fe8341142a08c450f85b5070a19821a0c0ef09ea233471842f586822bc4166865717a612c417a84f5142a3c9c5ef843f0c0214643308bfc89eb168478d42f5896217542e884a5207e13d45fe428997a62dec17a8bf10e8e1e4c311875d0e6a1b6c14484bb1e4e2f7c193895f1c0a23cc0d1899f01de0e0476288cd00d62ff450a82310b810a2657887b11f02) (q (ReplayFast.packedGroup 6 0x53c49b82fd0bba193425d82c50bde280431187b11e1a3bc41b586e71e7e0b7424881dd006a0e422cdc31b0f3a2d9c54e85e30b35271e16a8bb310e30abc3e8479d9492271c18c82d517662cc456285ef0f3a18cc05981f510e11e7616a8bb3158a29244e38b31063a0c642f787b106ea188c7c081a30f39271e4e38c19158929265248d7115891e76373857a85ab2b1416a844b938e2cc41628bd885ab071c3ce82d50566112c6e48b6685ab0b5461e844b16ce1e7432b81fb0ba21e6c4328c6318ae11141f9874f17f71cd45fd42d5987a112c5b3879d07a20b5463a8c6307a6086460e4c3d88960cb45b3444b958a112c4e38c1996620b345ec444b8f3a112c2cf83150be6392c63686d7086a3072225cc7118ea30f45628c191696140422587672055306621f8c5697bf17bc56248958e7222525eed0c903fe1b8c3678c188f3b292456285ef0f3a2cc25edc5ef0f252f6668d8c3c8e4b1c943794bd5a1aa021c6384995979229fc07b899496df35bc4ba4b419eee3ae403d8d2295cb163c79c4a9b89422f5253ecdb30c2e36c245bc5eb116d28266428ac08c7f111431f492782a6348a3f3ccb713b519b6342866c8f3f1e7c67f8a468f3f081476346a38d46211a36bc3170be6195c54d40718cb201c2336c59d1116347c493461ba07a3e3a2fbc6050c3515ae28585830c0a15747ae80b9053e0ee48144497842e09d686482a70fcd07be53e8ae503de366450441ef8dae2f6c0f78bdf0ad617ea0f7c6d717b62f74281879f03de0c6c5a085a70ade19b20f7cd8516de35145ec85f720a6180c32b8315080e167c2f98359032613ac72f88d70952125c0f782748f3f36145b7832d1b3228242fb8ccb0f3e0bac5ef479f97ba1b5c3cf8bda8bef2f746c28b6f0cae1b5c5ed82a3056607ec2fb860317bd366636b8bdb1b1715bc15482170fce432212dc2a704b536262b78cc89b0b2f7436b8bdb0b4e17bc2b784749a8b145c04946d78dae2f6466b8a7c925b17bc3a347898552096a36bc6d714122b9440c8a7c8daf1e242c186d68f13167c572850b0f12356c297892d03ea29f459f8bdf0c0a3f742be4b3f8afe35123c4c09308061b5e3088bde84b707fc12d86d70f1127fe15782a913fd29c6106820b005511e623c8b3e8287050c53881ff13fd35fe2c18d5a849300541244d7d98c6085c58f4d7b887e11b47474d7183fe02ca1ffcf0b1eb60ffa692c65d1a49322e6458594826b04d41dc4d258be634926b7c0f71615339e2f78ce69acb28646dc883e9a8f15447bc430186023a3256dc6910e2a118c20d8ed91a41079e56d81e68327064c0ca905290570abc4154d4381723f3a69dc21712a534c614b829104dd0e9e00c83a687c321841f04d258b3a3b7a68cc2931221345e14e85df122134463dd8f790c9133e6729841b1cb11fb62f787ec8c37160c30d484194360f0c49d473f90821cfc4884cf3943633841e2893a8a33167c287820b0a6909d613a851899bf3fa420044a9896212a2252c5f1094918fe25e863e894b194c71b43798f760b041de837909492fee5fd8c57187a294460e4cdb8a0636ea664cfe71801330e2f685ef14f52a6e25c8ff8916f17b42f78a9a880b22dc2024cc19676096c5da4cbd8546366265bca2d01ee255a659c20512051db62f5838d0ed932be0978ab2995b04bc51d4c8b87a23faa642c5631589173e23685ce8edf10fc236876e8b9f10fc2fe85ce989317ac6f74c27875a3902204cfe90811309608f81251199119e82c8f48885f35ec6b743498cae0c5c1968349085e4394233864a981b109c214864e933330344cc8d88981b060c0c38daa9023135c2d788108af73e3c6068a3a8aeb15d42bd47598caa1d620dec42b03792fce2f58c488b63029c2d844a78632129a174c5ef05d1046e18b839f023613e22bdc57b17e53066154826297ef0b644304bf5862e230a46bc31911ad1fee32a87fa80f7030c03d4915887e112a072c9151eb614d2024c0e50091200e2c68d5a8c1703dc4018f1f0c152fce8828d1c97d703dc8398a8a97c7074c1ac4bd78866443c5404bcd89aa02ea5e5c63704f12efe6018075145913260c584c88947128c10c41eb95b607aa5dcc12309f52e361f883eb19f120c622a883093530abc4d44b25983631841e98c728c1f169c59241ef83de0a62197c657065e183a3e6c2cd0f992dce1e982a093530aa450149a78af22d923efcb73134e11144d442a18fbe0a8450c479f9a221e7c50c4b75a08a30ea5b9c441087e26ba5a5cb4b162a17f45984b4b8bfe180462b4b4798d627140d58bb0967f270c4d6846b13692bae16687c49563169c6dd4a8d985230c45468c3895073cfc7684a75a1461162539cd3b0f250e2e00d808c824f0e2c0934a5398a630ec7028c6a943f0f4c2df4a1b99b6346400848a5843a21044524a0f863a27c210aceeb042a192a503c1930c99272e0a581990336193209dc4d9027526c63ad87b090e31d1c31187010df2369a3f1c46d135918ae31583be8edb1e644388fcd0eda1f8a226c01d005201a422683e487170e2c61d8389071a306a1c5c38b071a300a0eccecb03b126660c58dea8aaf155c7af8d7e874f009c1d349979d560fc469149939cd60f0c73345558aaa002a4acc7bb1ef23e124a8c5830fad08de2f58236928f3acc72e853f1d81246608c90109207) (ReplayFast.packedGroup 6 0x393a000c07d01a237ec0da839d017a034c06580411c8e340402d80011cae13147298053081e001403d811f1ac205b401780c100ee19c40a6867d1c9e0a0c3238e5c80f703446fd8041019634040008e57000a034c03e839d017a02a4055807b01d23c646cb8dd1097e0e4203dce471bf6393c1a98fd2800b053c0a981571ba23cac6b04001819634040698e4700fa03446fd81b5073a02f405484e5014e053c0a980a51ba239540608147081a01ec17783050002001406d8e42814f032c680807d01a237ec0da87bd0d721cbc07080a706de0dc47298e5507da147a070c0d11bf601f40da87bd0d6619cc27280cb1a02034c72380bd047a01e407083ed06e239520dac17f02fa393c0748d96814f032c680807d0bba178c0538c95006200bc70b8d6101c624ca052c1570149038603e80ab014e093c12b82531c2e390c0f2804d21f20912060c07d0bc217742f180ab192a093c1298ced1c8502960708d6080fb01f472980d31c8e16dc2dc8e5d1a8e396a03ec0cb1a02016c0688dfb01a6391c0528e5700fa02f40608e5103c60fa41f68e5506e2154c54d848b1ba2054c0bd81b5162604dc6b080dd04f906d6207805309ca3dac34e86830d620a940da41e3881e03446fd80cb1a02029472b807d073a147c39587290e321c843398d151ac2078c00383b308c209f60888d9683c7032c68080d11bf634546b080bd015201e40f1814f02a6122c062cca51ba103060688dfb019634041f8851f0e561c643888b5315f6365c0888d60814b01f40608e53019634040528e5101a6391c2518053081e0fc41c780d11bf6034c723805b018a19c419240a581a6391c0608e530b6e39742dc80a51cb5078e05e80a91a2a01e449a8412829b0c6c19d80c506a6224a060c59b00fa3254056814d0aaa1eea03ec0c100f905362dc8e5a81833964271846680fb396421b8e5301963404233805b00a610441ce80bd015a01f4058872708760fa41f683f10896395203ec3c908220e740698e47050209f47278e43089a1cac39487190e4219cc03e8e5506ce0fb458e8ca907b2118c6e8848b1b2e0c0c0a6407d817a02ac2a780c11c2e078c69e829b049e0c0c246807c8a9f0fa41f8854e889b0e7405e80ad192a10ec2dc83e907da396c2268e548a9f39441b8884a894716dc72e444d908a212c6e1854f0899112e8708e50886f396421b844b1caa128c2cd448d82a63742225c41108961ca43908673091a166e0698e46891b0a0413e8e4f1c86032c680848d0d763942246cd8711aa122c246814f0d3e3742225c39d017a10ec1f683eb1a0239440678e470506112a21bc4370a33032c68044a38b6e16e472e8f6d1cb510de21b846781a237ea225c5b91cba20ec72d443780b63964208839d015610dc058800101a6391c7858e5500f6093c12b82531c2e34f47214437873a02f4393843b07da3c2c72a439d815a0e7472b83cb078e39448018e52882735840708e54873b02b41ce84371cb60f342094437873a351c1e4c3c91cb9104e8018e508763055c1d889d68793034c2db8e46873b02f472980d301960344029840f07860f247238d011bf6394472d805b072219cc0528e5d05063edc0be83de814b034c7238053081e03446fd80cb1a02016c1c88671018a393c052839c87bf045c6cb40a581a237ec0c080a4874b02b41f483ed21c239521c8c041064a0fa41f68d331ca90c9668a811f1ac1029602080cb1a02016c0688dfb01a6391c2078053014a39541b8811f022e35846cb80d7064a19d43388f71018a34841c8439d8c8e3962192c325145614b470b40a5881e014c0658d0107da016c0688dfb01a6391c05e80a51c2e00c406082570ce219dc3cb80c50d6e393c3238e5909c606de15281b6814b14b405240e1829e054c6e880e11a7d0e4672c838f8c8e393a192c3a5198e0fa468a8d6083c307847ee42fb8bd61ec2179c6530c063e14352864a85ab17c43298a86851f0aa41008412841b0aa41008579086d05d60ba822f209905ce7c786dd1f020b1c18c83411f1208bc15182fb117a04b40d181728417185c74d41dd9b5214620e5c6050c3106ee2368908827f12d464540ff8b4e0daa06ace9f0f6a3c8a032c503156100ae2f98e3701aa233418c817301c200ac1a0820d041619a2015c0ff01aa233418c817301c2019404585f3005629c41ce83df05e62184182903b1d1900ae06a88cd063205cc070806503ba3e2409f868511160ed41ce802b048206ea09fcf89051e0c6406a817301fe17cc0a084a31ed103fe06a88cd063205cc07080650be6176c2ee85d9145204fc413861301fd06ee7d48f48827f0354466831902e603840328a710b86184c2ec8a290bba176c2f980ff8396163206ac1dd011612e418c859f03761a1449c88810c760e7407f817501aa082c538813d027e0b5482780b91f4e1f6a07fc59f12720e7425c863b01fe0c921b5c611176a2ccc18e8b68864b077453880d485ab119c1ef88ba83bb12e42f984f4806b00d42258ac4806b00d45ef8bfb0f2500d63ce8b67006a00545ef82d517662b143a386230e021b9c1c78b30806b2b144e3859b18c60c6c62b84450caa17bc25b879d16ce0c4c5988b4b006a0c2409681dd0f3a2d9c63a8bd521c630720eec5d518ea367c6384035938e0b545d98b31064a0c6c5a5859b18c6315c22286550f3a))) (q (q (ReplayFast.packedGroup 6 0x8ec28e857f187502760008f72812f012c0668d01014a0fdc72880011ac200246e880d907d200ec046814f012e37ec72b8ea3006e0f2c229868f0e260e5c1b286870d3a12ec1e88c931de20272052c0a5003a3aea052cc1f1ca2108c0258d610012374406c80cd1a02395c000808f029e3a8c343869d012e37ec1f2848b013b04dc0c181131b2d025e0258d611cae00246e880d902f632aa006c0d902a2342c7d5400980123964006814f01f9003672b80cd1a02002472c842309422224728804b1ac200346cb80d71d461a1c38a8b531b26394a006c0091cb2039c7894009819a340472b83d10096358426f8097019205846fd8181013a031c0d886b50d623dc438f8ba71b2e065c0048e5107ee026c1f18421014a0372004c0c709be06040d886b50e3e1a2c358806907a2012c6b0800107963a8c004800d01ba03ac05840c9812e0334680803b1cae137c25d804b1ac20dec1fb83f91ca2114c4d58c77130e0abc77e8e46812f03346808e5709be10440258d61029e0dec1f483f71ca200dc22983cb012e10ec39587110e3e0e6c2ba8484812f395c0668d01029e0f441bd83f71ca20f2c0258d61006e0fa47ba84df082204b404b8095018e03246fd8e47022609947be8d971c86385c22f81db09921e1c0ad409d89c2012c6b0835f06e20ddc7288e5308a60f1422e809c819b012c6b080cd01be37ea066c0e9021239442108e570096358400983f102aa37440898d97019a364c72c40cd8186104422f80cc820f2e9c78a889081d3394c72b804b1ac2004c0a781551ba2044c6cb81070e92396426f80e8820f012c6b084dd01d2396407ec4a11d06009c35e40e9881e062c06240e18096358406fc157002503763ab87150822137c72a8421084a394c72e845d0b6a0edc2a18f95090616b430684c706d21e9479e409b878e01f67858e52802704240258d61005e324c72888d50cea19c43458f710e16004c1e183cb079a394c72b8e5b00fa351c78580fd01f6397472a84511946164409281171bf6365c083867f13ad004e72888d50ce21c2c33a868b07e2012c6b0802f00d6036c72b801308a201f407d80dd1ca6018c78581ef1caa10040928d87177a263c25e816d0136396206ec8d50cea1c4438c867107e2016c0298361157a228c1cc865f0bfa07f42b182c9189101f60258d6101ae0f7a009c8d50cea1a2c061802f00fa004c07e40db91aa19d434580c308a63a8c009807c819b016c0258d610002035c0c58e8b116209ec3498f510ce634546fd40c581ae1332060c0d71a4101ee22e846307be395a031c06306de3d6c62a83b880c701ec03181791ca213740258d611e1639541f581251bf634246808f53014f12dc3ac406380f6049403d8dfb1e160f7c7288e5507d6103403080c709ba012c6b08001009e05f46848d0100c63d4c0a78cbf1ffe1acc13d87210176328c21485ab1cb901ee0258d611ca2000472b807b1b2e035c0538dfb04d605f4655815702a234046e8819b08860532053c1c900f6365c7288e570796012c6b084531e162f1c72a845f07d639645db84eb018901ee089807b096e053203dc26b1bf6394472b83cb009635842298991033e012c6b0800102ae05446808dd10076023c2218b090189012e03d804b1ca6036c08f811904d6109c6d1407b814e01ea025c0a7019a340402580df1b2d012e08f8e57009639441e280c0819b047c72b804b1ca20f1405380db09ba103c07080c308761cac088871916a6365a025c11f1cae029c06d8001019a0ff425a84af1a02012c729810b01d239541fa88851cb209ac67c8e5d018611740af810f1ba226646cb871d01ba16b43d0410b8096394c08f83c71cad03a60538001019a0ff468080db095e047c72b84dd082a0d9c0888d97023211846fd83b302fa02fc0a3871b1036054c34b86b71ba2042c6678ca50646066472740cd8096394c08f8e57078e103c06d84dd022204646cb86d51bf61184007817d018e09ec07186b1199e0a94074404b823e395c1b781111b2e033402581ee814f029c680816701b612dc08f814d8caa13ea0a3c17d197e118407186b0814f029c72881098002077a053c109017e029a084c27d01b600cc0a784dd07e201e433b86b7197e07246fd41038d6206da06fc0df1ded03ae13d80ba81d336d472340e38e2a1a441d980130211026e21384550336026c72a40e180020fa41f889e31a01036e08f8e570f5e3c9a066c45f075e3962025c001079639440258056818b10047f58f74818311840f740a7823237ea03ec3f10cf5000628c80011cb203446fd818109c610441ce80bd018210ec39686b70362029c6b080d11bf601f4054814f02a60312060c3f1074a3942053c0011cb203446fd84e308220e7405e802f02ae036c72883a5072a01e203ec48b0182029c6e8807d1a02054c233407d80fa122c0538dd10182053c0668dfb02a235840718ef6814f166c03e80c1029e3c6472780011cb2063405e80d11bf6138c0538f3a8183030423340058dfa001206dc3f1072a2352060c0011cb2060427180bd0362029e0008e590302138c20886b10eae132a052c0531ca5001635c81b0800300140688dfb00fa032c680800102a6055c6e88d6101d601ee01e8102800b053c000c0011ca201f40688dfb036a02f406980cb1c8e340446a86770d6e16dc72e86471fb2) (ReplayFast.packedGroup 6 0x58455a854b0372202c04441b98a961d9c3ad81b9154505860b08bd7151d058629c81d500560c4453786111576180c3298161016a07ec044831b08c901ce0398a6e83c30ae474d41d583c22aec0f68a6f046618140ea856105a107560f289d305520752119cab70ade07942a589d314b207f650c876b0f1a30020f6c1e513a6152c0f68ab70a0615bc463878d0ed6285c52c41ed83c6152c4e981e50a2a2ad40f08abb0b060ce415c82a9193233220f2c54b03c22aec4e985a50b4e2adc30386530806192c55a831b041a15e4072849d065a1dc41958a6e83c315fc0f0416187d205840f1c581150105863298a59151e078c2fb8161156d078e2ce865303c6079440880b083cb078c2e186530c06296455b8d17042e2a8c2e28e6d075a2a020f1ca590962160c30b8a81156e345c10b8aa306f20eb473590230111078668e85f91545076e50c8ab683ab16ec3c5909f0111072e28584030b06167c0f0857d0a5d070e54a808880e709cc072406f87a604bc4f489291f1e05fc37186dd0dca1df479f8f810d5a3b742498d4b02ba17242238449046608d4039806f0b2a107c7b341b78bde0b3a0dac5f3120906c614282ca833f167c13b417b9aee3e2a0bcc2a902cf07fc6bb90d881cb03940b38b6308fa2b0c531416782f2059c1578b5f02f603945318acb0a4a41d20bdc5811689039653180e502f607fc4f7802b033d059e0b38b38833f067c5a240e594c602245a280e508da2d5a072c08912f603dc0fa81b503ea25ec0d88b6302f6022407b81b7038630ac0e5861716be05ec5a28b57075a03946c041cb96be2d145ab83ad02ce35cc6a383bf1a8610ba0e1c17b0b3e07fc4f741b783ea25ec0d88b6302f606dc2858583127e14cc2ce8e44836f02244bd80f716be2d846b28aca836b02240bd8b45036a0e041c48d4d169d06d604485a31f0506c6044847d0afe182c531419f88662d3a0bdcb5d02f615d45b1417b82f62d720c3c205054e1da4477418399ba20ca0bdc17916be298c2d188d282f3059c59c8a63168a0abc2c085ef19ae2d7420185a50f1d05d636f883282cf2d5c5a282eb0112298c0b3865b0bee1f5c5ae85611965059e56582eb16be058610b8d170001057e4f58a0f140505360a687aa82b72f0c59e8a050f1229e20a9c43f145905362688655095e0494278414790ba2c9a09bc657119504662c181ca821f188c3848343034626fa085c4b511f904265df8075184503f65fe83ad18b103ee23183b081d70b142e740e99bda249c70540e196de297a06fc50d0a69037667083cb143503664b189c9138a23144ba40cd83aa070c1978c55017503262f98520818f085c00040b18a1614bc80186ec814b03dc4de404b9faa012a04ec44103d9026e25c8319011605d41a040978c4a2822046cc2b0b06170c2b5404d8b3e33d461586ed009a3f22044cb05012e30cc0448a270b3e023461b8a990bde1d1c3c987751e6a286483a8c3503ea30aa04bccd71531023e1758000811b30e46fa8b0481132c1440c8a9880fb169c157853080f701ec2ba89ff00fa0ae4176858f1d2501f62bf807b857226a4108879f05da38a2034cbaf18de29145b1825b1575018e30889a88097195c15d89d9069d00ee110860710d100de32b8e1c803f0b1c412400980022eec4a340018212012c6b08e51000239541f580091cae114c1e58cdf176d0026004803a80270c0c43a400981c23fa468040018002340403180e11bf5000603e80631bf6023c1f4804b1ac2004c7288c930012374402e80d902f6054400f803700f60224034800104f602ec0d08e4f050e0a0472382650716091a01bc04b1ac2018c6fd80091ba205440bd80d900ba01ec044808f07f20fa40098e5100d20004649893902e20c4c00f827b01760684727828d050e3bac72e401f8786103c1b08053018e00dc33e86811ece1a1c387871901f60e6445181fd14e5002603d808f07f60fe40048c95003e058c31c84ed08a9007e044800100d201ec0cd80bb09423a0c6628019011a0ccc00f407b811e004c72883c3081e018c6fd80c707d23964271843b0e561c6403d4089811e004c72883c3081e018c6fd80c707d2012c6b0842307ba3964044818109c606c421d814f02a21c9c6e88adb206a365a047c0631bf6031c04b8423011d025e04b80630012012c1bd8091013613a437f84a11d4d026e048837b012e018c02584550dfe12cc1f2409780c637ec063808f9cb2060427180890362053c1bd408980fa004c72886b50e32396403dc07b1579018e0928008802700240258d611ada34040098157007704946fd4009819a340401d80091ab23942004c063029e00246e880891cb2061c0258d6101b2395c75186870d222e9c6cb8cab012d018e04d80cd1a0200ec0448e590012374472b804b1ac2000404783f71ca20f2c26f8453013a11fc242845f0c12018c6cb8479022605446fd409d8096358406c87450e861a243488ea3174e054404e409b8112396472b8e5308ba026c0f74089814a033468083f71ca20fa472b804b1ac202247298afb0e1e1c4438a872b16a6147c04ecd97012f044c6fd4089814a033468080970112022c0258d611cae0fdc728845307960fec0048dd106ee02744c8804b1ac205446fd819501623bf46c184a31c8d02c60258d6102a237ec70b8e571ca2114c0008e5b0a6e)) (q (ReplayFast.packedGroup 6 0x377c19d85411b76227a0d0c6a105b21af20b2c05d00be04e400980ed02c62b1c3238de503424424301805909b612cc0b2837f010202ec14985b71bb105961be85f10bca017c02e8de505b232d46e7855f05fa0b042a28dde82c7194c3018214827303b422a90530e6e066419b40ed8026194c301805d00c2017c07682151bc103b600980ed0ca617c40b1816506f103b6329860300c2016c02f82151a1d004e030805b00be077411d801301da04e468782ff20a61cdc4608025049904e688480ed047607742f88139158e180c2529053046e0f8209cc0ed002608ec48d8f8481db004c11d81dd00ba016c02f80ed0336068417f8cd312362442076c23b0026077437486030be20bfc7a48e8d01da00942f284db00b6018402f8d0f017210ac2138513043a0bf2009c2d503ba016c030826700be343c12082ff002604e411d8e5e84cf08ec885421d89e60874681423b863217c4329836883bb0c642f8865306d208ec0ee805d00be09a413388831aea20f2133c05d00c2099c363426980ba017c43e8d751069099e3a985eb0f65077611d805d00c20774443890f108621ec37b87530d8e23b20eec23b072a022c0ee86530c060174030805f22160a646f0423b8ca60e5404585f100b20174030805f04d2442c6f08c8704ce0e5c11d82fd00ca236421a8920872f01642f883950ca609a402e806100be0e5c48785bf125509a603f8085063212cc5538fa3065209a426b830b066602ea1cbc5eb00ba018402f87b11f323cfc47886c712250e563298165063217c41bcc6d30c71069e1bc81a687170534885437986320de20d3c15d034e20a43fb83911069069e24381a706f106ee02d805f0b81069e32c805b00be0c4c1cb81bb10fa21dc43f846d072a181408c8619110e15841c681a68377289425d865900b6017c43d86f30dea1d0436787050716226444d8893112e06ec08c82fc8717016c02f838a872f017403088090ffa21ec37b87530d8e05344074395862621dc43f805d00b60bf431583ad1a5e058c6f943918bda0e3e02d805f1dc217021c5c87b0dea06f636785c082bb057475281bc86f31b4c36441bd837a1fcc47b885100ba016c42643778d8e1d2c4234349908e21420dec85102ba0174030814d122e06f4447887b0dee1d4c191c6c711ed06f6439815d096e0c5c32e805900b62f74369881f2026392c2eb834882bb0174030805b02ba06f4191891711ee1b1c3a787551e6a1cd4357885110e6211c3f990c9103e0ddc0778e05120d0dde0ae81bd0646071c4668371886a237a191c05900ba016c1758323107a23ec45688e7087e22e4441887b0de61bdc39a86ad212e2944423890f119e1b5c3f2432385d6196c02c83230eaa1be41b8887b11720dda1b8c3230e9e1d0439a8839105a20d422284bd212e06ec1b8884286ef0c8c3a787410e6a21f443f8877088212f484b81bb110e0dc62fb82fc8647017403086c71da6238a0dec15d124a242c47f844500b20174030849500e61d5437c887b14ba03920aec05d00b60ddc0ae8851037a223c43d86f70d5a0c8c3f9884711ed0c8e42881bd111e21ec37a877d064624bc69a893c86470c5c32b85f306d106f632b830f065a127c48383230fe605043cd891d02760c2c32587b5037a1ea2191c85100ba016c47b80f720b6211a0aec15d087220b20aec15d06e20de47ce832310f60b1c392432380ba016c43e80f7108e3d14191437980b62f743e5415d8da623ac23485f10cae2fd40ae87c309521f643ee87e10faa10fc747415d80ba016c1c5815d06f21aa21c5c0f70872229a1bcc7351e6a23ac234883f05be173422b885e8647180c1758cf110ee21f4191887e86ef017402d892500e60dc43f4808901ee211c47f88b30d521cd419143718be2195c18b83698da6230a1b3c4b109e90d9600a81cf139d051e0a3807286bf32bc5324353878e33821a7c9a9069e3bec424434f93521e6477d86cf1982280a1a3ce3f078638ea028c05119990d066b383cb1ac50cae87f8346864b35741e58d5e864711b47aa4307853a0a441aa43059d0a2772180ce230afe0c042fd8b00860311ec0f742d18caa13545038758859f1544165c3af1f090b2614a8d18851b0aa476d4287842e2be2142c3190c664272140c2c50f5a20fa13ec4ff106608142b487fe84ef169c28189b10a9101f62b7807c84e703dc10282e30a462254372404d809a30aa138c5ef0fa202cc31182a303ea1be4491827084b712dc2ea4253945e20fa123cfe91a9d09166e38d3084671974119423b8a1635fa11bc199060108d608e8918837b073c0de411b8cba046a119c0a90b6107b607b8441025e3ab442d892883cb121c1cf404d8b0615ac2e1804d1eb1078e5bd82ad1429070e189830682c3165c593408d8a063712039c54b02c2023403982eb121902360468a8f0112070c540877507121ccc7928aa2811b07540468ab5011201cc2548aab088217b452c8a810b02076c55b85030b4e17fc3e68f9d01c9076e32d81cb85d617da0e1c08d156a29642c181da811b2a8c0448a810aee1dba039c073156e0754303816103962ad40b0854b011a2a3c53782af0af240840e141b98e661d3404e408d83c6023455a854b011208dc540408d83aa16840398ab70c22023455d40738ade01ca0b0c611157501ce0b08a6f055e01cc52c41619502) (ReplayFast.packedGroup 6 0x320eacc6513922da42778c5883830a8c0fa891e81fb195c18a81530c0600ec30380350ade0d640e981c10ff230342c68e791cda169c07e41c3862a0acc5f185e88077054c32b86070ba2176c148803b0bbe0d6405c864f03a63c0a0dec6070c0600d42b785dd05da031c14e82970bbe3ca42c68ea901fe3b0202fc6030c0e017a0ddc9751b16255a0d3cb151b1628d20d0cb1f1b1628f20cfc5ef0f661d4c7d9812d061204164f88d8b159d02863018607006a20bc050897513020ba44e2858901d90286301882f09ba181c01a810516162d541748a8d18761d3c0768f3503ea0282082c19f01ee2d640828c46833f03dc57a8e05159e3fcc39d4169982e26946038c03039a2d420a9c6110ba2054c1b3814d02cb180c0ec41638c063c9a0a9c61102a5058621c809282a7181c30180350bea05842b7815d02a6297c0fe89da82a7140c2b785ef02c628d44f58217058a054c33c41638bde36220b0c0350b4e0576599854b1b16292a050d07501c20b8a004c0a10012053432b8607060e000430185d102ba18e42ce80010c2200d410b816082bb0534301860709620574308816182c210d457f415d8c06181c10b81398c2200d2050c0a10cae181c18383570c06161c67d811313c1028632b8357038e00240a686570c0e0c1c00083570c0602840b08b2d14be2c54102816481430534303857502722c445948a5b12e211cc2b8860b160d002632b835703a6195c303830700020d5415186030bea002425d864f0b4a02842bf8e068273319c10b8b20814300d46be8161097a0282004c6070c06195c183800102c605841ab81a3001217d409c815d042e297c4f581ff02cb297c5858165038e03820b2cacd05c5058e32b83570346181c18380090bea180c09c815d0002085c0b18a3304c22c0a0b1c65706ae068c3038307001217d4301813902ba15c4000821700e6279c0ff80730c0e17d404482430c1633544b7836501c905763018607006a058c0ae81d504c22aba0b1cb2304c22c6a0aec6070c0600d42fa815d0f9229020aec26108e60f5c51c4139860e04e40b18034827300040508217161e28cc58040a1818e2c52004c6570c0e05742ba80090272028462841398346181c2fa813902c7312c2bf83010ebd04e62cf86570c06181c09c400982ba068c30380091f262c5c0638c5a801305742ba81a30cae181c13080090142319a004c1a302ba098403986570c06181c2ec859f0b1a356c00481f5167e2c8a0aec6030c0e195c01a80a10b3e04e62c680098002181c2ec852f02ba303400486430271057678183bb02733afc29f8eae8143180c3038cfb0b0e028475f8c0d1e0503b630186070bb2200a050c6030c0e33ec2c38ebf0c860022036ce1f00d9027e54b809599ae30b2040c14d18d5018618a819e80bf362c01a405d8586070a02dc0ef013501662f686228027205c1f68c82800b1844002815d1052215c02c880100b62f72002c05900261fdc002805900260174409870d0d5a1c1c17b405d8026001402c814d01022022009c01300ba07d40ff88230402018412e884318560bf4150854a80bb025400282a700b6017c12c86d90d5a1c343688f3f00ba0184039814d107a1b1c41a40958bde0e3a002c059000a05743e187d307221f72040c05d00b6211c04086a910ce3cd4545408180ba018402d837680b3017403080810d521a9c79a8f3f012a016400287e5107a239c07b883f10cd020602c800500ba016c04087e5107a211c473408180ba018404080958d8e125422288e28103004c369805f0e9e3cd4040883510be17bc83a883303ea23b461588f100ca0bf2040cf3f0bda1ec202cc059002600140ae814d0f8e20a4039870d03561ab441a87070d56027a02cc15d00ba016c04a80a100b2225c42380f70515016604a80590da6004c32980a1010217c40ae805d00c21c340d586a90d5a3cd4383907515160d0c19f81f505460c6c829887d06221ee413c849b0932075c6e04059829a028404a805d00b603b437286ad00b103b60a68a8b011102860a6886b012a057442b885f0e1a03dc35487351c0a218a04ac005029a1fa4009865301021f3c2f886d30f7212c43ec84310fa9020600280810f8e17bc802887a8103020402e805b029a01cc04a808881030204009805d00be1c343538f8110f60be418d8835013f1c34357876520a612ec41c846b12bd0206002815d00ba016c04087d2812b1a8c43d4081905221ec37b86ad108e225a02cc8470111004e009815d114200143f980590f661ab4386814d124901662f788508027245c47b80050fe6017402d834900ba01843538f3f06450016002806100ba01643688f3f00260c8c48b4013829a004a02cc00500b2207c0ae81bb11410166009814d000a245c02c87510efa24f4002814f085a004c69a888d125d0166002805d00c20c8a009c00510e600144288005124a004c40f800500c2017c49e8f99125e00ac1b84013800a0574450805b00be43240de86e2800b05740d38013002a004c2f8814f012a028404f805900ba017c301865301da442409c808120a63e1410a8de31ffa2fdc0f48db707ce122c27180050995020609c80ed2212004c32986030be2017402f816302ca24446ee8bf70b4a017402f8c81158e01640d084d91cf63aec0b480811b6e02ec22d8629052a0bf41608dcf1bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a45c7810717222db456a80ed14d103a65b680e908662df2074c107172203a44fb8ad51b1629a2074c02b130e167407d8b950be2041c5c88b6d15aa194c30180e90112345c0a68e6f096a085c5c5831107fe2e2459a89cb075a04bc6e940fb8c1203ea083c0fb020e2e3c5c98a6916da15dc4628ad4820f2db407e81038872022207ec5830c0a187207dc611172903b627f85730bfe05d437587751e8e3c1c50b40e988722db2071cf0d0b9a367206dc7b7149901864b58989129a257403089b281af295410b8aa481ab2bb44cd8a85179e2fb480c8b7681a327d44fb89f914a227ca037c4b5019101262f98048800b001403740c5800a1a6a061c0050cc903060028fb6815b001433140a989a6035200dc221043e02ac00d8056813f17dc3138c2a812b06640cd905280e3180c0c984d504d6185c30e403b890e00ec0238ea500aa2ab45d182af0bde043c25a8433181500ee75286530c06121c30e811912b2345c05480ad00e200ec04a8047211228e45578561058a05e204acea500e200ec32984870232011c58d83ad01820782038c6030c3a15843298487023201c4023809f15b22c6c15783ad012a03062368b02813f011c24386530232345c04f8ba5042e0eb4735846d1715027e329825b090e046468b8047013e02de1d68217055e3922056cb97161a310c03e8c448153194c243811912b23a9415c8d4304b640540548c2115422c344d78abf151502a63298603060a121c20e8047015211b42198bfe8153180c03884871a2e011c04f83ad1cd6011c1d6821714ae2c0c4b680f7023a360204fc047155e2c6c4dc8c2f01372a2c07b9032812b082c74e406d842e000430b8e6c80c315cc24b40558a2e027c66b8055055e015402385770a9640847c6405580aa180c0238a6d08720e1c0394055808e15dc28b8095040a0e3429387710dce20cc56c8603008e10e41c38b16808f00f42bf804680a7026c3378384807b00f45f440518ade3002027c07d0a9500f601e8a7f01262b9c0278be50b06100c2d780b11032167c505404f80fa2f9a01ec60316e20e1c5b881ef17c2024c5e48a7f115e076c5f282eb11722d0c57a89951aa60a740638ae680770aa415789fa80670c4c364402d83563b5a007c2d30f7e095471440079fd2348c01680a9015a02f406980d11d26003c02a803b023e044402880051c1636b40be804f1d7a13946918033029e03a46528f0b09163ae420683ed000e1acc7db82a5199d001e390867307b2001c6d2403382fa08f401990031d5500ee0168055001e034470580d3017a3fa46918d7900c23cbc28286770d6e00ec6d6812b197e137448684888077348c6bc85050cee1adc08b8ebd09ca1ef40c08ebf098a3c2c75583cb1681003e758802d081e034470580d31d2602f47f4805500763af427283c7007a04446d68461001e05f40718102807b382c2728e931a4635e40308f2f0a0a19dc35b82af013100ee002802d00aa103c02980d11c16034c74980bd1fd2348c08b811f1b5a35e40be803d1d7e018401d8505067619c4754867d0c8e0a0c76040619d26348c028c24f04ae1e0c7dc8e34807b05f427180fa805b00147f48d2300ae3dcc0ef803d1c6a3aac6bc802d1d7e0144758841b00c219d435a806d1d7a045c0928dad1b1e382c79780d708c602fc5158505035e3a2c749824f067209ec15b406d86c2114c1e28107196236b40898e0a80a300b475f8057007a00640ef8fe900a201b47558d791d7a114c69180b7022636b45d386930e421a246868ded031e0524785848b1d720fbc1b1841707b102de6bc8ebd1a46382c0c084e1132e3422028c02d1d7e015c01e8d7903be3aac00e801b1fd2348c0928f2f07723c2c0288eb910f237b2036c057003a02dc1dc402d9fd2077c02b8019003a00f40168d791d56348c0a78f2f02aa049408981951bda3af46d681491d06122c75c83ef075e3ac41e284610e2d00b602b801d00da00b41dc8eb080db109c03640b780ae00f47f480b702da04940e48ebd0c3e3c9a05bc14f00ae077c00d8fe900a201b60168eb080c31c647b888911d7a045c0608dac805b00140ef8eab06c2014c02b803d1af23dcc71a802d1fd2348c1f888d5078619d406d87111d7a0e6408b8d9503f2035c3314051800a102c05c8eab1a46108421484271d723afc4cb836301862354338870b07b6164c12683031d5206340288297000100ee7f4811f1a463ddc3338d78801b152c1028c728013181c30180350ade085c18a803b02a600242ee88a91e02018432188f901fa0034652834d04ca258c7cb8e011a0e055c6b540618bba3c0411f88a91b1a0c54004803b02a6195c303864f0b6602dc2058c0d194a0184091835880c3180c303834d0b1a39dc6cd8dff1cda35a40c584e3018900360de83150076180c00481530c0e01b432b8035042e15bc12785dd0c9e070c07e834d056a07040308265001a22a447c8d8d06da20c43e080ed181a161c7308d9b1c3614ec73c8ee51a0a062410185ad1c5500360de83150cae181c3018035042e03f40a9800900760d342b782a30c9e12ec2fa8cc5001a1afc11540618cae193c25d82c50c0e180c01a85f50bb217747808cc511a600343ba8a1918e606d41da83fd00c1003610b82c50bde1b7c3a6877f20ea20fc10181d50a06169c88387951cc638046eb90a305e2) (ReplayFast.packedGroup 6 0x29ea04bc075012e024c31a86270c66101c56880eb903227ca04bc0930b3a025c07580fd95d210d457040eb809603ac15685ef0f3219ac78b831b1222169424085ba81d718d431386330126101c03a804b051a284c2ce8a050bde18243d98efb086a1d4c18d8a0d20a6053425d81ef1a7200f204bc8190c6618d402580930b3a189c2038a05142601f450880fd086a283203ac09700ea189c02580eb01262bbc5098d8b03962fe2075c54b00eb01d417786330096024c0da859d02b603ac5278bd7029a076c0238b73150903ae02580930f12277c07581db142103ae21a8b73141a053402340a18af2338a04bc59f012501d631a86330c4e012c04984070b3a025c7ce8ac914c227b459e897700ea2f7204bc6350c4e18cc2038097002a2b24530881913d9025e2ce804b0256180c313814d0fde07bc0ed80470ec61fec2228b3d169212ec78e405da21e01ca025c6111512024c05081d9012e267c455804b03c628540ff8097133e012c5bd85ef0c4602cc78b8ee30dce2d3418d822f00ba0b72050c097133e012c5bd85ef119202845a686230e121b6c049802b142a078c78b8faf0636068c07580ef03fe339a075c313097205dc0b8806b027a1704131822f03ea355c33640a1812e267c049802b0141033e1178064812f2f4c07b809680972a242f786230dce2bc4544804b133e2a2c5e9404b8126033c5a6804b002a00ac0ec40cf80962fc454480a1012600ac21a8bc4814335c450a404b97fa012c5a684b71512024c0da87891429012e19684b71192067404981b50012012c067811a812f2174578408d8bfe3e447a78f4680df040c57182eb011a076c037408d82c20222037cd170002085c0448439179d017e02f851701260e342a584390aee09cc4e0405f8112145c0b0401f862234a200bc6cd0921001e0948006801b085c4b040098012003402f8017096a181c308801f0c0633ec2c28093011a00d432a806f0f761e7c1088c27034d01be0e984f680bf184400f8093011a180c3038035014200240a6882f00de17d4093809700be159c5f982c505b6240c58a4097965a03ac629408d8c0618442a5801f1582181c01a8009029a2acc52f800d0ac6169c0828017051e276a006c611003e00240a68603105e181c01a865510b217d42e8808d14be2b04559854b14ee3e5c04b8b8513b6041425a85a10f720032082c5e703e62a4a046c611006a02840468a011659023630880350142023416287c4811b158c0a6861103a22c7c56f85a7170a04147bd82fb13d62bfc1c08773027d017e0a68611071a159c53a85650e621e8c0e8401f8012180c3038035003e017c046812114be276c00b807d14ed048600481210c0605344178607006a19540ae89eb04b60c445b7900d159d057628188590bea057a046c60303a2292c00b81bc80bf007c004860300de195402f81d10a96292c162825b1a36272202fc603001205344178607006a21642fa805f14be2acc5b98a9280bf140c0af814d163e041457f401f801205343018607006a216400f8a5f15663e5c2a5805f011a2a4a02fc503029a048403e8a770dae0c3c4b1835f0ca2299200fc009029a180c303803510b2017c0e88b1f0b4e041457f8121003e2b7c5c2856d15e1007e3018607006a140c36b830f12ea007c56741058b4e0236365808c80df180c303806f0c2200d454f8b0b1b1628b2037c611001204140a686070c0600d46188b0b02ba01bc6018b73187d057630181bd1615041630186070c2200d454f8b0b04fa30ea004c611001103fe0a2813681db05144e740a189fe140c639408b897a08946c881b2801b2bac53240098c0600240b18607006a15bc07d84890b1a006c73a40098c06181c01a8163001a03b40508c4f164e362c522808b182e03fc072800918de1e6c2d385030f023172045c603164e17440158189011503fe3018c4f0c0e00d45938d8b148a167c21f85d9016640c47e640a181da180c303803502c6216405081a7087e139c0dd80ff020a1ec4083850302b903fe3018607006a069c2ee82ef0f360c4c0d084bd01fe0bb44d482b9033e191474840ff85de180c3038035034e1774196819e81430284076860302c603fc0b4800902c905a621a816881ff028407686030c0e00d442c85f501fe062c2d38503086a2bfc6038b510ade10fc3e6418b8c0642fa07fc0a10c06181c01a88590bea1e6c41790bf0b4e140c07f815f858a1e543ba8a1881ff2c5458f863f15fd0286076800d0c06181c01a816310b202840d3843f09ce06ec00a86d7069e1d1c0af80ff0f160142050c0ed001a058c30185d1005605940de8367001202820b2cb1512ea10fc27340ed8c06181c01a88590bea17440448b0b0ade0b1410b8d8b145a30fc2d3850300fa10d433c80e918060d9c417408b938603b462e400d8c06216466b800d02ca180c3038035165a085c6298c6b0ba215bc6c58587148e062c63084bd00122a1c045863d048a39da004c1bd065a00220c5c5d103130d9c0de418196e631ca006c6030c0e00d459685f516ca085c2b78277001a02ca0bac1eb11490516095861103a60762095c12511d5003e169800f04a2344a08bcfe91ff63522089c64d0856192a053c1cf014d044662a832f065a198470f82331799043e26c814520c5041e2fe891481f7085c52f40ed81ee094a074c0fb172a)) (q (ReplayFast.packedGroup 6 0x2ac096900b03f60c6c06a80170e9e1d5439a87091f22034206ac8e9197233642b088eb044607fc06d80d715e6118464b400d804a00fc0a680210cb21f7c06f894102321cfc01e80d502e207fc006816e81bf034c05e40a9807e11bc4df84b70cb2107404887af00e2034c6a8811d0152045c06f8941017b02f401e411799e600f2060c94112962e344d08985030e256a054c14d137e09ac2278659083a1ebc0388d51097612dc31b803f012211bc069803d023a33cc0548941017b0d1c1e383cb1c7102a60a687df19b200f401f80d30ac200843018659023214d42f0850f01821cfc0b880a901aa02f40b782cd042e059c4b040d592aa252478e895281a71ebc01f86030d323d6409180d51e8626fa05ec2a91a76250a054c97d12f23c744bf403f8152121c3d78cd90ac2093c0a686030cb213747988123007e10744df826b08de01c425b837b027e084c08c85290a5a344401e8ffb1ee6045c0248115015602f40b981fb02b6191c1c5884101a605d41e383cb1c1e36bc6f88d27097e14120bac77b078622d46978e1314fa05f4684417182e2264a0b9c0ab11d60a6c1794171878e0f2c732416f886625a2069c3410aae25a410b89a2815302a406980a90592121c47582be8153180c7f4826f02ca05bc310814d09aa02a20b7cfe902ca19642438b2e82d302ec74f8a9082cb18cc5e541618cb210741d0403394d600cc66b8b9a806700cc5bf8161086a2e620b1c58100790586074803316fe29ac0b18b9d071605340b08021131200f41e98f7f0b020e244fc82b9105607fc74b8ea10a5a38ba019ca6b006605944c440338b3a2e740b1802b006627e43c48b3682cb03a40b0c0f702c1016e7c58f8f03ea016a0b1c611173d058642e8ad682bf0534010401180222fda0aec01106cd056e00881b0827f00440f34135802204d209ec0111c95048600882d68237004429e410b802239ba082c01109e9040e0088a8681fb0044432400b8022002a075c01102dd0356008820e818f004471b40c18022071205ac011101902c6008881480df00441b9406d802218e2023c4b1004100ee008865d1c6d0086010804700aa00ec5d04055887200f2010c08f00de00840f2802100da1b5c010831700aa2ab458c81c7079e091a036c51b1811011e058806f0ca6011c550803d155e0eb4036806f14ae180c688803b1a2e085c03984711cd501b60088047154200f40378a570c06194c2c080b1155e05d468883ad00d902c6023806f00aa2ab401e8a970b0217b42c184030b5e2bcc058859f13a1015602a806e808f02d401d804700de008406084a519750306023803b0872206451b40b58bde011c2c080b513ca2bcc03740b580de0084252843315ed00ee01d806e813719cc060406f8c22011c0378c0f186235ec623405380a605ca037c06f105e311c58f80110caa026c5ad80211c6e28f455980470c0202d45d486d718c231942bb84c2816b0ab43788c648137004401081f121aa3182047c433007900860238611011e311c4dd8021186220bc23684e680431844010803b1565025e3b6803c81271b7c39e408f8076008203ac38d007901be62e8439008d0176008810a809f00246784021807a10e401e8073136e2c5c044809b1881004601086310c5a39c444e8fe900ba0474094806f007a184431786310be205dc03a8011009e323463c8c8f02ae1f8c1554011804231ec63e8257002101d601e85f1145a1f9c63f846d146901be091805d8be617c45724059879600f2027c5f30be2012a010c04f18be174c2e880211ce6157400e8efc804301642f985f11ef2162c64f8fe91ff6008202cc03d0be617c402c858b19f6034c11c8057193a00741de8c9f078a32840948c9a80b339cc2e985d10ab615640698057003a086a027c5f30be221b2010c03d0c5e17cc31683c3193a0e841d3802100821012026c64116e9012e308879e807b00f402c804f00960134301805d16ee18741578561009617bc028405d80b23a94025403d80960164027803d150a024c62a85830161014e077805280b3012c0498603007a016467a86ed0806160c1e0857c80b3013c02c8b7715da0abc06a804f17da013c542804b103210d450884a5178101660258093009e07bc0268a85117e2fb4175806f11722d2457a80f713361b5c21a8bc0809b012c049803d009900ce019801480a32b4c77d404f80b2012c661804f00ba2b444ef8f170e8e0c6c3c589110b4a014202ec059009e330c025805d0ade01d457989cc80eb016402e856f042e01f413a8a1280bb03ac533404f80b2012c0498653009e00ac12d88d7008e03f402e807d17de10d45e1405d96d62dcc5bc404f8a72016402e804f14ce03a44c180f71aca2de2027c04f055e01f42b78bd1133a085c54586e30d8608aa02eccc30096194c3018a4f15a22b8c4b382af00ba2ba40a6804703da2b2418880b51df60c6c0fd405d92ce2b44661834a80b3012c475848700b2012c04986d70a72345c1758001042e03f202cc04b0a72345c02c8a4f042e023a02cc04b1f3a14e40258d1705d601bc0f780c712ce2ba40e68ac8807b025c2a580970c6a18cc313804b0126101c2ce803d0b4a169c2018a84807b025c03a8a67139a0ab453c804b00b20c6c82984bb00ba012c304814d007a07bc2228e330b7a3bca02cc09700ea299c19e870900b2) (ReplayFast.packedGroup 6 0x1fba0c4c4b509ed061e01c806f1e2e061c18d80091b7d061e01c806f00c200b4039403980621e4c39a80388063042c05d80610f623cfc0188657020a011c05a8009025e3dbc25d864d016e0c6c8034031806201843a3870100e60bdc05e4031821602ec030815f002e04bc05e80310c4500f61e1803c83030f1c01e417d878a00f20bcc477007905d624583e48297122c0a5417389163d22010c4ad004105c626c802082df135c010416b896600820b4c4af0041019e033816882430444090400380060caa084c24f0211057632e84fa82170c44093810b00e605ac0ae80bd016a05bc03081ab213e23920b7c311024e042c0b580b5191203bc08782bd036505ae01080b510b20c44093810b00e6043c15e808b00c206e43ae90250346086446683d101de3d02093c08f01b500e606d810f016a294401e40318df2368405b4013817600bc00985a50b4e04e430380310cae192c05b831b059a236c7c088590f6100c6009802f0b5616a41278149017601cc1f48127017a0ab442c86231dc6205c38480311e2e00b47d78321035a00e2009c24f029200bc05d885905520834009801d01b616747718cc919b607d42b0893f0271059e0a3815300e504fe2f787470e020bdc09f416190ba037a0adc0f701f90046301801105e9042e2d0810a82a71844706401d8c22007207dc61101f5038630880e0828f18440a341098c220422034c61100d1053e30887e681b3184406c414d8c222dba0a4c6110ec1050e30889a6828318440ec413f8c223bfa09dc6110d1904d63088852824f184442741238c221fc208ec6110fe90466308881c822f184461441158c222c52089c61116b1043e3088aa8821b184459d40fd8c22300a06fc61115fd03763088a2081b7184454940d78c222e1a06ac611182d034e30888dc81a318444d240c18c22270a05fc61112ad02f63088a768177184453240b78c22297a05ac611153d02ce3088ade8153184458540a38c2228b204ec6111489026e3088a028133184459340918c222d42043c61113e102063088ace80ff18445aa407b8c2227aa03cc611131901de308898080e3184451a406f8c22276a030c61112c5014e30889b4809b18444ba40438c2226b2020c61111e900fe308808721aa0072017c6110a9600bc4e485ef166630fc3708a8a805f184401f8bb50a9601041b5802e807f184401f8c6f217e184432b804116d2152c36b80c7149600741048f8b1e6a2f6c2a54041808200fe32a804304b600fa021c6111496152c40c8b32808318446378015007e00ac85f403f8c22007466b854a805f18445b485ef1e2e0dd401786231496068c7c086e7063209c4319857a8077195c0fd4039813601e2014c389007900960f28025007600a401ac611024d00a6012803b074219740f281cf09ba093c18b814f067221b42c78e1101321acc3398fe909f234ac05f8077006208d471e4025896e0322011c46d00790076629801d183630ec6bd803c803b00740a686550042314c2228025018e00f461d846d0012291c0118bb114463c5c1a88034804b00740a680210caa008c4e2803916ca017403d401d804a013400e89c5158230ec013c0f701c500960118ac1176200940138015036e2cb2013c021004631ac56089c5168e30ec07b8c53009a0b9452940258042008c5608b65004a27145a38821187500965b2802100462b045d8802700a607d47c586dd0dca3cfc39c8c3b009a0272011c0271262008c196802902ba043c0a28025026d00a632b802300422b0451187930f623cd479f8c3b08820fcc59280fd165a2a2c4e240238cae2d940118c6b010200a401089c5007300e4560402395822d941638023003a271468d8c3a80472b045b286570042008c4e28039987600240f640238cae031c011401d804e00e45b2801d1762020456080b303ea014c0114039803a2ec40a68a23096605041898015007e0c6c01c83290dde010a01cc03f066a0ccc498814d002a2cb401c8ac0807f24c4189814d002a2cb40a08ac1153a0c2c2f1816b123a04ec01cc4d7017601fc1e78806803b009c01c8029007e071c4668ac116ca31ac00e8c52807f05040e38418807300a40118c6a8053197401484dd1262020418b8009027a20143f784d3037d00d65238a231876133c5c2402f8bde1ec2014c14d022201740108b2d006a060460d40279582291c40c8b2c804b195c3e081530225008e21a8c1a803b03bc57a8c3a802f168425a80b48017121c3d781230046009c0148017003a1ebc475800b00e2053474a81490c0601bc1618cd90ac200fc32c841d1dde1e9c11c8039007a058408c802500c205bc0178945016e254a017c179055242244b0402586a624ea011c7af0246196427d800b096a01041d140178016336441d836f059500362f784748017034c66c85610f5e23ac01f814d0c06196426e800d007a3fa408e81231a8e3444785891118aa046416781350016008c00e8333046e0434113841d01ba25041928efd128203047168cf71b9637dc051802f1aa900363d7812301a602f43d78cd9007e23ac00b8143137e22dc32c841d096e09ac25d80a9029a003404885610042047408b812d15e622dc3668510802f196420e89bf096e09ac25d80a9029a003400c802511d600fc23780910f5e034c010860302320ae439f803d023a015c0b88117022a))) (q (q (ReplayFast.packedGroup 6 0x2ae4054404d8006010c42c805d0e8e1c040028ce7201a01fc05182f7009a0222034c0690b9a10fc786800301ee014a034c00300d203dc42c879300a62ae40a6406990b2188c373883f015e045202ec003017a01e4074805d00c7172c68d405d90b21e4c0748033017a10fc55c80b280b70ac40d48342807f00fc065400380b60bbc001405b80ba001403185ef0f62188c7c086e700d201ac02d809a80d7018c6b8805c80d301742f780630f321b3c3a38701005e01a442a807b046207fc7674069800a00ac00e8cd700b9018e02e810d0102018c40c808680c706dc002405d80ba02ec02e8003819600fc001405d817a02dc18e88590f62401c7c0812d1daa08bc02e800508321f6c0d18cbc80bb02f405b8859063a3c5c037404d8caa0172025cf8b00ee0b8a022c6570161005e00284b50caa02c4090859d002d00966b880be800b001426e8140800b0014012802f008a0074511804d0096057a026c0030142036a022c6550006096c04780db01a24032012c08f01a9001600182ef000a01a4012808f01b90096022815f0caa00bc00182310bde0ea44968d750fda188c367877d0e020c6c37380251dd2166406980d707aa0c7c2e08faf040e1e42022c0bd02be00bc06d83d300060bbc0a4806f0caa21646418f1706360092002c02f000600140398789013900962d285a70192192a002c003005e057c0028231008a036c0128061025e287a012c02f000608c40af82ef096e073c05382a9009a1e1436d825f00d60092026c15f005e011406d83d3000608c432b82ef194e3ba409c85a50c0e3154790821502ea3a041a28e7c808b000c118802902be0bbc7c7861b0dc60c6c3be8ca702723c842d28ee901c10016014815f000601bc06e811900c63e3c1e986e30dba00143be8f3f017e16542e4848f09762012001c003011e036c06e881901bd00ee40c804c804b33bc37d81728007000c0478090800700bc08585ef008a03fc159803b000604e43bb85dd019e3c12001c10b004a03b407f82b5065a000c3038071006e0ea42d2845b0efa066c0b88de9045e3ba4068403b808a042c0a285ef0f66217439c80a9022a00ec7028146808b0094085804501ce00940af80ea808b0114012810b01ce0094075c43502cd0116012810b0bde00bc022859f003a039c025c3d30095039e06881608097092c32a80090c9204ec0ac4045862200bc075804507a6042c2f783110f661d4c07385a50095039e32a80090c9204ec1c14045808a037a06cc0470209011625a804481a303f407b80d0819b015403940718cae19242d78ce880c7057c2d280630052036409c90411e4212ec18d802f07a60b1c30d82df04621b74541807080c7057c1f485a50caa17bc177802f07a6169c09c860720823c8410a818b06360ae40318efb1cfa08c404d40c98c0e04e2009c0b50a2e01bc17781350026002425a815f0caa032405e8029002e315419780cd05a210740c4810f08d212ec66887311e7e3394096812f0d2a0182064c06f0bd6188c37c80b719d600ba032c06f05de004c03281390c0e195442c802f0292085406480bd0c4602dc37c8cea8193142c303859d02be12d417786d700520b440308049029604bc6a0406585de2164017814900c9011642c80ef02d2011406d80bd030e04ec25d80e6808b03bc42c86230dce20fc06480f7008901de03b80f700fd03ee0c28493025e010a077c4b709720502073cef3005d038606e80db0f12024201fc627004a00fa065c025002b0c4c09e8014804b042c0128cd70039012e1e985ef0f261ecc3d88f350ea61dcc2ca8ee90b92172c1178edd05ba04b40fa830b1f620a22012c02b0626167c09e8140802f009400b8139003a00a41c98cfb003a04e4025806f1c120aa43b886c501f608a2012c01d019604e40148393004903662d3802e819700a400e8139009636f409340af804606ca012c02510b200e201ac04d195a0202014c0af1d4a2164014808f006a005c0ad8038806b02bc752814f006a032c752808f005200d407b80fd096a045c057814f0552058c0e9865d02aa13dc25d80d90e9e33940af40d983fe1b0411640359d4a02d401a810f087e023c06d84691f9a12d41c08075003a167420440cb97ba0382014c0af1d4a018401a846902c600a40688017029e0aa40ff80cb02f601da065cea5061e349406c40298086014c21f80291f9900d60578ea5006a1b5425a8045811e034201dc009022204dc19682b3007500d60e980ef006a0d6c7f4886f01ce065c6a8815c806b00d40578ea501c201142c680cb0236042418a8eb50b3e20da084c0af1d4a053c0848bdd024d046e0e9811a8197011401a852d0a56032c25a840881973a9406480f7024d032604780fc808b02bc75280e110b203240228d2d0071011606480cb015e3a94070816303a6053c7ac811b021201146f38d2b17ba34dc22980b48237197420e40c9815e3a9407080350cba07d4064814f03fe049c25a8bb8819300bc42c80af002e032401c8d5b02d203dc28580fd16e604e201ac0af1d4a216400e80350096081401c4035815e3a9400e858f02c6216407080cb0422005c01c80350305032e0b181d31bf2055c7f48cfc815f201407784f9019602bc08d418b884605d2057c02509a602ba08dc025039e197418b83590576062c08d40a3816a07fc051418b8012) (ReplayFast.packedGroup 6 0x8c02a803e800f003c0038003006e005c0138036800f0104001c00f0bde002400085610032007c0058539001e002400c801b0002001c10b8539055e023403e831b009a2704008800300290066009801d00560064455807d011e015460a4019801e004c00e85ef055e00ac00085610032023c57e401f855e00644b9401d8042003c29c85ef0002158400d801d055e0064595401d842e00042b08539055e023400e831b00060132004c00f002600042b0801101ee002c01180090b4a013418d8f910e021b7c39982df0b9a115c0bc860e801300042b08023002203dc29c80090636007c04982de803f00042b080110b8e17342e58f910e021c0c399876b08ae06042a34009808e002c0008009002203dc01282df0586007c02a85a2804b002c00880f70dbe1c04012843f05ee2c3a012c6e50e72115c02c84588047004407b85ff042e2a2c14086e30dca0c6c3bc8739009a16942a4854d0b922fac0be8456802f008c00b4013801e00946c5800f00020aa42b085ef0026006401c40258016009402a89e6804b14e400d800b005a00040148055004900a610b8561055e0072010ccd7001d007664880508033169c3c7401582f23932009c56100d1003e00580cc80030004010400d80aa023c01a400182520002004c0450001001e0148000800b0abc028400380be09fa000c0550002001c025800500ba142c01780030012189c29780b9053e400c0294005802602240398469000a003c0478c0515f20034608400f984a004a002c02d04223a1c0028e28801b01d418688328007018c7ae80088003004c0258007023e04947f4819102da000c0558221000200340818d4f00c218d44408455009d00360478055050e304a001cfe902da019402b801903be3dcc7f4819102da003400180b91d8a003c18c816502ed003e124808f001e0072001c16d1d8a00540bb8319011e0074001800e803b015450e40158c6605ac0b2801502e5003602f802d1fae0a1400e40078026047c006804b02c6001c021801308d2006c000805500e602244b7805b1ae600f41988f088087010c02e850b005e189c0248d78800f00340b1801300ce00bc00340678096006c000805500e6022407b896e801b012c0098469001a03340718010801b012c066804b00ce0154006406780960814009846900aa025c044404b8096004a002c0050981000e033800280d32bcc001405180a2000a032c0950005018e04f800280c300147fe405f800a350a02ec5f70005016e4ac800280a740a4001404fa0a6000a026c9110005012e2438002808f194c00140458c2a000a021c605000501060028964807f00144c5403b800a2eb201cc00515b900de00280e8806b00145c04033800a2e0a018c005175500be2c18002805b001415c40298c2e000a012c00513f9008666c8002803b0c64063817700da02141364017800a00ca009c7af0005002e00580028023000c00580550111001600182eb000900360528088800b0154001800b0026001400889c0800b000c00b83150016013c0728603002600340508011137a1fac4a889d5053a0012008c003002e0c54005804f01ca0034044860311d611a432d80f703da0eac06c86e502561ce41ab835d08ae0c6c15a843d087e24a4008812d004205bc4808f62802f000c005804f01ca00340098089121a005c00e8951004a253c5218a410a060eac36e81071461009600180130016013c072800d058e02244758469004a27040ff82e118990096001800b009e03943c4800c803b003451f878918d1005e001800d058e158400588d100bd004e0e38003062e196c1ae8ffb00060c5c32d835d002e0ad41ab88eb023e3fa402b801302ee129c1818284802f000c32d831706ba3f2c1ab82931faa3fb479b40139fd21c8a006c0031d4a0332004c0030c0a160c2fb857d095500164b780008007009400680b500de216400180050012004c05d8037007e16940878061002e01cc15e808b008e01142ce802f003a3864080401380ca004c00e4025801a000c002810510b212e4018400d804a00342f786230dce015404480c115160262012c00300520094006801700fe02bc08940258bde0b1c01286230dce0b7c00680030052054a012c00d0bde1ec479f802d0976000c002802501b203ec31186e70f661ce426e82ef067204ec73484910086048c0298479026204cc70288f3064e3d8407c83630d6a02b40fb804a804b0034012800d0bde188c37382c705de012c68d80a2805b000c00685ef0e8e1bac3d88f81001200b431186e7058e0bbc02580a31a3600ec05f402d8cae193418d8e89045e28ec00282ef01b2020c0978035023a0b9c0388138801b000c00286d7003a00bc0508003000a1b5c01f8657018e021c017801d028640b2001c00d016a043c057805d0006003403080b510b200e4087843f00de061c25d87470e0200b47d7807302a214440af400d80062164017805d0c461b9c3a38701000a01a427e85c90b9614042838509003a1674006806302463c3416e80f901e607d406185350d6e0e047e688e11f2205fc3de400d800a00bc0348501003a167428181390a12141c2e5800310b2017431186e70e8e1c040208043009a03c402d82dd01ea02b40fa893f0ac200347a688e1034a0312034c00300d2010c026806b027e0222035c06910b21e4c0af813b022e)) (q (ReplayFast.packedGroup 2 0xc02a803b055e001c18d804d0b4a380c496800e800f00140018001005e003c438803a800b00042b0800f000e17bc0024007800e00042b0803700ea39fc00740078016015401840038016011c00480210006004c00380c7006610d401840098006004c003802b11560032003c007001600042b08003001e) (ReplayFast.packedGroup 0 0x160014000802f0ac2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27005 : (runProg 6 (evenMask 217) (s27005,get4 s27005 0) p27005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h61 h64 h68 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4203,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z877 20),(R Z5243 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1972 u104 104),(R Z5710 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3034 57),Z7422,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z288,(R Z4388 u107 107),Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R Z5356 u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2266 u12 12),Z6245,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3385,(R Z7646 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z477 76),(R Z4596 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1485,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1485,Z1485⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨(R u7 Z714 7),Z4977,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5601,Z1712,Z1712⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7154,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5266,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2016 71),(R (R Z5753 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3123,Z7503,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z310 7),Z4463,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,Z6694,Z2336,Z2336⟩,⟨Z3445,Z7721,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z588 76),(R Z4659 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1556,(R Z5488 u91 91),Z1556,Z1556⟩,⟨(R Z2582 u54 54),(R Z6998 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3663⟩,⟨⟨(R u71 Z751 71),Z5006,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5625,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u126 Z2818 126),Z7232,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4288 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1054,Z5293,Z1054,Z1054⟩,⟨(R u57 Z2089 57),(R Z5789 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3247 127),Z7550,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4499 u100 100) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2405,Z6900,Z2405,Z2405⟩,⟨Z3510,(R Z7768 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z635,(R Z4921 u90 90),Z635,Z635⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5523 u100 100) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2629,Z7056,Z2629,Z2629⟩,Z3719⟩,⟨⟨(R u76 Z790 76),(R Z5038 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5658 u100 100),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u57 Z2937 57),Z7301,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4332 u91 91) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5328 u90 90) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨Z3319,Z7603,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u28 28),(R (R Z5443 u91 91) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2461,Z6928,Z2461,Z2461⟩,Z3566⟩,⟨⟨Z680,(R Z4947 u90 90),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5568 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7097 u28 28),Z2666,Z2666⟩,Z3762⟩,⟨⟨(R u65 Z840 65),(R (R Z5212 u91 91) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5680 u100 100),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4215 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,(R (R Z5249 u100 100) u107 107),Z882,Z882⟩,⟨(R Z1976 u104 104),Z5725,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3071,(R Z7447 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z292,Z4400,Z292,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5361 u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6278,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3413,Z7674,Z3413,Z3413⟩⟩,⟨⟨(R Z515 u12 12),(R Z4616 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1496 u125 125),(R (R (R Z5469 u91 91) u106 106) u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2525 57),(R Z6972 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),(R Z4982 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R Z5608 u106 106) u107 107),Z1723,Z1723⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7178 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4263 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5271 u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2022 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3202 126),(R Z7512 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4476 u100 100) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5388 u90 90) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2345 u125 125),Z6887,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,(R Z7739 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4675,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1565,(R Z5494 u91 91),Z1565,Z1565⟩,⟨Z2590,Z7010,Z2590,Z2590⟩,Z3690⟩,⟨⟨Z772,(R Z5013 u106 106),Z772,Z772⟩,⟨(R (R Z1764 u100 100) u106 106),Z5630,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u56 Z2828 56),(R Z7253 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4296 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),Z5305,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2102 57),(R Z5796 u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7581,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4508 u100 100),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1244 57),(R (R Z5419 u91 91) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2423,Z6905,Z2423,Z2423⟩,⟨Z3519,Z7842,Z3519,Z3519⟩⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨Z1640,(R Z5527 u100 100),Z1640,Z1640⟩,⟨Z2635,Z7061,Z2635,Z2635⟩,Z3732⟩,⟨⟨(R u76 Z797 76),(R Z5052 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u40 Z1824 40),(R (R Z5664 u100 100) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2945 57),Z7309,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4340 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R (R Z5342 u90 90) u106 106),Z1112,Z1112⟩,⟨Z2242,(R Z5839 u117 117),Z2242,Z2242⟩,⟨Z3327,Z7612,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),(R Z4560 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,(R (R Z5447 u91 91) u100 100),Z1367,Z1367⟩,⟨Z2481,Z6938,Z2481,Z2481⟩,Z3572⟩,⟨⟨Z692,(R Z4955 u91 91),Z692,Z692⟩,⟨(R u1 Z1674 1),(R Z5582 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u20 Z2670 20),Z7105,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3776⟩,⟨⟨(R u65 Z849 65),(R (R Z5218 u91 91) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5685 u100 100),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5253 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5732,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7466,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5367 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6405,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,(R Z7694 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4631,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R u126 Z1535 126),(R (R Z5475 u91 91) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3635⟩,⟨⟨(R u71 Z736 71),(R (R Z4992 u100 100) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,(R Z5612 u106 106),Z1730,Z1730⟩,⟨Z2731,Z7203,Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4271 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R Z5278 u107 107),Z1032,Z1032⟩,⟨(R u40 Z2041 40),(R Z5766 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3206 126),Z7518,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4485 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),(R (R Z5393 u90 90) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u126 Z2382 126),(R Z6891 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R Z7752 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨(R u127 Z1589 127),(R Z5501 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2608,Z7023,Z2608,Z2608⟩,Z3707⟩,⟨⟨(R Z780 u12 12),(R Z5022 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1777,Z5641,Z1777,Z1777⟩,⟨(R u127 Z2869 127),Z7274,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4307 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5316 u90 90) u91 91),Z1077,Z1077⟩,⟨Z2145,(R Z5802 u107 107),Z2145,Z2145⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7589 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4524,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1253 57),(R (R Z5431 u91 91) u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u127 Z2430 127),Z6919,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3527⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨Z1651,Z5540,Z1651,Z1651⟩,⟨Z2645,(R Z7072 u28 28),Z2645,Z2645⟩,Z3738⟩,⟨⟨(R u76 Z802 76),(R Z5200 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,(R (R (R Z5668 u100 100) u106 106) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z7322 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4068⟩⟩,⟨⟨⟨Z264,(R (R Z4356 u91 91) u117 117),Z264,Z264⟩,⟨Z1124,(R Z5346 u90 90),Z1124,Z1124⟩,⟨Z2247,Z5855,Z2247,Z2247⟩,⟨Z3372,Z7621,Z3372,Z3372⟩⟩,⟨⟨Z446,(R (R Z4575 u106 106) u117 117),Z446,Z446⟩,⟨Z1461,(R (R Z5452 u91 91) u100 100),Z1461,Z1461⟩,⟨(R Z2501 u104 104),Z6947,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3589⟩,⟨⟨Z701,(R Z4960 u91 91),Z701,Z701⟩,⟨(R u65 Z1692 65),(R Z5590 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2675 20),Z7122,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3783⟩,⟨⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1937 40),(R Z5691 u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7370,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4235,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R Z5259 u107 107),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z5739 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3118,Z7495,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z304 7),(R Z4435 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5375 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2323,Z6525,Z2323,Z2323⟩,⟨Z3428,Z7708,Z3428,Z3428⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4644,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R u126 Z1546 126),(R Z5482 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2563,Z6988,Z2563,Z2563⟩,Z3645⟩,⟨⟨(R u71 Z745 71),(R Z4996 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z5618 u107 107),Z1735,Z1735⟩,⟨(R (R Z2743 u54 54) u61 61),Z7221,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4279 u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z5287,Z1046,Z1046⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5772 u106 106),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7539,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4491 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5399 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z6895,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3475,(R Z7757 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z628,Z4703,Z628,Z628⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨Z2613,Z7037,Z2613,Z2613⟩,Z3713⟩,⟨⟨(R Z784 u12 12),Z5031,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R Z5654 u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z7297 u28 28),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,Z3877⟩⟩,⟨⟨⟨Z194,(R (R Z4321 u91 91) u100 100),Z194,Z194⟩,⟨(R Z1097 u30 30),(R (R Z5320 u90 90) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2161 u46 46),(R (R Z5812 u107 107) u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3302 126),(R Z7594 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4539 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5435 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u127 Z2443 127),Z6923,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3533⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4940 u90 90) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1656,(R Z5557 u107 107),Z1656,Z1656⟩,⟨Z2660,Z7076,Z2660,Z2660⟩,Z3756⟩,⟨⟨Z811,(R (R Z5204 u90 90) u117 117),Z811,Z811⟩,⟨Z1893,(R (R Z5674 u100 100) u107 107),Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z7332,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4079⟩⟩,⟨⟨⟨Z269,(R Z4376 u100 100),Z269,Z269⟩,⟨Z1128,(R (R Z5352 u90 90) u100 100),Z1128,Z1128⟩,⟨Z2254,Z6046,Z2254,Z2254⟩,⟨Z3378,Z7632,Z3378,Z3378⟩⟩,⟨⟨Z460,(R Z4584 u106 106),Z460,Z460⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5457 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2505 u104 104),Z6953,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3596⟩,⟨⟨Z705,Z4968,Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5594 u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7135 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3789⟩,⟨⟨(R u20 Z868 20),(R Z5238 u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1959,(R (R Z5698 u100 100) u117 117),Z1959,Z1959⟩,⟨(R u57 Z3021 57),Z7409,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4208 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z878 20),Z5245,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1973 u104 104),(R Z5715 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7424 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z289,Z4391,Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5357 u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2267 u12 12),Z6246,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3386,(R Z7649 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4603 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1487,(R (R Z5465 u91 91) u106 106),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z6965,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3616⟩,⟨⟨(R u7 Z716 7),(R Z4979 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,Z5602,Z1717,Z1717⟩,⟨Z2694,Z7173,Z2694,Z2694⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4255 u90 90) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R (R Z5268 u106 106) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2018 71),(R (R Z5754 u106 106) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7504,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4469 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5383 u90 90) u107 107),Z1182,Z1182⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,⟨Z3446,Z7722,Z3446,Z3446⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4660 u117 117),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1558,(R Z5489 u91 91),Z1558,Z1558⟩,⟨Z2584,(R Z6999 u28 28),Z2584,Z2584⟩,Z3670⟩,⟨⟨Z758,Z5007,Z758,Z758⟩,⟨(R (R Z1760 u100 100) u106 106),Z5626,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7242,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4291 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z5294 u117 117),Z1060,Z1060⟩,⟨(R u57 Z2091 57),(R Z5791 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3254 127),(R Z7568 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4500 u100 100) u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1235,(R (R Z5408 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2406,Z6901,Z2406,Z2406⟩,⟨Z3512,Z7814,Z3512,Z3512⟩⟩,⟨⟨Z637,(R Z4922 u91 91),Z637,Z637⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5524 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2630,(R Z7058 u28 28),Z2630,Z2630⟩,Z3725⟩,⟨⟨Z794,Z5040,Z794,Z794⟩,⟨(R u40 Z1819 40),(R (R Z5659 u100 100) u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2939 57),Z7303,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4335 u91 91) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5333 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,⟨Z3321,Z7604,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4555 u106 106) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5444 u91 91) u100 100) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u40 Z2463 40),Z6934,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3568⟩,⟨⟨Z686,(R Z4950 u90 90),Z686,Z686⟩,⟨(R u1 Z1666 1),Z5570,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2667 56),Z7099,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3763⟩,⟨⟨(R u65 Z843 65),(R (R Z5213 u91 91) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R Z5681 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z7340,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4216 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z897,(R Z5250 u100 100),Z897,Z897⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R Z3092 u64 64),(R Z7451 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z293,Z4403,Z293,Z293⟩,⟨(R u7 Z1146 7),(R (R Z5363 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6281,Z2295,Z2295⟩,⟨Z3415,Z7675,Z3415,Z3415⟩⟩,⟨⟨(R Z518 u12 12),Z4623,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1497 u125 125),(R (R Z5471 u91 91) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2535 121),Z6973,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),Z4984,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5609 u106 106),Z1724,Z1724⟩,⟨(R (R Z2716 u84 84) u100 100),Z7182,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3827⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4265 u90 90) u100 100),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5273 u106 106) u117 117),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u71 Z2023 71),(R Z5761 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z7513,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4480 u100 100) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,(R Z5390 u90 90),Z1196,Z1196⟩,⟨(R Z2346 u125 125),Z6888,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,(R Z7746 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z595 76),(R Z4679 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1577 u63 63),(R (R Z5495 u91 91) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2599,Z7014,Z2599,Z2599⟩,Z3691⟩,⟨⟨Z774,(R Z5014 u106 106),Z774,Z774⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨(R u56 Z2829 56),(R Z7254 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4299 u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R Z5308 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2126 121),(R Z5797 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7582,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4516 u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1245 57),(R Z5424 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2425 u63 63),Z6906,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3521⟩,⟨⟨Z649,(R Z4927 u106 106),Z649,Z649⟩,⟨Z1644,(R (R Z5528 u100 100) u117 117),Z1644,Z1644⟩,⟨Z2637,Z7062,Z2637,Z2637⟩,Z3733⟩,⟨⟨Z798,(R Z5195 u90 90),Z798,Z798⟩,⟨(R u40 Z1829 40),(R (R Z5665 u100 100) u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z2946 57),Z7312,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z4343 u91 91),Z247,Z247⟩,⟨Z1114,(R (R Z5343 u90 90) u107 107),Z1114,Z1114⟩,⟨Z2243,Z5841,Z2243,Z2243⟩,⟨Z3335,Z7614,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z4564 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R (R Z5448 u91 91) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2484,Z6939,Z2484,Z2484⟩,Z3574⟩,⟨⟨Z693,(R (R Z4957 u91 91) u107 107),Z693,Z693⟩,⟨(R u1 Z1678 1),(R Z5587 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2671 56),Z7106,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3778⟩,⟨⟨(R u65 Z851 65),(R Z5220 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1925 40),(R Z5687 u100 100),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7359 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4227,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5254 u100 100) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5733,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3102,Z7470,Z3102,Z3102⟩⟩,⟨⟨Z298,(R Z4423 u100 100),Z298,Z298⟩,⟨(R u71 Z1163 71),(R Z5371 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6409 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z7695 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4635 u117 117),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z6982 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u71 Z739 71),(R (R Z4993 u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1731,(R (R Z5613 u106 106) u117 117),Z1731,Z1731⟩,⟨Z2735,Z7204,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4272 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5279 u107 107),Z1038,Z1038⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5768 u106 106),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3207 126),(R Z7525 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4487 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R Z5395 u90 90),Z1210,Z1210⟩,⟨(R u126 Z2384 126),Z6892,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,(R Z7753 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z618,(R Z4695 u117 117),Z618,Z618⟩,⟨(R u127 Z1594 127),(R (R Z5504 u91 91) u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2610,Z7024,Z2610,Z2610⟩,Z3708⟩,⟨⟨(R Z781 u12 12),(R Z5024 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1787,Z5645,Z1787,Z1787⟩,⟨(R (R Z2874 u117 117) u120 120),Z7276,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1079,Z1079⟩,⟨Z2151,(R Z5805 u107 107),Z2151,Z2151⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7590 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4528,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1254 57),(R Z5432 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u127 Z2435 127),Z6920,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3528⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1653,(R Z5544 u106 106),Z1653,Z1653⟩,⟨Z2646,Z7073,Z2646,Z2646⟩,Z3739⟩,⟨⟨(R u76 Z803 76),(R Z5201 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,(R (R Z5670 u100 100) u106 106),Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z7325,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4071⟩⟩,⟨⟨⟨Z265,(R Z4363 u91 91),Z265,Z265⟩,⟨Z1125,(R Z5347 u90 90),Z1125,Z1125⟩,⟨Z2248,(R Z5858 u117 117),Z2248,Z2248⟩,⟨Z3373,Z7622,Z3373,Z3373⟩⟩,⟨⟨Z450,(R (R Z4576 u106 106) u117 117),Z450,Z450⟩,⟨Z1464,(R (R Z5454 u91 91) u106 106),Z1464,Z1464⟩,⟨(R Z2502 u104 104),(R Z6949 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3593⟩,⟨⟨Z702,(R (R Z4962 u91 91) u117 117),Z702,Z702⟩,⟨(R u65 Z1694 65),(R Z5591 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2676 20),(R Z7130 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3784⟩,⟨⟨Z859,(R Z5235 u100 100),Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5693 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7379,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4239 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5260,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3119,Z7499,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z305 7),Z4447,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5376 u90 90) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2325,(R Z6562 u28 28),Z2325,Z2325⟩,⟨Z3430,Z7714,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z585 76),Z4651,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,(R Z5483 u91 91),Z1553,Z1553⟩,⟨Z2570,(R Z6993 u28 28),Z2570,Z2570⟩,Z3647⟩,⟨⟨(R u71 Z746 71),(R Z4997 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,(R Z5619 u107 107),Z1738,Z1738⟩,⟨(R (R Z2744 u54 54) u61 61),Z7225,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4281 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1047,(R Z5288 u117 117),Z1047,Z1047⟩,⟨(R u40 Z2052 40),(R Z5777 u106 106),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u127 Z3242 127),Z7542,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4492 u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5401 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2401,Z6897,Z2401,Z2401⟩,⟨Z3501,(R Z7763 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z629,Z4704,Z629,Z629⟩,⟨Z1614,Z5519,Z1614,Z1614⟩,⟨Z2619,Z7038,Z2619,Z2619⟩,Z3715⟩,⟨⟨(R u76 Z785 76),Z5034,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5655 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7298,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4323 u91 91) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5321 u90 90) u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2162 u46 46),Z5818,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3303 126),(R Z7595 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4540 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1296,(R Z5436 u91 91),Z1296,Z1296⟩,⟨(R Z2449 u107 107),Z6924,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3534⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4941 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1657,Z5564,Z1657,Z1657⟩,⟨Z2661,Z7078,Z2661,Z2661⟩,Z3757⟩,⟨⟨(R u1 Z817 1),(R Z5206 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R (R Z5675 u100 100) u107 107),Z1894,Z1894⟩,⟨(R u121 Z2956 121),(R Z7333 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4080⟩⟩,⟨⟨⟨Z270,Z4379,Z270,Z270⟩,⟨Z1129,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1129,Z1129⟩,⟨Z2256,Z6114,Z2256,Z2256⟩,⟨Z3380,(R Z7633 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z461 u12 12),(R Z4591 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5458 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2506 u104 104),Z6955,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3610⟩,⟨⟨(R u7 Z707 7),Z4972,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5596 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2681 20),(R Z7136 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3792⟩,⟨⟨Z869,Z5239,Z869,Z869⟩,⟨Z1960,(R Z5700 u100 100),Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z7413 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z879 20),(R Z5247 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1974 u104 104),(R Z5718 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3046 121),Z7428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,Z4396,Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5358 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2268 u12 12),(R Z6254 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3388,(R Z7650 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z509,(R (R Z4608 u107 107) u117 117),Z509,Z509⟩,⟨Z1490,(R (R Z5466 u91 91) u106 106),Z1490,Z1490⟩,⟨(R u57 Z2521 57),Z6969,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3617⟩,⟨⟨(R u7 Z719 7),Z4980,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,Z5603,Z1718,Z1718⟩,⟨(R (R Z2713 u100 100) u120 120),Z7174,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4256 u90 90) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z977 20),(R Z5269 u106 106),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),(R (R Z5755 u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3200 126),Z7506,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4473 u100 100) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R (R Z5385 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2342 u125 125),Z6885,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,(R Z7735 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),Z4667,(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1559,(R (R Z5490 u91 91) u117 117),Z1559,Z1559⟩,⟨(R Z2585 u54 54),Z7003,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3677⟩,⟨⟨Z761,Z5010,Z761,Z761⟩,⟨(R Z1761 u100 100),Z5627,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2825,(R Z7249 u28 28),Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4292 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,Z5296,Z1070,Z1070⟩,⟨(R u57 Z2095 57),(R (R Z5792 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3256 127),Z7572,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4505 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5410 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2412,Z6902,Z2412,Z2412⟩,⟨Z3515,Z7821,Z3515,Z3515⟩⟩,⟨⟨Z641,Z4924,Z641,Z641⟩,⟨Z1637,(R Z5525 u100 100),Z1637,Z1637⟩,⟨Z2632,Z7059,Z2632,Z2632⟩,Z3726⟩,⟨⟨(R u76 Z795 76),Z5045,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1820,(R Z5661 u100 100),Z1820,Z1820⟩,⟨(R u57 Z2940 57),Z7307,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4336 u91 91) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5338 u90 90),Z1105,Z1105⟩,⟨Z2210,(R Z5833 u117 117),Z2210,Z2210⟩,⟨Z3323,Z7605,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4556 u106 106) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1358,Z1358⟩,⟨(R u40 Z2472 40),(R Z6936 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3569⟩,⟨⟨Z687,(R Z4953 u91 91),Z687,Z687⟩,⟨(R u1 Z1668 1),Z5575,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,Z7101,Z2668,Z2668⟩,Z3764⟩,⟨⟨(R u65 Z845 65),(R Z5214 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z5682 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7342,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4220 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5251 u100 100),Z909,Z909⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5728 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7455,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z294,(R Z4408 u117 117),Z294,Z294⟩,⟨(R u7 Z1149 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨Z3417,(R Z7691 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z4624,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1498 u125 125),(R (R Z5473 u91 91) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2541 121),Z6974,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3627⟩,⟨⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5610 u106 106),Z1726,Z1726⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7196,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3828⟩⟩,⟨⟨⟨Z35,(R (R Z4267 u90 90) u100 100),Z35,Z35⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5275 u106 106),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z2024 u104 104),(R Z5762 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3204 126),Z7514,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4483 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),(R Z5391 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7750 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z599,Z4685,Z599,Z599⟩,⟨(R u127 Z1583 127),(R Z5497 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2602,Z7016,Z2602,Z2602⟩,Z3692⟩,⟨⟨Z778,(R Z5019 u106 106),Z778,Z778⟩,⟨Z1773,Z5633,Z1773,Z1773⟩,⟨(R u56 Z2832 56),(R Z7255 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4300 u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R (R Z5314 u90 90) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z5798 u107 107) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7584,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4520 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R (R Z5427 u91 91) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2426 u63 63),Z6911,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3522⟩,⟨⟨Z651,(R Z4928 u107 107),Z651,Z651⟩,⟨Z1649,(R Z5530 u100 100),Z1649,Z1649⟩,⟨Z2638,Z7064,Z2638,Z2638⟩,Z3735⟩,⟨⟨Z799,(R (R Z5196 u90 90) u100 100),Z799,Z799⟩,⟨(R u40 Z1830 40),(R (R Z5666 u100 100) u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z2947 57),Z7314,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨Z261,(R Z4344 u91 91),Z261,Z261⟩,⟨Z1118,(R Z5344 u90 90),Z1118,Z1118⟩,⟨Z2244,Z5845,Z2244,Z2244⟩,⟨Z3339,Z7616,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R Z4567 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5449 u91 91) u100 100),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2486,Z6940,Z2486,Z2486⟩,Z3575⟩,⟨⟨Z699,(R Z4958 u91 91),Z699,Z699⟩,⟨Z1680,(R (R Z5588 u100 100) u106 106),Z1680,Z1680⟩,⟨(R u56 Z2672 56),Z7112,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3780⟩,⟨⟨(R u65 Z853 65),(R Z5223 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1928 40),(R Z5688 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5256 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5734 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3106,Z7489,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z302 7),Z4427,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6410 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7699,Z3425,Z3425⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z4636 u117 117),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 Z1541 126),(R (R Z5479 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2556 u117 117),Z6983,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3642⟩,⟨⟨(R u71 Z740 71),(R Z4994 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,(R Z5615 u106 106),Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7205 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4275 u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,(R Z5283 u107 107),Z1041,Z1041⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5769 u106 106),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u126 Z3208 126),(R Z7529 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4488 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5397 u90 90),Z1222,Z1222⟩,⟨(R u126 Z2388 126),Z6893,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7755 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z620,(R Z4696 u117 117),Z620,Z620⟩,⟨(R u127 Z1595 127),(R Z5511 u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2611,Z7026,Z2611,Z2611⟩,Z3710⟩,⟨⟨Z782,(R Z5027 u107 107),Z782,Z782⟩,⟨Z1788,(R Z5648 u117 117),Z1788,Z1788⟩,⟨(R u56 (R u40 Z2884 40) 56),Z7294,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4316 u91 91),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1082,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1082,Z1082⟩,⟨(R Z2157 u46 46),(R (R Z5807 u107 107) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7591 u28 28),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R (R Z5433 u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u127 Z2437 127),Z6921,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3530⟩,⟨⟨Z657,(R Z4933 u117 117),Z657,Z657⟩,⟨Z1654,(R Z5549 u106 106),Z1654,Z1654⟩,⟨Z2647,Z7074,Z2647,Z2647⟩,Z3741⟩,⟨⟨Z804,(R Z5202 u90 90),Z804,Z804⟩,⟨Z1885,(R (R Z5672 u100 100) u107 107),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z7326,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z4364 u91 91),Z267,Z267⟩,⟨Z1126,(R (R Z5348 u90 90) u117 117),Z1126,Z1126⟩,⟨Z2250,(R Z5864 u117 117),Z2250,Z2250⟩,⟨Z3375,Z7628,Z3375,Z3375⟩⟩,⟨⟨Z457,(R Z4581 u106 106),Z457,Z457⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5455 u91 91) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2503,Z6950,Z2503,Z2503⟩,Z3594⟩,⟨⟨Z703,(R Z4964 u91 91),Z703,Z703⟩,⟨(R u65 Z1695 65),(R Z5592 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2677 56),(R Z7131 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3786⟩,⟨⟨Z864,Z5236,Z864,Z864⟩,⟨Z1955,(R (R Z5694 u100 100) u117 117),Z1955,Z1955⟩,⟨Z3018,Z7399,Z3018,Z3018⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4245,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5261,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,Z7501,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z306 7),Z4451,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,Z6622,Z2332,Z2332⟩,⟨Z3441,Z7716,Z3441,Z3441⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4655,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1554,(R (R Z5484 u91 91) u117 117),Z1554,Z1554⟩,⟨Z2576,(R Z6995 u28 28),Z2576,Z2576⟩,Z3651⟩,⟨⟨(R u71 Z748 71),(R (R Z4998 u100 100) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R Z5621 u107 107) u117 117),Z1744,Z1744⟩,⟨(R u126 Z2815 126),Z7227,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4283 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨Z2083,(R Z5781 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3243 127),Z7544,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z334,(R Z4495 u100 100),Z334,Z334⟩,⟨(R Z1232 u120 120),(R Z5403 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,Z6898,Z2402,Z2402⟩,⟨Z3505,(R Z7764 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z631,(R Z4715 u117 117),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5521 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7047,Z2620,Z2620⟩,Z3716⟩,⟨⟨Z787,Z5036,Z787,Z787⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5656 u100 100),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u57 Z2935 57),Z7299,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4328 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u54 54),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2194,Z5821,Z2194,Z2194⟩,⟨(R u126 Z3306 126),(R Z7596 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4545,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5439 u91 91) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,Z3563⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4943 u90 90) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1658,Z5566,Z1658,Z1658⟩,⟨Z2663,Z7087,Z2663,Z2663⟩,Z3759⟩,⟨⟨(R u1 Z821 1),(R Z5209 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1899,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7334,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨Z271,(R Z4383 u106 106),Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2259,Z6126,Z2259,Z2259⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩,⟨⟨(R Z462 u12 12),(R Z4592 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1476,(R (R Z5460 u91 91) u117 117),Z1476,Z1476⟩,⟨Z2507,Z6957,Z2507,Z2507⟩,Z3613⟩,⟨⟨(R u7 Z710 7),Z4974,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5598 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2683 56),Z7139,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3801⟩,⟨⟨Z873,Z5240,Z873,Z873⟩,⟨Z1968,(R (R Z5703 u100 100) u117 117),Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z7417,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4212,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,(R (R Z5248 u100 100) u106 106),Z881,Z881⟩,⟨Z1975,(R Z5723 u107 107),Z1975,Z1975⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7438,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z291,Z4399,Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2287 76),Z6269,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩,⟨⟨(R Z514 u12 12),(R Z4615 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1495 u125 125),(R (R Z5467 u91 91) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2524 57),Z6970,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3618⟩,⟨⟨(R u7 Z720 7),(R Z4981 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5606,Z1720,Z1720⟩,⟨(R (R Z2714 u84 84) u120 120),Z7176,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),(R Z5270 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2021 71),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3201 126),Z7508,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4475 u100 100) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2344 u125 125),Z6886,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,(R Z7737 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z591 76),Z4668,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1564,(R Z5492 u91 91),Z1564,Z1564⟩,⟨(R Z2586 u54 54),Z7009,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3689⟩,⟨⟨Z768,(R (R Z5012 u106 106) u107 107),Z768,Z768⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5628 u117 117),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u56 Z2826 56),(R Z7251 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4295 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),Z5301,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2100 57),(R Z5794 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3257 127),(R Z7578 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4507 u100 100),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u57 Z1242 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2422 u63 63),Z6903,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3517,Z7822,Z3517,Z3517⟩⟩,⟨⟨Z646,(R Z4925 u100 100),Z646,Z646⟩,⟨Z1638,(R Z5526 u100 100),Z1638,Z1638⟩,⟨Z2634,Z7060,Z2634,Z2634⟩,Z3727⟩,⟨⟨(R u76 Z796 76),Z5049,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u40 Z1823 40),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z2941 57),Z7308,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4339 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5340 u90 90) u100 100),Z1108,Z1108⟩,⟨Z2212,Z5838,Z2212,Z2212⟩,⟨Z3326,Z7608,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z4559 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5446 u91 91) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6937,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3570⟩,⟨⟨Z689,(R (R Z4954 u91 91) u100 100),Z689,Z689⟩,⟨(R u1 Z1672 1),Z5579,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z7103,Z2669,Z2669⟩,Z3775⟩,⟨⟨(R u65 Z847 65),(R Z5215 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),(R (R Z5683 u100 100) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2965,Z7347,Z2965,Z2965⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5252 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5730,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7461,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z295,Z4415,Z295,Z295⟩,⟨(R u71 Z1158 71),(R Z5366 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6386,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3420,(R Z7693 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z573 76),Z4627,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1530 126),(R (R Z5474 u91 91) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩,⟨⟨(R u71 Z733 71),(R Z4991 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5611 u106 106),Z1729,Z1729⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7200,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4268 u90 90) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5277 u107 107),Z1023,Z1023⟩,⟨(R u40 Z2032 40),(R Z5763 u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u126 Z3205 126),Z7516,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4484 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5392 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u126 Z2377 126),Z6890,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3458,(R Z7751 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z609,Z4687,Z609,Z609⟩,⟨(R u127 Z1588 127),(R (R Z5499 u91 91) u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2607,Z7018,Z2607,Z2607⟩,Z3696⟩,⟨⟨(R Z779 u12 12),(R Z5021 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1776,Z5636,Z1776,Z1776⟩,⟨(R u127 Z2868 127),Z7265,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4305 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1076,Z1076⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5800 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7588 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4523,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5429 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2429,Z6918,Z2429,Z2429⟩,Z3524⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨Z1650,Z5535,Z1650,Z1650⟩,⟨Z2644,Z7070,Z2644,Z2644⟩,Z3737⟩,⟨⟨Z800,(R (R Z5198 u90 90) u106 106),Z800,Z800⟩,⟨(R u40 Z1835 40),(R (R Z5667 u100 100) u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7320,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4067⟩⟩,⟨⟨⟨Z262,(R Z4352 u91 91),Z262,Z262⟩,⟨Z1123,(R Z5345 u90 90),Z1123,Z1123⟩,⟨Z2245,(R Z5848 u117 117),Z2245,Z2245⟩,⟨Z3341,Z7619,Z3341,Z3341⟩⟩,⟨⟨Z440,(R Z4571 u106 106),Z440,Z440⟩,⟨Z1447,(R (R (R Z5450 u91 91) u100 100) u117 117),Z1447,Z1447⟩,⟨Z2487,Z6942,Z2487,Z2487⟩,Z3579⟩,⟨⟨Z700,(R Z4959 u91 91),Z700,Z700⟩,⟨(R u65 Z1689 65),(R (R Z5589 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7118 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),Z5228,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R (R Z5689 u100 100) u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7364,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4231,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z5258 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1992 7),Z5736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3117,(R Z7491 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z303 7),(R Z4431 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),(R (R Z5374 u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2322,Z6505,Z2322,Z2322⟩,⟨Z3427,Z7706,Z3427,Z3427⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z4643,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 Z1542 126),(R Z5481 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,Z6986,Z2560,Z2560⟩,Z3644⟩,⟨⟨(R u71 Z742 71),(R Z4995 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R Z5617 u107 107),Z1734,Z1734⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4276 u90 90) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5285,Z1044,Z1044⟩,⟨(R u56 (R u40 Z2046 40) 56),(R (R Z5770 u106 106) u117 117),(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u126 Z3209 126),Z7533,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4489 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R Z5398 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2390 126),Z6894,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R Z7756 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z621,Z4701,Z621,Z621⟩,⟨(R Z1600 u91 91),(R Z5512 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2612,Z7032,Z2612,Z2612⟩,Z3712⟩,⟨⟨(R Z783 u12 12),Z5029,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1790,(R (R Z5653 u100 100) u106 106),Z1790,Z1790⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7295,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R Z4319 u91 91),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100),(R (R (R u68 (R Z190 u67 67) 68) u84 84) u100 100)⟩,⟨Z1088,(R (R Z5319 u90 90) u91 91),Z1088,Z1088⟩,⟨(R Z2159 u46 46),(R Z5809 u107 107),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7593 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4535,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5434 u91 91) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u127 Z2441 127),(R Z6922 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3531⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨Z1655,(R Z5552 u107 107),Z1655,Z1655⟩,⟨Z2658,Z7075,Z2658,Z2658⟩,Z3750⟩,⟨⟨Z808,(R Z5203 u90 90),Z808,Z808⟩,⟨Z1888,(R (R Z5673 u100 100) u107 107),Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z7331,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z4375 u100 100),Z268,Z268⟩,⟨Z1127,(R Z5350 u90 90),Z1127,Z1127⟩,⟨Z2253,Z6038,Z2253,Z2253⟩,⟨Z3376,Z7630,Z3376,Z3376⟩⟩,⟨⟨Z459,(R Z4583 u106 106),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5456 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6951,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3595⟩,⟨⟨Z704,(R Z4967 u100 100),Z704,Z704⟩,⟨(R u65 Z1698 65),(R Z5593 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2678 56),(R Z7133 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3787⟩,⟨⟨(R u20 Z866 20),(R Z5237 u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1957,(R Z5696 u100 100),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7403,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5262,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1997 7),(R Z5748 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3121,(R Z7502 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z308 7),(R Z4455 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R (R Z5380 u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,Z6646,Z2334,Z2334⟩,⟨Z3443,Z7720,Z3443,Z3443⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),Z4656,(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1555,(R Z5486 u91 91),Z1555,Z1555⟩,⟨(R Z2581 u54 54),(R Z6997 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3661⟩,⟨⟨(R u71 Z749 71),(R Z5000 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z5623 u107 107),Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z7228 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4284 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1051,Z5292,Z1051,Z1051⟩,⟨(R u57 Z2086 57),(R (R Z5784 u106 106) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3244 127),Z7548,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4496 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5404 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2403,Z6899,Z2403,Z2403⟩,⟨Z3509,(R Z7766 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z632,(R Z4716 u117 117),Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5522 u100 100) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7055,Z2623,Z2623⟩,Z3718⟩,⟨⟨Z788,Z5037,Z788,Z788⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z5657 u100 100),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,⟨(R u57 Z2936 57),Z7300,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4331 u91 91) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5325 u90 90) u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,(R Z5824 u117 117),Z2196,Z2196⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),Z4547,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5441 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u40 Z2459 40),Z6926,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3564⟩,⟨⟨Z679,(R Z4946 u90 90),Z679,Z679⟩,⟨Z1659,Z5567,Z1659,Z1659⟩,⟨Z2665,Z7091,Z2665,Z2665⟩,Z3760⟩,⟨⟨(R u1 Z823 1),(R (R Z5210 u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R (R Z5678 u100 100) u107 107),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z7336,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨Z287,(R Z4387 u107 107),Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5355 u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2264 u12 12),Z6154,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3384,Z7639,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z467 76),(R Z4595 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1484,(R Z5462 u91 91),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z6959,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3614⟩,⟨⟨(R u7 Z713 7),(R Z4975 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5599 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7146,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3803⟩,⟨⟨(R u20 Z875 20),Z5241,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1971 u104 104),(R Z5709 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3033 57),Z7421,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27005 ok27005)
