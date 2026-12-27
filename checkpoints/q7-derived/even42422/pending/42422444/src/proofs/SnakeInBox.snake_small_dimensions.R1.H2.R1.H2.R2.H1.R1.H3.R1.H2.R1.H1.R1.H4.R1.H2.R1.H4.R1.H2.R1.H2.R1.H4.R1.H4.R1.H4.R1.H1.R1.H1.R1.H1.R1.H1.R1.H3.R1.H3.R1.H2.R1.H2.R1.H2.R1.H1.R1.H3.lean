import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s11137 : Store4 := (node (node (node (node (node (lf 286725) (lf 5436465227) (lf 1638472) (lf 286725)) (node (lf 1270064576834265106) (lf 15369789635) (lf 9150566955237920948296) (lf 1270064576834265106)) (node (lf 4228243495) (lf 2056439) (lf 134701583564842) (lf 4228243495)) (node (lf 12819325103) (lf 3162407) (lf 12819325103) (lf 12819325103))) (node (node (lf 9463472261) (lf 14698586323) (lf 100067101294636) (lf 9463472261)) (node (lf 15235063971) (lf 1892455) (lf 1130512368053829652) (lf 15235063971)) (node (lf 11879702701) (lf 7986798647) (lf 16845832272) (lf 11879702701)) (node (lf 13624729795) (lf 3547567) (lf 13624729795) (lf 13624729795))) (node (node (lf 9731940485) (lf 991321) (lf 116560715481146) (lf 9731940485)) (node (lf 100067236438178) (lf 15638241481) (lf 1130511268944838682) (lf 100067236438178)) (node (lf 169328146415636) (lf 1007675) (lf 138004279394384) (lf 169328146415636)) (node (lf 126457260597442) (lf 3391845) (lf 126457260597442) (lf 126457260597442))) (node (node (lf 5570256915) (lf 1810651) (lf 8412697176895033917484) (lf 5570256915)) (node (lf 26941055131661) (lf 2089167) (lf 1130496976098770982) (lf 26941055131661)) (node (lf 11585104751532957909034) (lf 3187075) (lf 1044953867785797712) (lf 11585104751532957909034)) (node (lf 1663051) (lf 3539321) (lf 1663051) (lf 1663051)))) (node (node (node (lf 548899) (lf 6375989323) (lf 1884262) (lf 548899)) (node (lf 14631256219) (lf 15772442787) (lf 9371999951612480929882) (lf 14631256219)) (node (lf 1450159) (lf 2056371) (lf 1130507971886301232) (lf 1450159)) (node (lf 1144019321196298414) (lf 3195179) (lf 1144019321196298414) (lf 1144019321196298414))) (node (node (lf 11074117765) (lf 48933972254741) (lf 119858310889516) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 15638257863) (lf 1130496975025029142) (lf 8338730055520019054755)) (node (lf 11879686289) (lf 17114783927) (lf 138001460625470) (lf 11879686289)) (node (lf 1613893) (lf 3260743) (lf 1613893) (lf 1613893))) (node (node (lf 18120032302) (lf 16644776136) (lf 128657088397396) (lf 18120032302)) (node (lf 58827831877675) (lf 13355992207901063921738) (lf 1130525562596212762) (lf 58827831877675)) (node (lf 34638307581975) (lf 2056379) (lf 8560181037701221892104) (lf 34638307581975)) (node (lf 57729796874311) (lf 3359083) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 12013756563) (lf 8523604059) (lf 9371999926323713490988) (lf 12013756563)) (node (lf 95119232770189) (lf 1900720) (lf 1103490771497566246) (lf 95119232770189)) (node (lf 105015911276715) (lf 3383707) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698537163) (lf 3391869) (lf 14698537163) (lf 14698537163)))) (node (node (node (lf 1335443) (lf 1695947) (lf 102266124582956) (lf 1335443)) (node (lf 172045) (lf 59930162274341) (lf 1103478674856214536) (lf 172045)) (node (lf 12819226791) (lf 9224480056518695862450) (lf 1103492971191943216) (lf 12819226791)) (node (lf 12752224440) (lf 3375413) (lf 12752224440) (lf 12752224440))) (node (node (lf 17716813828) (lf 9003002018649834406084) (lf 136350985551916) (lf 17716813828)) (node (lf 125355869642914) (lf 1908841) (lf 137998776270870) (lf 125355869642914)) (node (lf 3959873587) (lf 206716307161192) (lf 1130514570432561222) (lf 3959873587)) (node (lf 15369576645) (lf 3178833) (lf 15369576645) (lf 15369576645))) (node (node (lf 13825851536) (lf 12765696389844703002650) (lf 139653278580836) (lf 13825851536)) (node (lf 102816082665643) (lf 7315742765) (lf 1103478676735262756) (lf 102816082665643)) (node (lf 101717107859607) (lf 137455329837244) (lf 7969660049559096819724) (lf 101717107859607)) (node (lf 57729259986953) (lf 3359091) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 10000416900) (lf 17047478478) (lf 8634103147273783115830) (lf 10000416900)) (node (lf 846773498580123788) (lf 974899) (lf 137999850012710) (lf 846773498580123788)) (node (lf 9224227824150619963546) (lf 3162383) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 129207314768067) (lf 3539325) (lf 129207314768067) (lf 129207314768067)))) (node (node (node (lf 872488965) (lf 1728595) (lf 125358553464916) (lf 872488965)) (node (lf 2886000675) (lf 1099005867797004484) (lf 1130512367516958732) (lf 2886000675)) (node (lf 167129056133164) (lf 8523817079) (lf 1130525564072607792) (lf 167129056133164)) (node (lf 13356277955) (lf 3522869) (lf 13356277955) (lf 13356277955))) (node (node (lf 9664798852) (lf 6376071239) (lf 126456051843126) (lf 9664798852)) (node (lf 1324087980348203042) (lf 128108608659657) (lf 1130496975293464602) (lf 1324087980348203042)) (node (lf 12550824099) (lf 2056315) (lf 138002265931850) (lf 12550824099)) (node (lf 8412670170696942895236) (lf 3539285) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 1204243) (lf 9224371956933029675210) (lf 8633895976193365557292) (lf 1204243)) (node (lf 1053944579064430763) (lf 1925327) (lf 134701180911652) (lf 1053944579064430763)) (node (lf 9076653868811560468630) (lf 17114783967) (lf 8191093040436098662420) (lf 9076653868811560468630)) (node (lf 57730333745161) (lf 3375481) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 152835740327954) (lf 7181475939) (lf 8486484160886587736122) (lf 152835740327954)) (node (lf 3288719399) (lf 679987) (lf 138001058709546) (lf 3288719399)) (node (lf 1548461) (lf 3326223) (lf 1548461) (lf 1548461)) (node (lf 13557596300) (lf 3441023) (lf 13557596300) (lf 13557596300))))) (node (node (node (node (lf 548869) (lf 5436465223) (lf 1736788) (lf 548869)) (node (lf 120409073868947) (lf 15369789603) (lf 9371927884122838220872) (lf 120409073868947)) (node (lf 11879702699) (lf 2023651) (lf 138000118448170) (lf 11879702699)) (node (lf 17114325179) (lf 3211559) (lf 17114325179) (lf 17114325179))) (node (node (lf 11074084997) (lf 14295916739) (lf 102266124582956) (lf 11074084997)) (node (lf 11476983971) (lf 57731273252903) (lf 1130514567077117972) (lf 11476983971)) (node (lf 1450159) (lf 17114800375) (lf 138003608961118) (lf 1450159)) (node (lf 15235342531) (lf 3162439) (lf 15235342531) (lf 15235342531))) (node (node (lf 11611021453) (lf 8120901717) (lf 119859250413626) (lf 11611021453)) (node (lf 126455515504802) (lf 136904835899593) (lf 1130512368456482842) (lf 126455515504802)) (node (lf 20669825044) (lf 2089211) (lf 1130531064717836382) (lf 20669825044)) (node (lf 126457663250626) (lf 3424613) (lf 126457663250626) (lf 126457663250626))) (node (node (lf 10134659219) (lf 1810645) (lf 8634058105779951190060) (lf 10134659219)) (node (lf 59926672416811) (lf 2089135) (lf 1103478676869480486) (lf 59926672416811)) (node (lf 11585104751532957909018) (lf 3252619) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 58829979607107) (lf 3187075) (lf 58829979607107) (lf 58829979607107)))) (node (node (node (lf 1204357) (lf 6375989319) (lf 1917034) (lf 1204357)) (node (lf 119859250946194) (lf 1876069) (lf 9371999957110039068772) (lf 119859250946194)) (node (lf 11745452199) (lf 1859795) (lf 1103489672657010736) (lf 11745452199)) (node (lf 12819308721) (lf 3375405) (lf 12819308721) (lf 12819308721))) (node (node (lf 13221601413) (lf 1531272257522516036) (lf 125355869110316) (lf 13221601413)) (node (lf 1351717) (lf 15638257831) (lf 1130500273559961622) (lf 1351717)) (node (lf 1450129) (lf 16577781943) (lf 1130525565012131902) (lf 1450129)) (node (lf 14295802051) (lf 3293511) (lf 14295802051) (lf 14295802051))) (node (node (lf 1433745) (lf 52232909840411) (lf 128657491050586) (lf 1433745)) (node (lf 10994520702001000833058) (lf 15772442795) (lf 1130531060154433562) (lf 10994520702001000833058)) (node (lf 65425170161703) (lf 25502367852) (lf 972852292208951304) (lf 65425170161703)) (node (lf 44535120453641) (lf 3457387) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 14161240211) (lf 1040479) (lf 8043735279319965663286) (lf 14161240211)) (node (lf 97318390243469) (lf 1007735) (lf 1130512369261789222) (lf 97318390243469)) (node (lf 105015911211163) (lf 3178761) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698504387) (lf 3416479) (lf 14698504387) (lf 14698504387)))) (node (node (node (lf 1597587) (lf 1695943) (lf 139649520484396) (lf 1597587)) (node (lf 1335331) (lf 13134568226422340206660) (lf 1130522262853320712) (lf 1335331)) (node (lf 1433767) (lf 2040053) (lf 1130514568956166192) (lf 1433767)) (node (lf 12752224432) (lf 3391797) (lf 12752224432) (lf 12752224432))) (node (node (lf 145140366778372) (lf 9003002018649834406036) (lf 139649520484396) (lf 145140366778372)) (node (lf 125355399856260) (lf 66527500755045) (lf 1130525562327777302) (lf 125355399856260)) (node (lf 12550856883) (lf 206716307161176) (lf 138001997496390) (lf 12550856883)) (node (lf 125908377215173) (lf 3375445) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 9731940489) (lf 122610245066955) (lf 139653412798566) (lf 9731940489)) (node (lf 102815948431523) (lf 7315693613) (lf 1130507971080994852) (lf 102815948431523)) (node (lf 105015642742935) (lf 1720444884832141406) (lf 7969687071156861091852) (lf 105015642742935)) (node (lf 57730333810761) (lf 3391859) (lf 57730333810761) (lf 57730333810761))) (node (node (lf 14228299922) (lf 139652943790286) (lf 9150611981338590085174) (lf 14228299922)) (node (lf 846773498580074636) (lf 1007715) (lf 1130525563401519142) (lf 846773498580074636)) (node (lf 9224218816401005428890) (lf 3211535) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1053962173398212802) (lf 3359103) (lf 1053962173398212802) (lf 1053962173398212802)))) (node (node (node (lf 1409359877) (lf 696403) (lf 128657088397396) (lf 1409359877)) (node (lf 11208532131) (lf 1099005867797004452) (lf 137998105182220) (lf 11208532131)) (node (lf 167129056133164) (lf 8121147447) (lf 1130531061630828592) (lf 167129056133164)) (node (lf 13624713411) (lf 3359035) (lf 13624713411) (lf 13624713411))) (node (node (lf 13422895236) (lf 6375923735) (lf 128655075131446) (lf 13422895236)) (node (lf 1324114368627269666) (lf 16712016103) (lf 1130500273828397082) (lf 1324114368627269666)) (node (lf 12550824083) (lf 1040507) (lf 1130525565817438282) (lf 12550824083)) (node (lf 1630279) (lf 3359067) (lf 1630279) (lf 1630279))) (node (node (lf 1812111379) (lf 9224371956933029675162) (lf 9371765739143089799212) (lf 1812111379)) (node (lf 1053944579064422562) (lf 1925295) (lf 137999715794980) (lf 1053944579064422562)) (node (lf 16711622839) (lf 17114783935) (lf 972886377069412422) (lf 16711622839)) (node (lf 128106595147973) (lf 3408249) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 1237138) (lf 7181492323) (lf 8634058113476532584506) (lf 1237138)) (node (lf 4228259887) (lf 13651140118577370775602) (lf 1130507971483648042) (lf 4228259887)) (node (lf 1564735) (lf 3227927) (lf 1564735) (lf 1564735)) (node (lf 14765605004) (lf 1409068) (lf 14765605004) (lf 14765605004))))) (node (node (node (node (lf 286739) (lf 6376005711) (lf 1785946) (lf 286739)) (node (lf 12483518610) (lf 15504007331) (lf 9371927890719907987540) (lf 12483518610)) (node (lf 11879702695) (lf 2023603) (lf 1130525563669954602) (lf 11879702695)) (node (lf 17114325175) (lf 3227943) (lf 17114325175) (lf 17114325175))) (node (node (lf 13221568645) (lf 14698569923) (lf 109962706092076) (lf 13221568645)) (node (lf 12013887651) (lf 13208400238713586335814) (lf 137998642053140) (lf 12013887651)) (node (lf 11879686289) (lf 16712130791) (lf 1130512370872401982) (lf 11879686289)) (node (lf 14161633475) (lf 3211591) (lf 14161633475) (lf 14161633475))) (node (node (lf 11610988677) (lf 136903762026697) (lf 139651399532616) (lf 11610988677)) (node (lf 126456052433063) (lf 59930564976683) (lf 1130514567479771162) (lf 126456052433063)) (node (lf 1499191) (lf 2056427) (lf 891787498379329544) (lf 1499191)) (node (lf 40136939708425) (lf 3457381) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 10403094675) (lf 1826911) (lf 9150611975841031946284) (lf 10403094675)) (node (lf 11068532859376786243596) (lf 1144042963649282222) (lf 1130500274633703462) (lf 11068532859376786243596)) (node (lf 11585104749883086422042) (lf 3318163) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1486237360290619458) (lf 3219847) (lf 1486237360290619458) (lf 1486237360290619458)))) (node (node (node (lf 1335429) (lf 13893198023) (lf 2031736) (lf 1335429)) (node (lf 221205) (lf 59930162520101) (lf 1103472077786349576) (lf 221205)) (node (lf 12819226795) (lf 1859763) (lf 1103490772168654896) (lf 12819226795)) (node (lf 12685090993) (lf 3178801) (lf 12685090993) (lf 12685090993))) (node (node (lf 11074183301) (lf 1531272257522515988) (lf 126455380754476) (lf 11074183301)) (node (lf 6778363941) (lf 15503777959) (lf 1130512368188047382) (lf 6778363941)) (node (lf 450611) (lf 2039929) (lf 1130531062570352702) (lf 450611)) (node (lf 15369543875) (lf 3342663) (lf 15369543875) (lf 15369543875))) (node (node (lf 1695889) (lf 50033349713947) (lf 128658162139236) (lf 1695889)) (node (lf 10994736874783114616866) (lf 1126029114627145898) (lf 1103473179177041956) (lf 10994736874783114616866)) (node (lf 105015777091751) (lf 2056413) (lf 1044909887320621064) (lf 105015777091751)) (node (lf 57730333745223) (lf 3285391) (lf 57730333745223) (lf 57730333745223))) (node (node (lf 1220629) (lf 8523604059) (lf 9371900852629469298742) (lf 1220629)) (node (lf 103915460010125) (lf 974947) (lf 1130514568285077542) (lf 103915460010125)) (node (lf 9224227824150620029098) (lf 3227913) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772246211) (lf 3441021) (lf 15772246211) (lf 15772246211)))) (node (node (node (lf 1597603) (lf 1827023) (lf 128655343566906) (lf 1597603)) (node (lf 2617548835) (lf 13134568226422340206628) (lf 1130496974353940492) (lf 2617548835)) (node (lf 1564847) (lf 2007269) (lf 134701986218032) (lf 1564847)) (node (lf 1597507) (lf 3424565) (lf 1597507) (lf 1597507))) (node (node (lf 145140366778372) (lf 9003002017000365523092) (lf 116560447045686) (lf 145140366778372)) (node (lf 1026915284114751620) (lf 66527500755017) (lf 1130531059885998102) (lf 1026915284114751620)) (node (lf 12282388643) (lf 206716307046488) (lf 1130525565549002822) (lf 12282388643)) (node (lf 15369674949) (lf 3391829) (lf 15369674949) (lf 15369674949))) (node (node (lf 11879456909) (lf 122610245066907) (lf 139653681234026) (lf 11879456909)) (node (lf 129205167038635) (lf 1925351) (lf 1103490771363348516) (lf 129205167038635)) (node (lf 9076653869361651925142) (lf 1720444884832141374) (lf 7969687075554907602964) (lf 9076653869361651925142)) (node (lf 48933703852041) (lf 3424627) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 116558232961156) (lf 778321) (lf 9371999931821271629878) (lf 116558232961156)) (node (lf 1433647) (lf 1007667) (lf 1103478677137915946) (lf 1433647)) (node (lf 1548475) (lf 3244303) (lf 1548475) (lf 1548475)) (node (lf 14832722061) (lf 3383707) (lf 14832722061) (lf 14832722061)))) (node (node (node (lf 2483101701) (lf 6107603027) (lf 128657491050586) (lf 2483101701)) (node (lf 11476967587) (lf 1099004218327990436) (lf 738671711003901972) (lf 11476967587)) (node (lf 20401496110) (lf 8523800679) (lf 138001461477438) (lf 20401496110)) (node (lf 14161584323) (lf 3391803) (lf 14161584323) (lf 14161584323))) (node (node (lf 1155085) (lf 1777753) (lf 136351656640566) (lf 1155085)) (node (lf 1324114369164197927) (lf 15638257865) (lf 138001058578458) (lf 1324114369164197927)) (node (lf 20669939748) (lf 1007723) (lf 1130531063375659082) (lf 20669939748)) (node (lf 12027736546106405347394) (lf 3391835) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 1812127763) (lf 9224362949183415074970) (lf 8633913990591875072044) (lf 1812127763)) (node (lf 1417261) (lf 2089191) (lf 1130525563267301412) (lf 1417261)) (node (lf 16644513974) (lf 17114587327) (lf 1044943972181082182) (lf 16644513974)) (node (lf 1044953874296258756) (lf 3424633) (lf 1044953874296258756) (lf 1044953874296258756))) (node (node (lf 1269787) (lf 15504023779) (lf 9371927876426256826426) (lf 1269787)) (node (lf 3154468903) (lf 2007251) (lf 1130512369530224682) (lf 3154468903)) (node (lf 69823216705591) (lf 3277079) (lf 69823216705591) (lf 69823216705591)) (node (lf 14765555852) (lf 1490998) (lf 14765555852) (lf 14765555852))))) (node (node (node (node (lf 548883) (lf 5302214727) (lf 1867876) (lf 548883)) (node (lf 14631002258) (lf 15772442819) (lf 8634103167064992415834) (lf 14631002258)) (node (lf 12819243183) (lf 2056419) (lf 138001058758704) (lf 12819243183)) (node (lf 140200551866551) (lf 3309863) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10000375941) (lf 14698569875) (lf 116559775957036) (lf 10000375941)) (node (lf 15235113123) (lf 16577798375) (lf 1130494776001740822) (lf 15235113123)) (node (lf 1450157) (lf 16712130743) (lf 1130514569895690302) (lf 1450157)) (node (lf 15235375299) (lf 3227975) (lf 15235375299) (lf 15235375299))) (node (node (lf 94567664820356) (lf 14564360392) (lf 125358553464916) (lf 94567664820356)) (node (lf 1400875) (lf 58830516477995) (lf 137999044706330) (lf 1400875)) (node (lf 34638307680295) (lf 2056411) (lf 7969885227341442498568) (lf 34638307680295)) (node (lf 48933703852103) (lf 3408231) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 10403111059) (lf 778331) (lf 8634112148975479734316) (lf 10403111059)) (node (lf 97318390292621) (lf 1908913) (lf 1130507971215212582) (lf 97318390292621)) (node (lf 103916399648923) (lf 3350935) (lf 103916399648923) (lf 103916399648923)) (node (lf 12175328519692063694914) (lf 3375485) (lf 12175328519692063694914) (lf 12175328519692063694914)))) (node (node (node (lf 1597573) (lf 14966972619) (lf 2080894) (lf 1597573)) (node (lf 221197) (lf 59930430971941) (lf 1103473177297993736) (lf 221197)) (node (lf 1433771) (lf 1728691) (lf 1130512369932877872) (lf 1433771)) (node (lf 104466222612656) (lf 3244337) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 13221798021) (lf 1531270608053633044) (lf 128654404042796) (lf 13221798021)) (node (lf 94569074278532) (lf 9076843046387410583718) (lf 1130514567211335702) (lf 94569074278532)) (node (lf 483379) (lf 1693419988264484952) (lf 1130525565414785092) (lf 483379)) (node (lf 14295834821) (lf 3195211) (lf 14295834821) (lf 14295834821))) (node (node (lf 1695919) (lf 12765696389844703002698) (lf 136354743648356) (lf 1695919)) (node (lf 10994736881380318601250) (lf 7315742821) (lf 1130494776941264932) (lf 10994736881380318601250)) (node (lf 105015777091735) (lf 2007229) (lf 8560262102494514708488) (lf 105015777091735)) (node (lf 48933166964745) (lf 3482023) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 696341) (lf 139652943790286) (lf 8486529194683838267446) (lf 696341)) (node (lf 846773498580123812) (lf 974931) (lf 134701315129382) (lf 846773498580123812)) (node (lf 9224227824150620029082) (lf 3178765) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772377291) (lf 3473789) (lf 15772377291) (lf 15772377291)))) (node (node (node (lf 106663500726404) (lf 184723389923400) (lf 139650460008506) (lf 106663500726404)) (node (lf 2885984291) (lf 13134568224772871192612) (lf 1130507969470382092) (lf 2885984291)) (node (lf 1450033) (lf 2007253) (lf 138000521101360) (lf 1450033)) (node (lf 5033746499) (lf 3473717) (lf 5033746499) (lf 5033746499))) (node (node (lf 17717329929) (lf 9003002018649834291348) (lf 125356540198966) (lf 17717329929)) (node (lf 125355869642884) (lf 15638257893) (lf 1130494776270176282) (lf 125355869642884)) (node (lf 12282388627) (lf 1121531563521933528) (lf 134703731048522) (lf 12282388627)) (node (lf 15369543813) (lf 3424597) (lf 15369543813) (lf 15369543813))) (node (node (lf 11879456905) (lf 122610245001371) (lf 8412535047308448284716) (lf 11879456905)) (node (lf 1053937981860438178) (lf 2089195) (lf 1130514568150859812) (lf 1053937981860438178)) (node (lf 9076626847213796245654) (lf 14093884496544902398014) (lf 7305649324896429572116) (lf 9076626847213796245654)) (node (lf 57729796874249) (lf 3252619) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 14228299908) (lf 6913040483) (lf 9371900854828492554298) (lf 14228299908)) (node (lf 3288719403) (lf 811059) (lf 1130500274902138922) (lf 3288719403)) (node (lf 12685107373) (lf 3293455) (lf 12685107373) (lf 12685107373)) (node (lf 14765605060) (lf 3408255) (lf 14765605060) (lf 14765605060)))) (node (node (node (lf 4630585349) (lf 745555) (lf 139652607492186) (lf 4630585349)) (node (lf 12013838499) (lf 1099005867796758692) (lf 1130496974890811412) (lf 12013838499)) (node (lf 20401496108) (lf 8523800631) (lf 138001998348358) (lf 20401496108)) (node (lf 15235326147) (lf 3440955) (lf 15235326147) (lf 15235326147))) (node (node (lf 147337511018500) (lf 729173) (lf 139650191573046) (lf 147337511018500)) (node (lf 127005875298467) (lf 16712016101) (lf 1130507970409906202) (lf 127005875298467)) (node (lf 20669939732) (lf 1007707) (lf 138003608223824) (lf 20669939732)) (node (lf 113263121064130) (lf 3375461) (lf 113263121064130) (lf 113263121064130))) (node (node (lf 3422773267) (lf 14832853205) (lf 8634031084182186917932) (lf 3422773267)) (node (lf 26941055131685) (lf 1892559) (lf 1103475378334548006) (lf 26941055131685)) (node (lf 34638576050203) (lf 1148555360443547838) (lf 8560262136579375169606) (lf 34638576050203)) (node (lf 1044945627757707400) (lf 3449251) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 6107389979) (lf 15772459235) (lf 9371999934020294885434) (lf 6107389979)) (node (lf 4228243499) (lf 2007219) (lf 1130514568553513002) (lf 4228243499)) (node (lf 12819325111) (lf 3195163) (lf 12819325111) (lf 12819325111)) (node (lf 1695823) (lf 1523770) (lf 1695823) (lf 1695823))))))
set_option maxRecDepth 524288 in
private def p11137 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdc41b983e307ca0dbc1bf8389075e079400181e309fa039c06c849901ba00fa031c1bb0756018c2738203019e08442938197074a165c1518368874b0e941a6c3e5075e0792031c21104060d34031804901fe040427080e703f5018e1088203019e0dcc1ba83e507ae0dfc1d38007079a0b9c03184a7896a0a8c279823b094d12d62a1823b0969018e03d804f068a0d24008805900c6036c040815f0b9d001e0678007032e02040af84d6817b0d0c1a28349022a0624172814505d20a8415882a90a3602f42754195832a065c29c8535868e0d140f943ab860e0c041a183450755137608984dc855b044c156452f86860d142e244dd8b360b921d5c10905ca0b9c157437d8406140a067c103019d0d8e1b18531040214ca1b1c207040614e2126c0fb02021392125c343068a043c17282a905d1040e1a383430b01039e08180e6842f062c290414780920dc41f183b101eb072c10b40cf868e0d1413380cf034208440f98535032a066c297801f038a14fc101814701ea162a0a3c20306860d1417282a1042e15ac1e640e3840e0d8a067c2670a76093403f83390a7e080412580f50212044c08a810f0a3213cc2958505013201241b9837507ca0f5c1c483850b1e033c2c980e3058e051a125c2670a7614fc100837d075614141a1834505ca0a84133853b04020d2426e852b0312092c2cb8535055a13cc07e85a08b2f08040cb83cc89bb0d0c1a282e50542080407f804906e60dd41f283d706fe0e241d3838503c60f3429a82ad0b4e13ca1e6c1cb03790eae1a282670692028c06c84f301ba014409485970a310df6133853b0a7e084c29a84dd0a560eac1be8504875304742c9437d8396099c29d837d01ee14640c5852286fb08042bf424b828a14ec10083a707520f5c1e6837506fa012407e84f302a6017412543ab86860d240c4814501460eac27944dd84ce084c29a81cb0402137428280ff0aff01242bf837089bb0d141a480a301b613cc04e8101006613722e3c047005607da1d5c53f0402171c28280fd0755171e29f820103c20d341d685c70a31175e1a48345021e036c00a83470bab08440f945d385420dda26bc345069213fc29c80a3021e036c0e584ed013a040426b80338092007401945d18146140a257c2ad0a65092e259824b095d173e046849e8b9b08ec25742ad86860d1415641e381fe057c00380090102078c067436383a20d8a2e5c5c301f613ea2d0c09906ed167e1a383450412082c2cf4591841214e22bcc2e70a81146e28d82a90a1d132e17384ca86d30b9c296414b8b4214ea0a3c14b028e0da21bbc377017502f608e80bc892f037c24b859109a504762bc811c8b8b01241ba83d7070a171405d45c987d60f4e1e982fa8b8f039c0fd45c585420b922e1c0ff01ee1422156c2ad05c9170608482e481cf0d141a480e701b116fe04e80ae8b7b13dc0af850880bb017403c45bb843e099c12840a3868a0d24051439d87d60e722dcc12f0b05042e016807081d7015407585908147028c08580da8b6f01bc20d40c1820a03022dac3310b670d2c1ed83eb07d1162e02480338b1600ca2d8c31906610ef61f583bc87bb0f7c1ee45af816e12f21dac3eb076916b6097813e8b57062c25e459d825e04f22b9c13102fa058a1f9c3f507e615ca2cdc2ab05d1166607b80f909c1160610a826e829f141411d84fc80a70d0c1a4814f0311008602980208af70d0c1a2859d05c90d9e08a80f906860d142cb81ff05ca0a841b34569868e0d1427f81a109f90eb60868349068a036406e8596875701241bcc3790b250e6e1fa839a870f16041984031803600c21c1c1450b250da617d834b0ad20f421abc36906ad0e061b48572819b02642d380cd07060f941c443798b360e121b3c57b0b4d0086010804686cb0eb4024836706f10d861c0838706c20d941b583ab0b310d8e024837106ea0d841b1836b074e16662cc80348b5301240de837507ae0e9a2c6c58d0239169e04c80ba8b4b0d1c1a182728b47004406d40b986920d1405c8593012613dc08680da8b43068429a459f89860684262459d83fe163a2cdc3d706e9166600181bc8b17162c1b5459781f2163a08cc1190af202e21d1c3e307451646014804681630d241a280b086ef0e1c024836506ed02de1a483470b2102c608680d8801b02c400680b68b2b0d241a380888b27026405c459180ce022a2c7c1190b1b01241c6858b87c60dc2013c027008d16260cc81c086d30fcc1b483e787ce0d2a2c3c349068e022a1aac31906a9161618b81af04c608c22b9c3190ae5160e09f858187b60e4e1f583928aff0d841d882168a8b0c4c2a2457d863e0d5a2b9c33b06ad152e09f8395869615cc1ca454784c20d421eac3d505f50ede1ef83b687670ecc1ddc3f50775151615d833681af0d240b781710272035a14cc3df0729048e095812300a1083605381cd821e035a02bc315053100e602b8038834308340d081f2839307342a581c90a8d07360e3854d039a15122bdc11b0af30e041f1838c82e70d240bb81728aef0d240b945498686074e0bc8350838f074c0e385488aeb0d2c1e1857387be0fb22b8c09f01420c422b7c20f03e515b610a80508ad70e8c1f183b08ad30fd41f3456786620a541ed83c187d60f021aac33106aa0f642b2c3f507e501ae03580868ac70cfc133821f049d) (ReplayFast.packedGroup 6 0x142a080e30a71006e1a48347000e0064045806503fe0934024837107c60dac00d80310949006e0ff8007049a051a00cc003042607fc25d84c7098603ec0a34005839607fc00284a30036162a003c003008e048c0018007003a0062003c003042607fc08483470692001c26180ff016e022c02484ad00b20dd41eb837b00f200dc0a484ea803b000c10a8211005a014c051821503fe04241a3834900b602dc045801101860a8400280ff0039016e02980a3000607fc25c80ff028d014e0018215042200b410a81ff02120d1c1a2834900a602dc045801101b6016c07f810109c1016e00282e7094d014e00181ff096e040400282a30995011e2ca84be807f0ab42ca84c2806f000c1a38349098602dc04584ad0022016403c8145018100b6262853b016e1732013c3a306d5006626381e3016e08ec258400780060d1c1a28349098613f42d1808a800b0d942cb40038006001c002802700320d140ff80cf068e0d2428b803309e20d9c22180c90895006600c8516804f009c0028003005a0df42b4820902061412016c1ff0bae092c1b140198a0604340164005800a001c0018343069204540c4801909e2054c01984b1032a08ec0f14019803200dc07b8343000a0d2408a8189028a0ea201bc005022a0064003802d86860d240c48145068a140c05180b101b613c406e809301f20462002c0070032000c01b80a30b9601241b983e507120dfc2e88529000e000c067815f0102001402d80cb01ba038406f84a50936136c019802d009a011a01bc037004f001c06783470692009c29440378032001c1a2834909e2140c2948101021e036406e858e8033001c0018516800f052c003800306860d2400c8115031200dc019814d007d00de001803700a602f42cc80f9049613aa029c343069204540c48145042613ac07c83ad00920de427e40378a1e084c12582ad017a018c27b4019800e000c0678019006e028c01985cb0422084c298852500ba13f201bc007003200dc0018343068a014c29284e7049603e427d80990ba60b94025858f01ba038424b4053800e006407d858c806f084c27585250202163200cc003019e0d1c19c8343068a0d24284850f0342084c1258513055a13dc2de84e5049a026423d847d0ba60124163847906e60ba418e83e505620a941bf83c701020fac030805f07a5001e00381cb0006033c1a3833906860d1400c817b022a0b9417482bd05760ac42418355090100660018007003200ce1a1834509b900660e580030032170c024837107c60dac01b401980060064019824d01f2139a019c58d0033000c28484f70bae0412003c211042a001c051804f00060d0c1a48019031205340a9801d00a603dc0194053800600cc29180530b9900ce28c823b095500760dd814f095100660e580030032084400380a30006033c27d84f709fe03ec0624007842a013c00183430692001c0c48145003a13cc28c80f900920de405c401d8006007406380330b32018e07e84e4806700741a1804f0692001c0c481450422000c024837507ae0e1401980530b2613b2029c04906ea0f5c1d3837307ca0ebc06781970b2e079c150857b0192018a019c04f0a0e08ec02984aa803b0d2402780070396000c1a2803301b60364008809d01ba02e408d80f9099e007401a836d07ae0e3c08f411b800608ec03d84aa81730d1402783490066036406e804906ea0f5c1c2858f0686013c1a48189028a02e4272403389ee138407c858c804f057c22140078422013c0e58003068a0d24013800701b6027408284e70a12134c07c8032820b000c067824d09ae031602481970189009e0e580030033170c2bf4007809a000c27b84fb01f601241b883e306d60e3401a811b0032006c06e8495004e127a001c003020a001c0ff814b095e052c0ff820b068e0d0c137853e800f05440038003020a12bc0cac2130a6505460038217000e000c08280a302a20d0c1a282e505ce140c1508529032a150407f81d10b51078e10a853e82a3001c00180a3019e084429c85290a06065c07f8049018b0d341b94007800e048a01fc2130a3d001e003818b042a00fa031c34706860d241bb40078006028c06782110426001c29284fd0a6203fc02ec04906e60f941bf8389075e018a003c007042a000c051852309f21474067834706860d241d240078422085400180a3000e012413a852b01fe1412003c003020a0dd41eb837b000e0a84062814502a209d402e84b2800f0dd41eb83a706e60f941bf8597079a001c293414b83fe080c2d2814a8007048c001818b0a420854001818b007f09d42914003800614a40018347068600fc0ff827303fe0d1c1a283ab0342164429f403f800600fc084836909e2140c08080990a5d018e0f181e4807f000c10882130a7213c42998197020201241ba83d7074e00fc0de81d10af100fe15185788007000c1a3834304e60854001c0630006052c01f84e702120b9c1b4852d09f6075c07e857e82970d1c1a282050402052a01fc003019e0d1c1a1834506920eac08482e503420b9c1508369007e0dbc27984e1074b057c1bbc26b08f90dbe067810100920dcc1f283af0afe075c0f2853c807f00fc13a84f286d30d141a480d901cf04a4028403f801204041bb400380c6000c10985248007018c06781ff009e0d141a48211042614c427581010092)) (q (ReplayFast.packedGroup 6 0x116413b832100c900761308081003a098402981e1084e111c22482d1015a09e40f1803c821304fc22340e582120ba2051c5c105d10076130801d01030c540f3403d84f20b3c0ca829503520ac40fe82e9007a045c06c815f01c90076029801d00de113421780ad05a600340a180b1012601cc24e401d80a607840e9813f04b60cf4037826103c207d4168807901020a641db80a3038a11cc0e4801d08dd096e0f4817502fe048c0c94251815a08ce096813c845f08cc04941f5869211940ba811880730054007803883af0bf41a8416d82da024a0d3c175026605fc02f4039834e066c01c41d3848601bc0cf81d6803b007411e8250830f09f415b8060829f061c194805c81db053c117405380a6074c07641d583aa01720b9c2cf011503b60bb8349024e03bc078821103ea03b40f982ff0026021c0b941d380a6074a100c33d04f20b3c2ba829483a709840f481770692074c09282ff003e06060c08050827f0cf413c82cf0401043e0bc8118818301fc06040db80de01da068c06d027d014e02980d10422043c06d801503e5095612d83f880cb04b403281c4845706c40e341d7866605a61ed8393076a094203bc563076601da094c33b045503de045807907b60a640eb833081a3084406840e181ee0382068c0e704de014c0f981a7034a034418a825502520c141ad820482530d2409440d181a6014c0f9800f01660342094c31102d20172068c17701e60344094426f80a607cc00980868253010c028405384c204a402982fd04c20d1c0e9425d858206c40ef425b87ba16c212cc2f7027d08ae04583db0b6104a6094822b0096036c008808484ab0ba408782b705c908ae0f4822a8253096413081e903d605dc04180d304aa005c0fe802f025203ca12cc1e9008608aa12ac0d100a109460a7822c849f0cec18c8146849b16cc19a424b8482051a0cac2cf0329019e033807a841b0b2c106423f842a08ae0878050841308fc11541d5860a007a0e7c011001602ca000c001041103de0e780f681c3073c2a680e10a9d073e0e781d48443088402941038622040c142801683830aa40e0423b81aa03ba0c5c18b05d1024612b8086807302bc01c408d812202342a9423784c207ea11ac057061600c2119c0b1028507462c18330839f073c0e581d10ac1065e0cb85b083b30c8c02d41d785e204fa0eac1d903aa075c2af41d98ab607642ae42318632032a013c393027900262dc8334800300240008026813b027409e4217868e151a105c18302ea064a104c361017502a6185830f015108160bb805e8403020405180d8831b05d40c641ff80de10620f3c34902ea0d420cfc2ef05e2067a0f2c329030a01720e3c27d038d078e1df809901b1072613d80d8838f0ae402b409d813a0e5a0e2c12d027d06f61ca859c83770c541a841b987b60e4c2ce419f845a04fc05883b8833b020404e8292832f0fcc1ec419584f20a5a086c10d00a104960928179008603c20c6c17f0266007a03bc21b047e08b2039c077001601ca0c4c30b00ad05c6110858482df0afc02d416d825a02c409e405984be088402c4165844200c20b1c34506a10586160805682bf02641c54153836a00e20a8c39f053216b20a7c2f9027d053613081ef008d052e18c833307b21594065412186320cca073c12101cd052606a801e818304bc06041478b660cca024c00b015d00d61308048804f06f4013803480d70954035401b8512006a0a2c18d06a1047e13f805682370b640284115822a15b2076c0ed06a104661898350820f098c1a8406580ca0e42082c19903b606e2081c19f033a0c42080c33b06ad03fe19d838081f70cec1aa40f785620722066c0fd019903d61a0857281c70cec2be40e183aa071a06cc33d0591033e19f824e81970cec1a940c986820582062c33f04a103061a08164817b0d040b140b987be0f5205bc3df0785022e1f5808a81630e841cc40a3879e0f2a04ec3cf078901961fa806481330fd41e4409387e20d2a045c3e9069502061f7834a80f30fb41a5406587a20bea031c33f0b75018618a829a80bf0d240b7405d86860d7a02dc313066d016618b823280a70d1c12d404f868a0b32024c34704b9011e1a38258807f0c5414f4039862a0a7201bc317046d00ce18b823080630c5c11a402d869205c200fc34902d9007619285448007000c249401b850e005a00cc17901dd001e0268272800b008c01c40038b2a001400e85950036001c00184b7097603e400c401b8b2a001400d801d86860d240888189029a000c25e401b803616540028003096e03e42d584ba8037165400380030976131425b801b0402131a00dc003000a0d0c1a48049075a0dd425c83d7022a0e141c18188800f0014001830906020d0c1a481070312062c2d78156800b000c0238007000a006c10880328037001c002824d00330d141a381a10006084429a80130336161c26084c3003e071401a836b07c60dc40248203098d00160018005003200fc00380050b2a09341a3834304e6000c25d84c90b3e163200cc5950006131400380030976000c10380fb00920dc41f183b101ea131a002c007068e0d141a4804f03fe084c00c808b0022019406d801d000a1284024837107c60dac0184005800e0d240278345068e0064045801101b60074032801b01860a841558004803b170c2e584f6800b) (q (ReplayFast.packedGroup 6 0x7c400d408f84c6058a046c1ed009d016602c823902c9021619883db07ba0f0408d407b8ade0052011c2c1004500e60bb80388063088c018406782b6019a039c341037900fe10f826d0355008e0d9803e803b026c03982b1003a008c17080c50362076c17480eb05020702011c023042901ce120802300f6007415882e90146048c108807280f709ac0a54073818a06c407581f880c3090c236405180a2115c167845880a30b441698470804b05d40804023803a08ac011802503ca10aa012c2d105a61132011c02500a20c6c16e8023049501460018420804b007415882dd004601ec11e802500a201dc09681ff0a950146028807300c100960d7819502e2009203dc003049e051c18d843e80e7000c05b843680470cec0114061800610d2028c00308750076028801c809b04b4047403b836a00fa019c04303f5000e00182b1026e0392012c1a103b9008e19e84548007000c12d82b103b60c0c183830b0362047c062822b062a072405180230426097200ec401056a1022001c2b104b600740cb802f0006096c158809b006600942c480e1080100ce01f804900f500be0da81890065000e00e803b0482065c12d8315056200bc057804d004a000c174814504c206940a5404d80ae0c34181828302260562017c09b056201cc04f81ad036e0134017830300c201242df818d010a0ba4075808c813f00fc02b809f060600ba057c2b10315026e15881c8805f055c0178154807700ec222402f8136030a00ec25b003a061c017827d06560ac40d68109017e072405741238246114212dc051042b101c159840882470acc22940e582460ba2028c2b101ca0ba409582df00a10796167842e832f0cb4124415f84c208dc0238041044900a6077802901e104de10a81e4820306040af40bd82fa04dc134807f0179009e134812d063604dc080819707ee0a3c013423b84c605e40b14221818e0062071c17d0aca0e6c0718265044208ea080c2690201088603e822084b301fc1f3839b01e9053e0bc8106822f06a40368116810f01ac043813b029d027604e8083029a07bc0b5801b022a010411b403981aa00e40cc416584be059211ac1b504c608d204dc28301360182113c177003d08961138225002d02ce1088198805300a4059425582ee0354078400183960002083c317020d094e21e8243086908ce2e381fa82a700cc1858152840301fc10085ac805b05dc01640b9867602e2018c263006100660938018841f095c2b741ab80fe06aa0c7c179031d076e0d8816083730c6c2da4131868204c42e4413d85a602b41e08393027a0a520a8c15106160272090c1b90241006e00d804e818b06c401f40bd87ee0e741de80c5017907060fe826103e607e208dc07905e60a4a064c179019101c6144815080270b6c08d400f8026003c038418f824e063a033c32700ce05520ccc0d5009d05460f7804e81fb06640e04097812e03f405d40db841e036a066c0df019904be0a8812e8383076c0e0423180de100a0e1c2130385023e037854a811b0234047416d802e020c0b64105862a0c5c28581050a1908a618d8387046504f617b813c81330b4c04c41a584d608a208cc2630231036e0d2825303e5026605680988067098c0da8032816b0c6416980b481930c5c1a3825f06a10246134823080d305f409880c8805b0354016801f061a01a4048804e806f098c01b408f8aa2023c2aa40238046036a11dc131017902760f78034813302741768098813b02741984119868a0462088c02f0221000607c80008443097c110405d82f6017211cc1af0491018e03f8062845f01bc0e2412f825e02f20e4c12705d105260bb8148838f06cc0e3419584c606520cdc177047504d619d8134826f09a4071413586820cf423f403b856a114a012c0250075027e186809f0391012600880488223066c00b40c38222030a026c135026d012e025804d05c904de09b80168227044c061421984ca0862116c59d08ed08a6133841e8433095411841bf8486106a05ac0ad016906ae0df83e68133026414a4195835e07da05bc2cf067a02b403c8299016e0652018c1ab0061031617c80c4817304b418f80b8832b06541148142841b0b4c167845e840306fc1c841f5815a10ca0f1c2e9000a077a0e4c057005e02ba0a7c349029d06fe1dd80c480bb099402e415f82be007a0b6c05f02bf04e409d8016829f007c10683108283060c02e4117847a00da068c21905f20342084c2af042606fa068c0d10061036e2b880ae81b30c6418d8474816b16c404ec56707b60bdc013409985e2027203bc2d3015a05b203ac0ad0861005600a8053862e098c0f3403d815a10a201cc30d003d007613e82b700ad005600e80150891007600e8053007200540f08108802b007406c809900ee053c16e801d0342078417081f3002a004c0078053016a01d406d844b067e087403781170079036e06d8486827f0b4c04540d980a600e2065c31d019501de00e80530072026400e805300de036410881f3002a004c00780b500ea0cec03781a103c2113403b811785a602b403c85570ab20a641db814105f208e4116407780de01dc23140d98912122c234833f015a0b4c117409980a6007401c8053003a01bc0f0813f067a078408b82d100f20f9c14c809904b2036208bc07708c101960568200807300e42ea403d88ce) (ReplayFast.packedGroup 5 0x5201ac00b002207bc0e680a7014a005406d8035068e0d741ac805f069e0c4201ac01103de00540f482708023004413081e6802308dc17e8035001605ac130823300aa0d3c0c9400b82ee00e4093800b01e603bc021823e8017002c1308177068e0d4401c801101d208da008c12705fe05dc078822700860452005c03902ee09841a3825703d2002c1a8817705fe049c1028577021a010c028400b807207ac0f4825702ee0044005813b02da15dc08680e7008603cc13083470376073a01cc039002a09841a3817703ae011a028c17701e203cc0fe80d302210016174800502c2078c0d1805080d30afc0ec4067806a02a411240178106005a030c17502fe004c095819280a701d42274007846e001a014c3b50726030c045401982ea035409380190052028409c806880a3070c0ef4045868e0984087403d82f2028a018c0ad07f5009e099817f00ce069a007c00f006100961a0833d0829007601282b10392009400e82d7004a0074145802705aa048a013c0250676007414582d500ee02da012c02704c60094167833d0109009e01282cf067a06e401282cf067a0cb4129824c804b009c028802504c600f402983170a9211d406c847f026a0cc411483db03720a3409880c9043e122201ec025062e08ec028402580a200f416b8127004a00cc013806106360112030c061013e11b2022c02706620f6c1c98045013e08bc0304045873a0e4c11680af01560882019c26103de00cc009402d830600b2012c0d504aa0234092804505b20092028c051013210ba028c2d7004e01440fa822880a3026422d403d8b6e10ec18d81c501620f840df832e804f009c19680fb02f605740c74027807a16c41ed839301220274145807d016a04a4167805108c605f40134091807a16c41ed839301220276029812905160144117820c812316c41ed839307b20cec03e808b0516014411780e3041901f62d883db067602d40b9845c807307bc0cc803906160272034c0d5029202cc0928180807b00f40bc807d068a041c09385b107b60e741c98091045202ac00c819b018e01a41178440812316c41ec85650122074c235407d842e0bf403e403d8b620f6c19d808b0b620f6c1ce839305a6108411481c5007a01bc029842680fb08640a6403d884601a407a80c700fa01fc0a8803c810b093404281170181030e0378143052203b2042c08505da0bac0ce40c181ee0bac17a81d0811f0c5c047408d850e023205fc34104b100061018000805b035401681d480ef0acc03b8438816f10ac159842c815f11dc0608484814706140c8409f80de067c0b4832e81370904206401b8562047c00e4017802e)))) (q (q (ReplayFast.packedGroup 4 0x3e0438088801b0cfc01f400b80de087403f820100ba04ba004c15b0079001606282bf036208ac0024007800e000c005801d080d001e0048007080d00261608023038e06cc0024007848a08f419a83db0726001c13181af032a003c006802501a2004402c806d00121054167824c802307840f9801105c20692008c33507b60ef412680cf059e1072006c00100f5001e11e833507b6001c16b800d000e0d1411e833507b6041c0bc8031027a0484208400d877a105c1a08063027e107c0198412801706cc00d400780c20072000c2610002002c040800c8003098404082610022001c000801503d6083c01a81e6802700c42034001801609840fd823300aa082c13081fb00160044003823300aa0ba401c82ab0002011c054815e800309840fd81f70056004400580070466015417480390556019c04182bb054e0af415080fd035200841a3826500d6005c1a8801302f60004029801f0a6e145428084ef01be033421982c501fd007e00f81050a2213d42718491040e072c1b08096803f007c26f84e9091e037c0e58424803f025407c811d0175000626c848d09a2135400084cc802f0d3c0b3810280270d4417f801e800f09840f7815100e20b5c02780170616004c0238041000d00e60258232806b0d3c17f8576802300440f7803504ae) (ReplayFast.packedGroup 3 0x4642018231043a09a400883fd017a00641ff4011804e08041ff4003800a101c00e80030022103c19d85b1025202d41ed82cf07f600a42058179011e100a008c005080e007416b840b059e0d0c001806501820fec0a78230800f01cc1ff4005802a103c003826b000a0c940088408800b001c002816e802b001c0028068800f026c2068015000e02ac206801500360f6c1c98016800f001c0a9401b86660cd418d800307f9005e0a1806d036a00dc003c0070491005620681d30805004615f800503b2016c20783030196015c1fb81a9076a00bc201821b0411001600282bf048e00ec11a81c90092042a002c2c30009)) (q (ReplayFast.packedGroup 2 0x504171800105ae003c06b400d800a101c05682d300e5001e19d8003081a0014203800d07f6004c16980930162001c12883fc800f009c003400d8676000c2068005080e05e402284050022102c167827900f200541fe8027001a0ffa00ac0bf01720ffc10e8349020e100a008c003081a01142028179000a) (q (ReplayFast.packedGroup 1 0xd0c191800107f605e40048045020e0ff42028403001a002c16783ff005a102a006c33f00990006001840d000e103c191800d07fe0c4c06e818302ea) (ReplayFast.packedGroup 0 0x5080e000c2068007081e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11137 : (runProg 5 (evenMask 217) (s11137,get4 s11137 0) p11137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h64 h76 h78 h79 h84 h90 h102 h104 h107 h112 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u16 (R u14 Z762 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z771 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z773 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z774 14) 16) 48)
  have u38 := (R u102 Z1924 102)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u96 := (R (R (R (R (R Z4755 u12 12) u20 20) u32 32) u76 76) u84 84)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s11137 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1981 7),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84),(R u1 Z6 1)⟩,⟨(R (R Z625 u5 5) u15 15),(R u121 Z2541 121),Z5685,(R (R Z625 u5 5) u15 15)⟩,⟨(R u7 Z1146 7),(R u121 Z2954 121),(R Z6474 u104 104),(R u7 Z1146 7)⟩,⟨(R u96 Z1581 96),Z3498,(R u96 Z1581 96),(R u96 Z1581 96)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z2115 121),(R (R Z5058 u20 20) u84 84),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z2613,Z6144,(R u65 Z847 65)⟩,⟨(R u120 Z1212 120),(R u57 Z3033 57),(R (R Z6552 u28 28) u104 104),(R u120 Z1212 120)⟩,⟨(R u65 Z1698 65),Z3620,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u102 Z286 102),(R u48 (R u43 Z2248 43) 48),(R (R Z5105 u20 20) u84 84),(R u102 Z286 102)⟩,⟨(R (R Z964 u67 67) u84 84),(R u120 Z2704 120),Z6264,(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u62 (R u57 Z3131 57) 62),(R Z6684 u104 104),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z1815 u67 67) u107 107),Z3776,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩⟩,⟨⟨(R u1 Z405 1),(R u126 (R u102 Z2382 102) 126),Z5286,(R u1 Z405 1)⟩,⟨Z1079,(R u120 (R u119 Z2859 119) 120),Z6404,Z1079⟩,⟨(R Z1469 u30 30),Z3318,(R Z7844 u104 104),(R Z1469 u30 30)⟩,⟨Z1871,Z3864,Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u7 Z1992 7),(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R u1 Z17 1)⟩,⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R u121 Z2551 121),Z5834,(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R u121 Z2960 121),Z6500,(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z1605 u79 79),Z3519,(R Z1605 u79 79),(R Z1605 u79 79)⟩⟩,⟨⟨(R u65 Z67 65),Z2151,(R (R Z5065 u20 20) u84 84),(R u65 Z67 65)⟩,⟨Z859,(R u119 Z2645 119),Z6188,Z859⟩,⟨(R u120 Z1224 120),(R u121 Z3057 121),(R Z6584 u104 104),(R u120 Z1224 120)⟩,⟨Z1712,Z3647,Z1712,Z1712⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5153 u20 20) u84 84),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨Z1032,(R Z2740 u55 55),Z6284,Z1032⟩,⟨Z1358,(R u126 (R u121 Z3157 121) 126),Z6867,Z1358⟩,⟨Z1824,Z3801,Z1824,Z1824⟩⟩,⟨⟨(R u65 Z430 65),(R u48 Z2404 48),Z5309,(R u65 Z430 65)⟩,⟨Z1108,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6422,Z1108⟩,⟨Z1484,Z3341,Z1484,Z1484⟩,⟨(R u102 Z1899 102),Z3874,(R u102 Z1899 102),(R u102 Z1899 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u119 (R u71 Z2019 71) 119),(R (R Z4770 u12 12) u76 76),(R u65 Z31 65)⟩,⟨(R u16 (R u14 Z663 14) 16),Z2579,Z5986,(R u16 (R u14 Z663 14) 16)⟩,⟨(R u71 Z1172 71),(R u121 Z2964 121),Z6510,(R u71 Z1172 71)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z3563,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩⟩,⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z2183,(R (R Z5071 u20 20) u84 84),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z912 u84 84) u90 90),Z2666,(R Z6216 u104 104),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z1248 57),(R (R (R Z3093 u28 28) u58 58) u64 64),Z6632,(R u57 Z1248 57)⟩,⟨(R u102 Z1750 102),Z3689,(R u102 Z1750 102),(R u102 Z1750 102)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z2318 u46 46),(R (R Z5182 u20 20) u84 84),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1051,(R u62 Z2781 62),Z6358,Z1051⟩,⟨Z1375,(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6897,Z1375⟩,⟨Z1828,Z3833,Z1828,Z1828⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z2452 u79 79) u107 107) u112 112),Z5495,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1126 u118 118),(R u57 Z2941 57),(R Z6432 u104 104),(R Z1126 u118 118)⟩,⟨Z1497,Z3382,Z1497,Z1497⟩,⟨Z1914,Z3879,Z1914,Z1914⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2083,(R (R Z4862 u12 12) u76 76),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z2607 u118 118),Z6076,(R u1 Z823 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R u57 Z3019 57),Z6524,(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R u65 Z1689 65),Z3570,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u43 Z2194 43),(R (R Z5097 u20 20) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z938 u3 3) u20 20),Z2695,Z6248,(R (R Z938 u3 3) u20 20)⟩,⟨(R u121 Z1279 121),Z3124,(R Z6656 u104 104),(R u121 Z1279 121)⟩,⟨Z1762,Z3715,Z1762,Z1762⟩⟩,⟨⟨Z387,Z2342,Z5218,Z387⟩,⟨(R Z1073 u69 69),(R u120 (R u119 Z2854 119) 120),(R Z6382 u104 104),(R Z1073 u69 69)⟩,⟨Z1393,(R u119 Z3254 119),Z7092,Z1393⟩,⟨Z1838,Z3858,Z1838,Z1838⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R u57 Z2512 57),Z5561,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u7 Z1135 7),(R u57 Z2947 57),(R Z6456 u28 28),(R u7 Z1135 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z3390,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z3883,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1984 7),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R u1 Z7 1)⟩,⟨Z644,(R u121 Z2542 121),Z5686,Z644⟩,⟨(R u71 Z1158 71),(R u121 Z2955 121),(R Z6476 u104 104),(R u71 Z1158 71)⟩,⟨(R u96 Z1583 96),Z3500,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z2117 121),(R (R Z5059 u20 20) u84 84),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z2623,Z6148,(R u65 Z849 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u121 Z3045 121),(R Z6560 u28 28),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u65 Z1701 65),Z3642,(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩,⟨⟨(R u102 Z289 102),(R u48 Z2254 48),(R (R Z5107 u20 20) u84 84),(R u102 Z289 102)⟩,⟨(R (R Z966 u67 67) u84 84),Z2706,Z6268,(R (R Z966 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u126 (R u121 Z3151 121) 126),Z6704,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z1817 u67 67) u107 107),Z3778,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩⟩,⟨⟨(R u65 Z415 65),(R u126 (R u102 Z2391 102) 126),Z5288,(R u65 Z415 65)⟩,⟨Z1080,(R u120 (R u119 Z2860 119) 120),Z6406,Z1080⟩,⟨(R Z1470 u30 30),Z3322,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z1888,Z3866,Z1888,Z1888⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1995 7),(R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84),(R u65 Z21 65)⟩,⟨(R (R Z651 u69 69) u79 79),Z2560,Z5859,(R (R Z651 u69 69) u79 79)⟩,⟨(R u71 Z1167 71),(R u121 Z2961 121),Z6502,(R u71 Z1167 71)⟩,⟨(R u96 Z1637 96),Z3527,(R u96 Z1637 96),(R u96 Z1637 96)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z2157 u46 46) u58 58),(R (R Z5067 u20 20) u84 84),(R u65 Z68 65)⟩,⟨Z864,(R u119 Z2646 119),Z6192,Z864⟩,⟨(R u120 (R u96 Z1228 96) 120),(R u121 Z3059 121),Z6592,(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u102 Z1743 102),Z3649,(R u102 Z1743 102),(R u102 Z1743 102)⟩⟩,⟨⟨(R u71 Z321 71),Z2310,(R (R Z5168 u20 20) u84 84),(R u71 Z321 71)⟩,⟨(R Z1044 u5 5),(R u119 Z2758 119),Z6288,(R Z1044 u5 5)⟩,⟨Z1359,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z6874 u104 104),Z1359⟩,⟨Z1825,Z3806,Z1825,Z1825⟩⟩,⟨⟨(R u65 Z431 65),(R u48 (R u43 Z2407 43) 48),Z5465,(R u65 Z431 65)⟩,⟨Z1114,(R u57 Z2938 57),Z6424,Z1114⟩,⟨Z1487,Z3351,Z1487,Z1487⟩,⟨(R u102 Z1902 102),Z3875,(R u102 Z1902 102),(R u102 Z1902 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u119 (R u71 Z2022 71) 119),(R (R Z4783 u12 12) u76 76),(R u65 Z32 65)⟩,⟨Z811,(R Z2581 u58 58),Z6016,Z811⟩,⟨(R u119 (R u71 Z1174 71) 119),(R u126 (R u121 Z2992 121) 126),Z6512,(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z3564,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩⟩,⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z2185,(R (R Z5072 u20 20) u84 84),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z914 u84 84) u90 90),Z2668,Z6224,(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z1274 121),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6636 u104 104),(R u121 Z1274 121)⟩,⟨Z1752,Z3707,Z1752,Z1752⟩⟩,⟨⟨(R u71 Z361 71),Z2332,(R (R Z5186 u20 20) u84 84),(R u71 Z361 71)⟩,⟨Z1054,(R u62 Z2790 62),Z6368,Z1054⟩,⟨Z1384,(R (R Z3232 u55 55) u64 64),Z6928,Z1384⟩,⟨Z1835,Z3835,Z1835,Z1835⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z2453 u79 79) u107 107),Z5497,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1128 u118 118),(R u57 Z2942 57),Z6440,(R Z1128 u118 118)⟩,⟨Z1498,Z3384,Z1498,Z1498⟩,⟨(R Z1923 u69 69),Z3880,(R Z1923 u69 69),(R Z1923 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u43 Z2086 43) 57),(R (R Z4864 u12 12) u76 76),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z2608 u118 118),(R Z6084 u104 104),(R u65 Z840 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R u57 Z3022 57),Z6528,(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u65 Z1692 65),Z3589,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u43 Z2207 43),(R (R Z5098 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z940 u3 3) u20 20),(R u120 Z2697 120),Z6252,(R (R Z940 u3 3) u20 20)⟩,⟨(R u121 Z1280 121),(R u62 (R u57 Z3125 57) 62),Z6664,(R u121 Z1280 121)⟩,⟨Z1765,Z3733,Z1765,Z1765⟩⟩,⟨⟨(R u1 Z392 1),Z2344,Z5221,(R u1 Z392 1)⟩,⟨(R Z1075 u69 69),(R u120 (R u119 Z2855 119) 120),(R Z6384 u104 104),(R Z1075 u69 69)⟩,⟨(R u96 Z1427 96),(R u119 Z3255 119),(R Z7823 u104 104),(R u96 Z1427 96)⟩,⟨Z1847,Z3859,Z1847,Z1847⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R u57 Z2518 57),Z5562,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u7 Z1137 7),(R (R u57 Z2948 57) u58 58),Z6460,(R u7 Z1137 7)⟩,⟨Z1553,Z3425,Z1553,Z1553⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1986 7),(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84),(R u1 Z15 1)⟩,⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R u121 Z2548 121),Z5767,(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨(R u71 Z1161 71),(R u121 Z2957 121),Z6484,(R u71 Z1161 71)⟩,⟨(R u96 Z1586 96),Z3501,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z2126 121),(R (R Z5061 u20 20) u84 84),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z2634 u55 55),(R Z6152 u104 104),(R u65 Z854 65)⟩,⟨(R u96 Z1222 96),(R u121 Z3046 121),Z6576,(R u96 Z1222 96)⟩,⟨(R u65 Z1703 65),Z3644,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u102 Z292 102),Z2282,(R (R Z5137 u20 20) u84 84),(R u102 Z292 102)⟩,⟨(R (R Z968 u67 67) u84 84),Z2729,Z6272,(R (R Z968 u67 67) u84 84)⟩,⟨Z1341,(R u126 (R u121 Z3155 121) 126),(R Z6864 u104 104),Z1341⟩,⟨Z1822,Z3780,Z1822,Z1822⟩⟩,⟨⟨(R u65 Z418 65),Z2401,Z5301,(R u65 Z418 65)⟩,⟨(R Z1102 u30 30),(R u119 Z2877 119),Z6408,(R Z1102 u30 30)⟩,⟨(R Z1472 u30 30),Z3326,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z1893 u5 5) u38 38),Z3868,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z2016 71),(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),(R u65 Z22 65)⟩,⟨(R u16 (R u14 Z653 14) 16),Z2567,Z5974,(R u16 (R u14 Z653 14) 16)⟩,⟨(R u71 Z1169 71),(R u121 Z2962 121),Z6506,(R u71 Z1169 71)⟩,⟨(R u96 Z1643 96),Z3545,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2159 u46 46) u58 58),(R (R Z5068 u20 20) u84 84),(R u65 Z69 65)⟩,⟨(R u26 Z882 26),(R u119 Z2658 119),Z6208,(R u26 Z882 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z3071,Z6596,(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u102 Z1744 102),Z3651,(R u102 Z1744 102),(R u102 Z1744 102)⟩⟩,⟨⟨(R u71 Z322 71),Z2313,(R (R Z5179 u20 20) u84 84),(R u71 Z322 71)⟩,⟨(R Z1046 u5 5),(R Z2770 u118 118),Z6350,(R Z1046 u5 5)⟩,⟨Z1372,(R u126 Z3198 126),(R Z6876 u104 104),Z1372⟩,⟨Z1826,Z3823,Z1826,Z1826⟩⟩,⟨⟨Z440,(R u43 Z2413 43),Z5472,Z440⟩,⟨Z1119,(R u57 Z2939 57),Z6428,Z1119⟩,⟨Z1495,Z3353,Z1495,Z1495⟩,⟨(R u102 Z1903 102),Z3876,(R u102 Z1903 102),(R u102 Z1903 102)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u119 (R u71 Z2023 71) 119),(R (R Z4822 u12 12) u76 76),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z2582 u58 58),Z6056,(R u1 Z814 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R u126 (R u121 Z2996 121) 126),(R Z6514 u104 104),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1659,Z3566,Z1659,Z1659⟩⟩,⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z2187,(R (R Z5092 u20 20) u84 84),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R Z915 u90 90),Z2674,Z6228,(R Z915 u90 90)⟩,⟨(R u121 Z1276 121),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6644,(R u121 Z1276 121)⟩,⟨(R u102 Z1755 102),Z3708,(R u102 Z1755 102),(R u102 Z1755 102)⟩⟩,⟨⟨(R u71 Z363 71),Z2334,(R (R Z5189 u20 20) u84 84),(R u71 Z363 71)⟩,⟨Z1058,(R u120 (R u119 Z2852 119) 120),Z6374,Z1058⟩,⟨Z1390,(R (R Z3233 u55 55) u64 64),Z7064,Z1390⟩,⟨Z1836,Z3837,Z1836,Z1836⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R u48 (R u16 Z2463 16) 48),Z5505,(R (R Z491 u78 78) u90 90)⟩,⟨Z1129,(R u57 Z2944 57),Z6450,Z1129⟩,⟨(R u126 (R u96 Z1530 96) 126),Z3385,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u102 Z1959 102),Z3881,(R u102 Z1959 102),(R u102 Z1959 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z2089 57),(R (R Z4879 u12 12) u76 76),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z2611 u118 118),Z6115,(R u65 Z843 65)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56),(R u57 Z3029 57),(R Z6536 u28 28),(R (R (R (R Z1207 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R u65 Z1694 65),Z3591,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨Z247,Z2242,(R (R Z5100 u20 20) u84 84),Z247⟩,⟨(R (R Z942 u3 3) u20 20),(R u120 Z2698 120),(R Z6256 u28 28),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u62 (R u57 Z3129 57) 62),Z6668,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R Z1788 u3 3),Z3735,(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R u1 Z398 1),Z2346,Z5231,(R u1 Z398 1)⟩,⟨Z1076,(R u120 (R u119 Z2856 119) 120),Z6392,Z1076⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u119 Z3257 119),(R Z7825 u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z1865 u104 104),Z3860,(R Z1865 u104 104),(R Z1865 u104 104)⟩⟩,⟨⟨Z599,(R u121 Z2535 121),Z5565,Z599⟩,⟨(R u7 Z1141 7),(R u121 Z2952 121),Z6468,(R u7 Z1141 7)⟩,⟨Z1566,Z3427,Z1566,Z1566⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1990 7),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R u1 Z16 1)⟩,⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R u121 Z2550 121),Z5824,(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨(R u71 Z1163 71),(R u121 Z2958 121),(R Z6496 u28 28),(R u71 Z1163 71)⟩,⟨Z1592,Z3505,Z1592,Z1592⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z2128 121),(R (R Z5063 u20 20) u84 84),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R u119 Z2644 119),Z6184,(R u65 Z856 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R u121 Z3048 121),Z6580,(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u65 Z1704 65),Z3645,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5151 u20 20) u84 84),(R (R Z294 u69 69) u78 78)⟩,⟨Z1023,Z2738,(R Z6276 u104 104),Z1023⟩,⟨Z1352,(R u126 (R u121 Z3156 121) 126),Z6865,Z1352⟩,⟨Z1823,Z3786,Z1823,Z1823⟩⟩,⟨⟨(R u65 Z424 65),(R u48 (R u43 Z2402 43) 48),Z5303,(R u65 Z424 65)⟩,⟨Z1105,(R u120 (R u119 Z2911 119) 120),Z6416,Z1105⟩,⟨Z1479,Z3328,Z1479,Z1479⟩,⟨(R Z1897 u5 5),Z3873,(R Z1897 u5 5),(R Z1897 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z2018 71),(R (R (R (R Z4767 u12 12) u20 20) u76 76) u84 84),(R u65 Z23 65)⟩,⟨(R u16 (R u14 Z654 14) 16),Z2573,Z5978,(R u16 (R u14 Z654 14) 16)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u121 Z2963 121),Z6508,(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R u96 Z1654 96) u128 128),Z3547,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z2161 u46 46) u58 58),(R (R Z5069 u20 20) u84 84),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z2663,Z6212,(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z3092 u58 58) u64 64),Z6620,(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u102 Z1749 102),Z3663,(R u102 Z1749 102),(R u102 Z1749 102)⟩⟩,⟨⟨(R u71 Z332 71),(R Z2316 u46 46),(R (R Z5181 u20 20) u84 84),(R u71 Z332 71)⟩,⟨(R Z1049 u5 5),(R u62 Z2777 62),Z6352,(R Z1049 u5 5)⟩,⟨Z1373,(R u126 Z3206 126),Z6879,Z1373⟩,⟨Z1827,Z3830,Z1827,Z1827⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z2451 u79 79) u112 112),Z5494,(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1124 u118 118),(R u57 Z2940 57),(R Z6430 u104 104),(R Z1124 u118 118)⟩,⟨Z1496,Z3372,Z1496,Z1496⟩,⟨(R u102 Z1905 102),Z3877,(R u102 Z1905 102),(R u102 Z1905 102)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R Z4825 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u1 Z817 1),(R Z2585 u58 58),Z6068,(R u1 Z817 1)⟩,⟨Z1182,(R u126 (R u121 Z2997 121) 126),(R Z6516 u104 104),Z1182⟩,⟨(R u1 Z1672 1),Z3568,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z2188,(R (R Z5096 u20 20) u84 84),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z916 u84 84) u90 90),(R u120 Z2693 120),Z6244,(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z1277 121),(R Z3118 u128 128),(R Z6654 u104 104),(R u121 Z1277 121)⟩,⟨(R u102 Z1757 102),Z3710,(R u102 Z1757 102),(R u102 Z1757 102)⟩⟩,⟨⟨(R u71 Z366 71),Z2336,Z5216,(R u71 Z366 71)⟩,⟨(R Z1072 u69 69),(R u120 (R u119 Z2853 119) 120),Z6380,(R Z1072 u69 69)⟩,⟨Z1391,(R Z3234 u64 64),Z7088,Z1391⟩,⟨Z1837,Z3854,Z1837,Z1837⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R u57 Z2509 57),Z5550,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u7 Z1132 7),(R u57 Z2946 57),Z6452,(R u7 Z1132 7)⟩,⟨(R u126 Z1535 126),Z3388,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z3882,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u43 Z2095 43) 57),(R (R Z4882 u12 12) u76 76),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z2612 u118 118),Z6124,(R u65 Z845 65)⟩,⟨(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56),(R u57 Z3031 57),(R Z6544 u28 28),(R (R (R (R Z1208 u8 8) u20 20) u32 32) u56 56)⟩,⟨(R u65 Z1695 65),Z3593,(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u48 (R u43 Z2243 43) 48),(R (R Z5101 u20 20) u84 84),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z958,(R u120 Z2703 120),Z6260,Z958⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u62 (R u57 Z3130 57) 62),(R Z6680 u104 104),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z1813 u67 67) u107 107),Z3775,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩⟩,⟨⟨(R u1 Z404 1),(R u126 Z2380 126),Z5273,(R u1 Z404 1)⟩,⟨Z1077,(R u120 (R u119 Z2857 119) 120),Z6402,Z1077⟩,⟨Z1461,(R Z3260 u128 128),Z7828,Z1461⟩,⟨(R Z1867 u104 104),Z3861,(R Z1867 u104 104),(R Z1867 u104 104)⟩⟩,⟨⟨(R u14 Z609 14),(R u121 Z2538 121),Z5583,(R u14 Z609 14)⟩,⟨(R u7 Z1143 7),(R u121 Z2953 121),Z6472,(R u7 Z1143 7)⟩,⟨(R u96 Z1580 96),Z3443,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z1977,(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84),Z1977,Z1977⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11137 ok11137)
