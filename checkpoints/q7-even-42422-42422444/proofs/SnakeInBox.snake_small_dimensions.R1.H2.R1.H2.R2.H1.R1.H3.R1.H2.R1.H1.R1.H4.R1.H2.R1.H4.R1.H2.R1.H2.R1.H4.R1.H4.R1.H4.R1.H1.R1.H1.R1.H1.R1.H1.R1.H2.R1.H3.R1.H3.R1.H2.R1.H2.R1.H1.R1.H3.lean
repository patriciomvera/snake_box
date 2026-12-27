import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s13083 : Store4 := (node (node (node (node (node (lf 286725) (lf 105015642841255) (lf 16510730462) (lf 8191020976244990836744)) (node (lf 81605370723245044590002182) (lf 128106595147913) (lf 3391835) (lf 7231790286609372577804)) (node (lf 1261056276323008520) (lf 66526426882121) (lf 128655074705436) (lf 792716003695263766)) (node (lf 1035923583015338118) (lf 135805324288199) (lf 1026940574022451254) (lf 936857580050448454))) (node (node (lf 7158066364012550996100) (lf 12819292319) (lf 3326221) (lf 693629115311538184)) (node (lf 3288473613) (lf 1695823) (lf 3408249) (lf 5903633724897170210836)) (node (lf 6375596055) (lf 120410617757850) (lf 125359358738460) (lf 7674593220167616217120)) (node (lf 96768433094796) (lf 131407411765419) (lf 119852807929920) (lf 96768433094796))) (node (node (lf 73735) (lf 15235375299) (lf 3195179) (lf 7453232278088559411208)) (node (lf 14027202705) (lf 16040714443) (lf 15301959720) (lf 7674593213570546450452)) (node (lf 6510092321) (lf 1585320401457250336) (lf 14630469672) (lf 7453232293481722200100)) (node (lf 11745452199) (lf 974947) (lf 15435874390) (lf 11745452199))) (node (node (lf 109960357789828) (lf 1035941177416278150) (lf 3506497) (lf 891787498916200456)) (node (lf 3691241495) (lf 14698569923) (lf 1117012563684425818) (lf 6493974572352735019030)) (node (lf 15235080355) (lf 128108474425541) (lf 1008916274136809524) (lf 936839987864404006)) (node (lf 169328347856932) (lf 2040055) (lf 1117018066544164954) (lf 169328347856932)))) (node (node (node (lf 1106053) (lf 9076653868811560468630) (lf 135255903944894) (lf 6124994647185017716744)) (node (lf 1433745) (lf 128107132035209) (lf 3440993) (lf 666609716570521612)) (node (lf 86871821664394) (lf 6510288969) (lf 126450682822684) (lf 7674737329858134196246)) (node (lf 22542605918217) (lf 9076870068535266164902) (lf 1867834) (lf 22542605918217))) (node (node (lf 2483134469) (lf 175926222913568) (lf 3293455) (lf 6493974564656153624584)) (node (lf 5435957257) (lf 5302214727) (lf 3539321) (lf 7453160227091591118868)) (node (lf 14966595743) (lf 12913153249393756454942) (lf 15301247016) (lf 7305703374689027883040)) (node (lf 4228259887) (lf 129207784521898) (lf 1035947767908483136) (lf 4228259887))) (node (node (lf 1122439) (lf 15369543875) (lf 3391797) (lf 7453277314084833198088)) (node (lf 10134659219) (lf 1712209) (lf 109960223064128) (lf 101165002588180)) (node (lf 123156108132496) (lf 15101313232) (lf 15301525544) (lf 7453277329477995986980)) (node (lf 16040452263) (lf 2023635) (lf 136354072559706) (lf 16040452263))) (node (node (lf 352267) (lf 48933166964805) (lf 3195205) (lf 1044949471886704648)) (node (lf 100065692762246) (lf 1720468) (lf 3489988636) (lf 1044923084546768918)) (node (lf 29139809902627) (lf 127558718603460) (lf 1916980) (lf 936857586492899398)) (node (lf 1499191) (lf 2023607) (lf 7453115184498247565320) (lf 1499191)))) (node (node (node (lf 1597573) (lf 2031801) (lf 3350935) (lf 7674521149379438624776)) (node (lf 1302663) (lf 1663051) (lf 3359079) (lf 6493929530858903093260)) (node (lf 1279039888305635348) (lf 1794139) (lf 1916956) (lf 127553415872534)) (node (lf 10994520702000933650442) (lf 136904835915977) (lf 15301525562) (lf 10994520702000933650442))) (node (node (lf 11074084997) (lf 13356277955) (lf 3440925) (lf 720650713075810312)) (node (lf 9731940489) (lf 7449731143) (lf 3383707) (lf 7674566191972782178324)) (node (lf 12819095703) (lf 15101321375) (lf 5771837480) (lf 936849888300892192)) (node (lf 7449468971) (lf 16040943823) (lf 15302459464) (lf 7449468971))) (node (node (lf 1122313) (lf 1026930679425286276) (lf 3359035) (lf 936849886690279432)) (node (lf 10403111059) (lf 123709085524113) (lf 1008916276754251848) (lf 909808494495481876)) (node (lf 2617548835) (lf 15772459235) (lf 128657490919464) (lf 891802892078989348)) (node (lf 4362477609) (lf 1728691) (lf 15705358438) (lf 4362477609))) (node (node (lf 1400971) (lf 48933166964745) (lf 3293511) (lf 5682263784414951669772)) (node (lf 5972877333) (lf 52232775721031) (lf 123151745089564) (lf 7674584207470803320854)) (node (lf 15369281669) (lf 61029808136231) (lf 125358956036148) (lf 127557308973136)) (node (lf 101717107957927) (lf 25233924214) (lf 6051198663690790535176) (lf 101717107957927)))) (node (node (node (lf 1335435) (lf 1414162721943142426) (lf 3383707) (lf 5903651732698609958920)) (node (lf 1695903) (lf 981897982089117834) (lf 3408241) (lf 7674737324360576057356)) (node (lf 4228128799) (lf 122610245066955) (lf 1008926169741606940) (lf 7674584212968361459744)) (node (lf 1053937981793255562) (lf 136355080093896) (lf 704576) (lf 1053937981793255562))) (node (node (lf 11074183301) (lf 13624729795) (lf 3211559) (lf 7453223270889304653832)) (node (lf 11879456905) (lf 14966989007) (lf 109960223064104) (lf 7305649324896429572116)) (node (lf 4362346525) (lf 53332690018337) (lf 123151745286184) (lf 936836689329520672)) (node (lf 11879702699) (lf 1076488969238724782) (lf 128656282927176) (lf 11879702699))) (node (node (lf 79791760605864921497911300) (lf 98531217785703672605851654) (lf 3375425) (lf 7305793433487435923464)) (node (lf 1220629) (lf 6107619411) (lf 123154362794070) (lf 8781587009179482718228)) (node (lf 12013838499) (lf 15504007331) (lf 119852807749684) (lf 7453277330577507614758)) (node (lf 3959857203) (lf 8121147479) (lf 128657490919510) (lf 3959857203))) (node (node (lf 79174300680324) (lf 48933703852041) (lf 3342673) (lf 6272559594774731063308)) (node (lf 2214764553) (lf 103367511432038939215151174) (lf 119852807651356) (lf 747680007421476886)) (node (lf 88859811120685952419553286) (lf 128108608643239) (lf 128655074787382) (lf 7674737355146901635140)) (node (lf 135802505339063) (lf 16712122552) (lf 7305577260705321746440) (lf 135802505339063))))) (node (node (node (node (lf 548869) (lf 9076653869361651925158) (lf 16510730430) (lf 5682272789415183171592)) (node (lf 1187979) (lf 128107132035269) (lf 3277151) (lf 7305577262904345001996)) (node (lf 50031738724379) (lf 5973401673) (lf 15703949340) (lf 936849887629803542)) (node (lf 1035927981061849222) (lf 128108608413863) (lf 13422362682) (lf 127556637098054))) (node (node (lf 1089541) (lf 105015575691422) (lf 3162383) (lf 6051252706886319079432)) (node (lf 5435957261) (lf 5436465227) (lf 3424633) (lf 6051207677487115059220)) (node (lf 10805829787) (lf 999919527894007962) (lf 426024) (lf 747685504979615776)) (node (lf 1433647) (lf 129207851638955) (lf 15301525568) (lf 1433647))) (node (node (lf 188423) (lf 8338874188302428700867) (lf 3260715) (lf 7674593206973476683784)) (node (lf 7674638256168252833928) (lf 14966972615) (lf 15704612904) (lf 7674638249566820237332)) (node (lf 10805821584) (lf 12986944728738332016672) (lf 1867816) (lf 7674593222366639472676)) (node (lf 12819226795) (lf 974899) (lf 1917014) (lf 12819226795))) (node (node (lf 109960827576454) (lf 1035941177349128326) (lf 3522881) (lf 7674755336560062316552)) (node (lf 5838921751) (lf 14698569875) (lf 125359359058016) (lf 828750302432985110)) (node (lf 12013887651) (lf 128108474425509) (lf 14630469684) (lf 7674737344151785357360)) (node (lf 169328347856916) (lf 16712130791) (lf 1117021365079048282) (lf 169328347856916)))) (node (node (node (lf 1138821) (lf 1515702) (lf 3187075) (lf 6493929528659879837704)) (node (lf 1695889) (lf 936859236700815496) (lf 3490145) (lf 8191020978444014092300)) (node (lf 981871590588432522) (lf 8120967257) (lf 15703998492) (lf 891795195497594902)) (node (lf 26940786663433) (lf 9076870067985174806694) (lf 1916986) (lf 26940786663433))) (node (node (lf 4630618117) (lf 4765294659) (lf 3326223) (lf 828750301493461000)) (node (lf 3288604689) (lf 6375989323) (lf 3187075) (lf 7674521155976508391444)) (node (lf 10671579287) (lf 15101321435) (lf 126450682724392) (lf 7674638256163890004000)) (node (lf 7449485359) (lf 1957999) (lf 125359358738496) (lf 7449485359))) (node (node (lf 1237127) (lf 15369576645) (lf 3424565) (lf 7674638242969750470664)) (node (lf 10403094675) (lf 6510223433) (lf 123154362794048) (lf 7674728321559367811092)) (node (lf 123156108132496) (lf 15101313184) (lf 1008926169741606952) (lf 7674638258362913259556)) (node (lf 16040583343) (lf 2023603) (lf 136354475212896) (lf 16040583343))) (node (node (lf 614411) (lf 40136939708425) (lf 3162439) (lf 127552476348424)) (node (lf 100066162565254) (lf 14094467220) (lf 4295295004) (lf 8781370837496880168982)) (node (lf 10773132748219717271556) (lf 127558718603428) (lf 16643981364) (lf 108863999901766)) (node (lf 34638307581975) (lf 16577781943) (lf 630578720528236552) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 34638576050203) (lf 3449251) (lf 675614716802023432)) (node (lf 1433735) (lf 1486230763019452426) (lf 3260783) (lf 6493974566855176880140)) (node (lf 1302559) (lf 52232909840411) (lf 16643981340) (lf 1071939182068957206)) (node (lf 1342097980609806346) (lf 136904835899593) (lf 1035947767908483130) (lf 1342097980609806346))) (node (node (lf 13221568645) (lf 13624713411) (lf 3178789) (lf 1044923083607244808)) (node (lf 10805715085) (lf 7449862223) (lf 9060401163) (lf 720657310145576980)) (node (lf 14966579351) (lf 1008928926708908190) (lf 119852807700520) (lf 101165807894560)) (node (lf 4228243495) (lf 16040943791) (lf 15705112648) (lf 4228243495))) (node (node (lf 4899020805) (lf 56629748359235) (lf 3391803) (lf 101164197281800)) (node (lf 12013723795) (lf 114912791167120) (lf 1867911) (lf 936830092259754004)) (node (lf 2885984291) (lf 15369789635) (lf 125359358738472) (lf 936838888352776228)) (node (lf 11879694480) (lf 135255098540210) (lf 16644915320) (lf 11879694480))) (node (node (lf 1663115) (lf 48933703852101) (lf 3342663) (lf 5903624713299868942348)) (node (lf 2214780937) (lf 52232775720983) (lf 15301148700) (lf 738672808166719510)) (node (lf 125355399856260) (lf 13208400242012121219142) (lf 1035947767908483124) (lf 15570763864)) (node (lf 101717107957911) (lf 25233924184) (lf 6124985639985762959368) (lf 101717107957911)))) (node (node (node (lf 1335443) (lf 1564735) (lf 3178761) (lf 7305604282303086018568)) (node (lf 1695919) (lf 1053955576127045770) (lf 3457393) (lf 891789697939456012)) (node (lf 2080595991) (lf 122610245066907) (lf 125358956036124) (lf 738678305724858400)) (node (lf 11879669925) (lf 136355080077512) (lf 14630469696) (lf 11879669925))) (node (node (lf 13221666949) (lf 14161600707) (lf 3227943) (lf 7674584199774221926408)) (node (lf 14026940553) (lf 16040730831) (lf 1105960) (lf 7674584206371291693076)) (node (lf 6509830173) (lf 53332689952801) (lf 15301345320) (lf 127554086961184)) (node (lf 11879702695) (lf 7449747505) (lf 9150566955237920948296) (lf 11879702695))) (node (node (lf 79174032212100) (lf 927851487757353094) (lf 3408193) (lf 7674728314962298044424)) (node (lf 3557007381) (lf 1794259) (lf 15301926998) (lf 127553281654804)) (node (lf 15235063971) (lf 15772442819) (lf 15301345332) (lf 792724799788285990)) (node (lf 3959873587) (lf 8121147447) (lf 125359358738518) (lf 3959873587))) (node (node (lf 253969) (lf 128106595147973) (lf 3359063) (lf 6493920523659648335884)) (node (lf 5972959253) (lf 53332287348809) (lf 15301247004) (lf 7231916392896497319958)) (node (lf 88859811120685952352403462) (lf 135805726957799) (lf 15302311990) (lf 891820484265033796)) (node (lf 101717107859607) (lf 16577847519) (lf 7453151213295266594824) (lf 101717107859607))))) (node (node (node (node (lf 548899) (lf 9076653869361651925142) (lf 16510599358) (lf 5903633718300100444168)) (node (lf 1187975) (lf 114912455598217) (lf 3318163) (lf 7453151215494289850380)) (node (lf 85232590831888008332066826) (lf 8120901719) (lf 123151745286172) (lf 101165136805910)) (node (lf 1035927981531652230) (lf 9076870068535266394278) (lf 981894675969933370) (lf 999913472794493008))) (node (node (lf 2483101701) (lf 175926223028272) (lf 3211535) (lf 6125039683181291503624)) (node (lf 2214731785) (lf 5436465223) (lf 3449251) (lf 6124994653782087483412)) (node (lf 10805829783) (lf 1826911) (lf 5771788328) (lf 1044926383752790048)) (node (lf 3288719403) (lf 130857656139978) (lf 1008926169741606976) (lf 3288719403))) (node (node (lf 319495) (lf 1459205866317692932) (lf 3309867) (lf 747672310840082440)) (node (lf 1204243) (lf 16040714439) (lf 136348502523944) (lf 792714904183635988)) (node (lf 123156108132496) (lf 1585320401054597152) (lf 16643981352) (lf 747687704002871332)) (node (lf 16040452267) (lf 811091) (lf 16643981398) (lf 16040452267))) (node (node (lf 106507) (lf 1646665) (lf 3547567) (lf 936823495189987336)) (node (lf 819742003734659206) (lf 14161584277) (lf 136354743804024) (lf 7674566193072293806102)) (node (lf 15235113123) (lf 125909316706469) (lf 15033172020) (lf 891809489148756016)) (node (lf 1387137825643986964) (lf 16712130743) (lf 5460866824533992112136) (lf 1387137825643986964)))) (node (node (node (lf 1204357) (lf 16644513974) (lf 3195139) (lf 828744803935240200)) (node (lf 1302667) (lf 1044949476249747592) (lf 3514795) (lf 1044916486805815308)) (node (lf 119857371897994) (lf 8120901705) (lf 13422362652) (lf 909809594007109654)) (node (lf 26940786647049) (lf 136904835916005) (lf 16643981370) (lf 26940786647049))) (node (node (lf 9463472261) (lf 5033730115) (lf 3490073) (lf 7305631303900850290696)) (node (lf 5436088337) (lf 7449731147) (lf 3219847) (lf 675621313871790100)) (node (lf 12819095707) (lf 123710025195679) (lf 125356539822120) (lf 792721501253402656)) (node (lf 3154468903) (lf 1648378493358686254) (lf 13422477384) (lf 3154468903))) (node (node (lf 1368199) (lf 13490495621) (lf 3522869) (lf 792708307113869320)) (node (lf 12013707411) (lf 12396644407632502259728) (lf 15301926976) (lf 7674737328758622568468)) (node (lf 15033704592) (lf 15101198496) (lf 125358956036136) (lf 792723700276658212)) (node (lf 8781505959783715651750) (lf 1859795) (lf 1917156) (lf 8781505959783715651750))) (node (node (lf 1155211) (lf 48933703852103) (lf 3211591) (lf 1071931485487562760)) (node (lf 2214780949) (lf 14094467220) (lf 327708) (lf 6125057705276382412822)) (node (lf 1315073083908046852) (lf 125909249589412) (lf 119852807929908) (lf 127556637884486)) (node (lf 11437512784544503578646) (lf 2039929) (lf 5534689829625983565832) (lf 11437512784544503578646)))) (node (node (node (lf 1335431) (lf 1414164371814629418) (lf 3482023) (lf 1044917586049024008)) (node (lf 1695879) (lf 12175256455500754599946) (lf 3285391) (lf 747674509863337996)) (node (lf 2214846491) (lf 1558297154224275482) (lf 119852807929884) (lf 6125057710773940551712)) (node (lf 10994520702000933650442) (lf 1117020816129425608) (lf 128657490919482) (lf 10994520702000933650442))) (node (node (lf 10000375941) (lf 14161584323) (lf 3195173) (lf 8781370829800298774536)) (node (lf 14026940557) (lf 14027448523) (lf 9060122664) (lf 6125057704176870785044)) (node (lf 14966841503) (lf 1843297) (lf 15301296168) (lf 7674737335355692335136)) (node (lf 7449468967) (lf 16040911055) (lf 136352864600136) (lf 7449468967))) (node (node (lf 2751602697) (lf 56630687899719) (lf 3440955) (lf 127555697967112)) (node (lf 14161207443) (lf 123159329751184) (lf 1867915) (lf 8191291198819703324692)) (node (lf 2886000675) (lf 15369789603) (lf 125356539822132) (lf 1044949473765752868)) (node (lf 1466419) (lf 2023543) (lf 125358956036182) (lf 1466419))) (node (node (lf 9887580933094851559428) (lf 44535120437257) (lf 3342667) (lf 6051198665889813790732)) (node (lf 5972959255) (lf 48934106488855) (lf 4295393308) (lf 6494001593950499291158)) (node (lf 88858040197222780681601030) (lf 131407277777123) (lf 1117012562409111604) (lf 891817185730150462)) (node (lf 105015777091751) (lf 136905775456441) (lf 6493920521460625080328) (lf 105015777091751)))) (node (node (node (lf 1597587) (lf 35738356244535) (lf 3211529) (lf 7453178234893030866952)) (node (lf 7600842271574581133446) (lf 1053962173398212746) (lf 3252619) (lf 936825694213242892)) (node (lf 4228112411) (lf 122060489244874) (lf 1035947767908483100) (lf 1044925284241145888)) (node (lf 1400997) (lf 131407411962059) (lf 1867840) (lf 1400997))) (node (node (lf 13221798021) (lf 15235342531) (lf 3309863) (lf 738665111585325064)) (node (lf 11879587985) (lf 13893198023) (lf 9060401192) (lf 738671708655091732)) (node (lf 53328528777233) (lf 53332287299617) (lf 13422362664) (lf 1071944679627096096)) (node (lf 12819243183) (lf 663601) (lf 1117021363871088712) (lf 12819243183))) (node (node (lf 900799099506311300) (lf 8486430125394151096454) (lf 3440961) (lf 882780299661443080)) (node (lf 10000416900) (lf 1728707) (lf 136348502523990) (lf 6051252714582900473878)) (node (lf 11476983971) (lf 15772442787) (lf 13422362676) (lf 7674737338654227218470)) (node (lf 12282388643) (lf 7986798679) (lf 1035951066443415638) (lf 12282388643))) (node (node (lf 385041) (lf 110514274869385) (lf 3178841) (lf 828743704692031500)) (node (lf 5972860937) (lf 66526963769431) (lf 981884780365135900) (lf 7305703369191469744150)) (node (lf 127005875298467) (lf 131407277777095) (lf 125356540084278) (lf 936856480538820676)) (node (lf 135802102669479) (lf 16577847487) (lf 7674512142180183867400) (lf 135802102669479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9076626847213796245654) (lf 15973728446) (lf 6051207670890045292552)) (node (lf 1302673) (lf 128106595131529) (lf 3408225) (lf 7674512144379207122956)) (node (lf 85232590957989897410068490) (lf 66526963769417) (lf 15301345308) (lf 127555698081814)) (node (lf 26940786663461) (lf 8781695141208057757862) (lf 15033172026) (lf 127557308186704))) (node (node (lf 1409392645) (lf 175926223028256) (lf 3244303) (lf 6272613635771236352008)) (node (lf 3288473609) (lf 7449747535) (lf 3506553) (lf 828744804740546580)) (node (lf 12819112095) (lf 53332690034775) (lf 119852807651368) (lf 7231916398394055458848)) (node (lf 3288719399) (lf 130857656139946) (lf 125358956036160) (lf 3288719399))) (node (node (lf 581639) (lf 13490495683) (lf 3375413) (lf 7305703361494888349704)) (node (lf 1812127763) (lf 16040845519) (lf 15704612922) (lf 936849887495585812)) (node (lf 15033704606) (lf 123710025113761) (lf 119852807929896) (lf 7305703376888051138596)) (node (lf 12819226791) (lf 2023651) (lf 15302606938) (lf 12819226791))) (node (node (lf 221195) (lf 44535120453701) (lf 3178821) (lf 8191291192222633558024)) (node (lf 86871553228934) (lf 1720516) (lf 136355146457208) (lf 720658409657204758)) (node (lf 1351717) (lf 128108474179749) (lf 1867828) (lf 936845485422542896)) (node (lf 169328347742228) (lf 2023655) (lf 5534653800828964536328) (lf 169328347742228)))) (node (node (node (lf 1335429) (lf 16644513974) (lf 3318163) (lf 7305586267904576503816)) (node (lf 1433739) (lf 1044949476249731208) (lf 3539297) (lf 8781316788803793485836)) (node (lf 15944730714125) (lf 12691900407449987498056) (lf 1867804) (lf 936831191771381782)) (node (lf 1400875) (lf 128108608659657) (lf 119852807929914) (lf 1400875))) (node (node (lf 10000343173) (lf 5033746499) (lf 3277083) (lf 7674566185375712411656)) (node (lf 5436219409) (lf 6375989319) (lf 3416479) (lf 6493974571253223391252)) (node (lf 14966579355) (lf 15101321423) (lf 128655074705448) (lf 1044931881311010848)) (node (lf 4228243499) (lf 16040943847) (lf 119860189937736) (lf 4228243499))) (node (node (lf 1630343) (lf 15369543813) (lf 3359031) (lf 891813890416492552)) (node (lf 14161191059) (lf 123709085573321) (lf 109960223178824) (lf 891794095985967124)) (node (lf 1335331) (lf 15504023779) (lf 1035947767908483112) (lf 7674737337554715590692)) (node (lf 1450033) (lf 1859763) (lf 16644866168) (lf 1450033))) (node (node (lf 1269899) (lf 44535120453641) (lf 3227975) (lf 5534689831825006821388)) (node (lf 1543675913) (lf 1605780) (lf 119852807553052) (lf 6493992586751244533782)) (node (lf 15369281699) (lf 1892455) (lf 123151745466420) (lf 114361558040656)) (node (lf 105015777091763) (lf 206716307161176) (lf 5903624711100845686792) (lf 105015777091763)))) (node (node (node (lf 1204363) (lf 1414164371814629402) (lf 3514795) (lf 8781325793804024987656)) (node (lf 1433759) (lf 129207314768067) (lf 3309935) (lf 792710506137124876)) (node (lf 2214846487) (lf 1558295504352788506) (lf 15704178716) (lf 6493992592248802672672)) (node (lf 15771984035) (lf 128108541542600) (lf 13422362688) (lf 15771984035))) (node (node (lf 13221601413) (lf 15235326147) (lf 3162407) (lf 7305649318299359805448)) (node (lf 10805715081) (lf 14027448519) (lf 9060220968) (lf 6493992585651732906004)) (node (lf 1318945) (lf 53332690018385) (lf 119852807749672) (lf 891800693055733792)) (node (lf 7449600047) (lf 16040911023) (lf 1008916274136924232) (lf 7449600047))) (node (node (lf 4899282953) (lf 98530627489893313900199942) (lf 3350935) (lf 855758701897170952)) (node (lf 14161240211) (lf 1008921229322158224) (lf 1917067) (lf 1044949472692011028)) (node (lf 11208532131) (lf 15772475619) (lf 524340) (lf 7305703377987562766374)) (node (lf 3691421747) (lf 8121147495) (lf 1035947767908483158) (lf 3691421747))) (node (node (lf 1206973497100812292) (lf 48933166948361) (lf 3211601) (lf 6124985642184786214924)) (node (lf 5972877321) (lf 52232641372183) (lf 426012) (lf 7674593214670058078230)) (node (lf 88859811084653856798556166) (lf 128108608643271) (lf 125356539854902) (lf 936853182003937342)) (node (lf 105015777091735) (lf 16712122600) (lf 828743704423596040) (lf 105015777091735)))) (node (node (node (lf 1597603) (lf 12819292335) (lf 3195149) (lf 7674539163777948139528)) (node (lf 1187857) (lf 8634058124478159274122) (lf 3375481) (lf 1071933684510818316)) (node (lf 6375596059) (lf 122060489244826) (lf 1117012562409111580) (lf 6494001599448057430048)) (node (lf 1450149) (lf 131407411962027) (lf 16643981376) (lf 1450149))) (node (node (lf 1105927) (lf 14161633475) (lf 3326247) (lf 7305658325498614562824)) (node (lf 14027071633) (lf 14966972619) (lf 123154362794024) (lf 6494001592850987663380)) (node (lf 53330676293661) (lf 1585320401457315920) (lf 704552) (lf 7305658340891777351716)) (node (lf 16040468655) (lf 202317522141232) (lf 1867862) (lf 16040468655))) (node (node (lf 900799099506311300) (lf 1035937878814244998) (lf 3473729) (lf 7674737322161552801800)) (node (lf 3691175955) (lf 1728659) (lf 125358956437594) (lf 6125039690877872898070)) (node (lf 12013854883) (lf 8634112179769926238370) (lf 109956934729780) (lf 891803991590617126)) (node (lf 12282388627) (lf 7986667575) (lf 15705342038) (lf 12282388627))) (node (node (lf 647185) (lf 128107132035271) (lf 3359067) (lf 7010429357724455305228)) (node (lf 5972959241) (lf 6510288983) (lf 125356539822108) (lf 7674638250666331865110)) (node (lf 819750800901554310) (lf 131407277777063) (lf 128655074967606) (lf 127556502880324)) (node (lf 135802102669463) (lf 16040845503) (lf 666607517547266056) (lf 135802102669463))))))
set_option maxRecDepth 524288 in
private def p13083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbc030483185b60d1c18f870d089d20be0ce87f08da30d3c36841e581b20792368c38f06d1135e250844908a111360f1844d09520fba21dc1d703c50f7e0eb843a81c70f7c07144d580e601bc368437586ea0f4a00cc00b003205ca1e2c07300e2135c3f884d4878307040ae818085f30f041e282f882cb058c0b283d2867b055c0c0433986720cf4333482d817a20ae093809c905302f4094809c904f0b1413048258d1203dc337482384160fe2410c0bf01661a1a40fc071038602723d7c09b01160604007805e825b04b40e1822288bb1ebc22e481d85b60b9a40dc24b05dd115622a87af08a120661a883a488ef121c19f446988d211da40bc2db063d08660ec8218902b01b4059809c806f00dc03c4813807205ca0a4c0bf029105e612c817900b10c6e1ab83a481af0c6c06b481181721e4601987908e1b032c091810886b70d741ad433386220cca368c2db06411aa635480ef01fa1c32354c6a901ee1b42407c3e9080108f611e823b07a5065603481af04260652406c1bd1009202e1b7825e90131e64092800d01cd201e09280e6900b03040e9480380360372400c1e901d51ffe05c84b0893b1274006814c8ffb0d441b447fb826206f40fb82228883012c22047f9812e050a3fbc1bd0f1d106e05e82d282930d1c0a44135837a04d420d479b826a1e6a2fdc131009617ea3fac2c304c51e6e0e5879a8fe70b0c13047f186a20ea23f7c2310fdb0b0c12d479781761e5a3f5c2b704b51fa61be82628fcf02cc0a147e58462096a3f1c01f04a11f8611882628fa701dc3dcc1e904151e8e0fb8237826203aa0fcc4650f5203741b180cf07a607e41fa820e846b08dc11a83d28f4302dc258c02f029912b6064805b01cd125e06480e6892b00d43f0448d8fa60962233c04508cd0206022808088d7013c3d04003808e000a0c8c06903211166023845888cb00e43d14437809e1ee2149c2a508d505d60d6843680b3010402c4077808a05d2032c06500ed04160338104820f019c0834259808e0962035c06b0525095e023825682f701140bd4177808a05da03ac06500e90a56035829488c71194231444d88ca1132245c48d091512462588490890b121424b4483892a120a234c4ad08d110d625684348937011424d47b587c61ed23d4c0390f511e4e05f8792853301cc14c417f809a05fa14dc0730535060e0268182830301340c04185809a06120ccc07103310976027825c80c7012403140e78096039a02fc04900bd035e03780d6821301bc084425f809e097a130c04f04c11e7e11c879e8f9f02ec3e745fb83961f322f4c5fb021e17a21adc35b00411f86059807980da01e2075c04b01d50396025812501c91f7e01680b10299098e027826288eb02fc169445788ae11d23d5c0310f551106092809c832b11040ca47dd809200c402f47db80621e623dcc28100bd106e06082b901390396072800d0f7105e63e2841a810305e4040449b835a126a255c0710372027214ec0730539108e0208081084612ac20d80590002119a14fc073053d1f0e02681bb01391ef604581d288d701041378258885710ac04044678f7a05da207c46b0956119c122440d807203720bcc40f02f1001e00380810f861032222c485088903a602580e88fb3012c09980e68faf012c064812501cd11ce22b8472884b109404044a3894608a23e5c1570f9506461098190862b0b64193831488f3025c23c44af80d20642229c4af08a511e604381d2884311e422b84208947128c22e405b810e024402d47d5809603240744481895e1202252c1d10449128e25284a2885310a4040445183b2078a20cc41908a11f460ec81e08f9b0aec04e449d809604c40fb80e48327064c220c0810f86110222cc15506e205ea21ec4b108a110ee0f0845907e10176017805c883f12b420f443780d201140aa87d1032610e4208c4ad0881103e3e6843a881711cc04084110855000e21b843d0816103c20d84710005109e21380808007000c02c446f893a11ba3e9c43d090a11c23e8c15502ed1f3e018879680b700bc02d47cd893a109a001c00304b11f2e0e3804d03ea05fa217c495085d1f2614382e68f831f0421b47c7895610da3e2c4ab08d51f0e2568424821b01bc08647c18956106a3dfc40f08791ef621e8081081e10a224dc15502e901860248060882b105424d47bb809e08c412f428580660a123dcc0b700b51ede161834882c3057c0b083d28f6b0e441fb47b38206044222cc4a1089312bc224444f85b60ba220bc48b082e1184113444b82b2008220cc41908b1104e258844e83db112c113841308b9038e07181ec8f630f84201442d882e10b223fc4b108fd11ee258847a886310c43d7c4a508951eb600d801d06bd122625184a509111eae02480b900b51ea606680dc8f1b08e43c647a780e60af411c829e8f4b032406e47a381ba006c0b94145811602640a2425b809e096a02ec049016e01723d0c25d07030ddc1c083d282b305640ad83d28f3f013c15e825a8f3b013c1fb83e304c51e6e163809c8f3302dc0a6c04900b5051e0a68087028d1e5e024828900bd1e561f083f88f270d1c15c82d68f230124143805e8f1f02f40e9478d80e60af414c42cf80e608cc1674285809202ec142805c859f0ad414c410b859e0b4404e40d781ae042a3c5c2dd05be00823c4c2cb0b95) (ReplayFast.packedGroup 6 0x138e1c484a088bb117411444dd802205ca244c34509120fca26cc17106d9135e091809c899f05740e08198897f022404381990036042225ec3e10809065608e819484a70abc12944b5816e018a22cc02900c906be0de882c832306bc0c8436b855a0a520d8c1b108b1057e0af836a85af0a8c16b44b3837e1e3a24ec0d1107905260948148886f02e424e412f817210da06bc12f01ad00061b88000891f0b1c0e2809c88d311a431c818b0e9111a60c381890c910e361c683f6881f06ec0c2440b803600340b9436b83e2060a001c35106d5000600080028687055435c43378172074a16bc22d052909761be825c848b12d40c582d68447203c11140c7886a10e2015c27300560a9411580c7081e20ea063c2730056028c17f824508d20b32003c067018e046c003425380ce011c178811f081620ea06fc06300c2022c008825a81630dc4058403f807e094c13280df04e2012c13783430e1d037e025804904ca184c13680de853f0c7c14f403f807e03bc01f80f1066d106e11483450916118219dc3c907a2082219bc049007e03b431882f3812202140a14253807e094c077804f04ca012c385827906861c2216bc1890e8d0b26078860e84a700fc024804f0096183c0788660844f0f241744121879a0bb206fc3430c2102560a8807680a70f641f7403f81be0c9404a82d7044e00fc029812106920244042814b0675048619282650692133a029c04f00920c94025865f0cc2183c19b82f30692136201fc04f009600fc247805304f21c243b182f30979014e027832500961c2c1a48615059100fe026804b002a0abc20d826b04e209bc3be87610e1e1d9c376812105ee029c0c587530966014c0a8883f04a600fa25ec18b0979089e0278227097e09c4269c26f0da5089e0278049044e17e2262c26f0edd0ce613c8768812b037c1928265012a0d2c19c441b84e2106a19cc26510820ce426284cf0677012c02486310cca184c19d82f709b11316025826f04e2138c39c433984ca21040278339099e134c3c04339864a013c02580490c5a198419c860f05e6136220dc26f0f0d025604a8091010a052c20d834888cf055423340df81be0dce009800901b90be617c8372891f013c026875f091e1d7206fc0df009e01242fc82d7097f1b3413c86ce85af09941a140df85ae09c436d82d701be0994262884104d609bc36584bf09ba1aea25fc04d0d82062425f44c584ca0b5c138826f098a1b4c02583470d5a03cc35944c58daa0d0e04a808505a50b5e024860104ca0b5c26785fe85af012402585ed05ae17bc07a85fe85af0d1c113c5ff04da17f206fc335044e135c165834304ca0254042804905ae199201fc1a7007e10a43df80df00ed0d0e16582650dd209c426283f3094e122c1a18095010a012c16b84e381e61c3a262c6e904e209ac33584e3059609941138095010a013400a82d70ec21df4376875303121312376c36710251ba611384d70596099404a8085009e1bb2335c66b0dd11bb616b87808dd3089c26b804f0f0519ae13882cb04ca025404282d70f0d138e1658265012a021427182d70dad0e2622481e6870f0e241e3838689c70b2c1328095010a013c27182d70d99138e165826504d6210436584e3044e0e6a30ac091010a052a271c04d0d820d9c35d8189097513761b3884289af0c1c17d84dc83db08bc14a417989ae0fca070c1ed08a10006002800102f1037e07080df000d132e1f083f6844f089c146c20b0f29089e2658227051a0f9425d83f7012202140a5809300120054427818903161d2c0b98393108e074c39644cb844e0a340498091010a01340248009002a19141f083f7029618c4423839303a619340b9863d030e2122113c28d044e0244042814b09a60244042814b009218c404988490596132c0e984db83a21932269c04f009609bc38582c981e61cda146c227099e0b240278049051a0e4c26944d183a208a225bc2f50dd912d639f818d0ead123e027804d009209b413c863e890f061c0c4864c844f0244042814b009601241138487091e12d407a861109a2185225ac48f07c2012431784d107ed123e02580f701fe1b9426886e8890f121c247873909a21cea247c04b01e61c3c2688710890f012433284d10cd5089e3ca820b012202140a583e101260124004801502e6136c271874b044e19943188849030e20143264227809a012c0c484bf096e12d442483430dce121c24780ef0892118c0f1822703aa086c104474b80960124379863d01e61c6a271c091010a052c26d8009002a05cc42884e30e95214e0c580fd0d6d1d2e04a8093010a01240e982d50e96062c31d4851897e0bfc25e44e38312061c271464b8c1603c42fa44e3812a024c042804903a60b5432544db909e136c17f84e2909f013402580490c8a1be4079872289a30254042884e899f134426c8309099d134617f830309a1213e1c982d6909b0bd4267484b8ca603d43064849897e050425b484789a205042644845812602140e94843801200540b94841812a021416b483f834e119a001c00302ed20f609580e6907708ac1348256816306d40bb402d805a02c241cc78b05d50976162825c906f1cbc0c58724846708cc14c46bd87d2100a120c24107a51ae60d6817a821b0c44081810d0c3d02c6058805e8d471ae435e82f50d4520d61f384009067)) (q (ReplayFast.packedGroup 6 0xaca0bdc1a3003a1fd4341882d02a619dc1b8804501a219c403380b9023a10a43df81e9068605ec040867902a206c40cd867483470ac415681a4820f0f9c34780d10ce204740a98677008a035406980b900360f4c1ab81990cf205541098107095d05fe00e82a10535041e03380b9018a110c208842f084a041c15882ad06221a0c3d3868482a710dc0a940eb815a03aa0a9c01b02fd02e605c81a3003605fc05c81530d1e06dc13e41538172068c00d8152835b0dd434640b98cee06cc33f81a70cf602b400b81a3035a02e42f28013035e19cc07f8688835b19dc0da868f035a19e40d1801b07620662238c27f0fd5110605680e684a703fc33941ff83be03540ff406385120304031419f837e1f320bac0070bca19dc0ba8189033e19d20bac67706de1e3c0dc81750cf104ae05d8062815b02b4339812b0cfe04c411dc2530cdd04ae056867304a619bc099812b0d1502b6003823a815302a405684408337066c33d446d82ca06621c2c35707420e12233c0ab014e110633980070bc909f613e867e847708ec2f242d3800e19cc129c0f50d11054e0a9818082571a240438097047617940038673029a03d4007866f0cfa04ac33b81fb02fd04ae344823b0bca001c33980f50cde04ac338808703661a3407f85e50f221a04031828105121a0c34380ad04a508ee344882501fe0494339407784760bb2023c14d0bc9002e05e8440800f1a34236868300161a3c1698689000e0abc152868b0d0e0a243c94007816e1e44340848d0cee002c347804708ce20ec00384710cde1efc07281e90fb601dc33a446d850212d203bc15100ee061c169c4b30cf508ae13282d283d7034c39d41ab8f8201620d2c68504721a0a0a9c37f0d1902e602480b9013904b61388688815f0a1c3564047834606940d381ab0cf219dc41f868e80470eec33d4007891a19dc0d380b7008e1e44344868104561f6c3cc80630cea008c1448151030e1a1c15280af0f66001c23684710ce2104421a87bf00ee07a40f5867f02a604b433c448d80161a3c0e4837f0302003c3cc400b8756002c33784ab091a19ea255c8110d020ac42338689107611c43df87ab0cea12ac0dd878e895719dc0da837102a205ec0f587f70cfd123605b806305121232005c0b700161a1c144806280171a3c05b81250cba19ec3cc800b0956026c3c744ab80921f0c2558677023219e232ec3bb0d1d12361dd868688cf119c404866e88cf0bd4344445584da1a2221bc1fb0cf909f60fa867c806708bc11686830d0209f4019421780d2119a0d8c18703161a3433a85e507761f3c343416b815e06d40c5826f0001044e08980ea82331a34261826510221a0414082890d061a641b8822b091a204434080b900d206d4022837103620ac411581e901ca19cc33e84370cfe018c132828904b20464343415382a605ac2578455042d0dd61bd837484cf099c32e826f0ef9099e133826b0cc918ae399862b01ee1b8a319c0f701fa03fc3504539858a098a278c8370c65139e2738141027613aa273c539027213c2019c03300bd130e05c80628983130c42d84c089cb139442d84e68d5f04e406d86ae823311cc08c485d83a6068242dc07100e61fc226cc24f09b11f7605b87dc87bf0f6c1ef4177834e05da3f1c357074d1d3e10083d28e7f080c10381310e7e039a31dc63b04e21d3a364c00f0fc5183e16386c880870f9c1d783848083010402180470c1d216608d81150c09055e0ab8812826b1ae409a87b090af00ec17340a18872107c05040018562000208cc119015a10aa42ac3b9058e1012429c1c50331212e1a480bf06951be60c586f88e0b212c07f80f30e091b4636880ff01e61c02368c8530c1507f60fe80ff0da1214e07a864c83fb18f407a8606830b06140c081fd02c1214604482d29093033406e484782b2204a421c2bf046517b607a85ec90830ba416f80e6907f05741bf818086f307c40fe837907a520f6043809905a520b609980ea8d330a9c1588698838305740e0817e84730af411c826285670acc1d6431f86560c7a091c1c9030904260918109002620520c1c1610305203e038806d03411ece15282f510751e1e05b834c84af0aa411782568de70d441d346d181e61bca22cc24b0da1085e0ec8216824304841b640a1814211623c1c18910a50f8e1f1838c88bb1174228476987c210040e584bc876f0f9c1db84028ec71ecc218c43108a11b9e0ec844d81b61132364c1bf10511ace364865301de1c12356c03300c10da61a9824906d107fe0ff83d281f303e435985ff01e61ab207cc6310c2603e4373463181da03bc31847578386066211fc23f05311d2e0e381808e930fac38883d28b6f0c2c2db473f840e1cee06a83d28e2307740ef8020899307240c040cd819a033c1e9419582aa065225cc03f0992074425c45db860a176a300c1410c011c3611e82628e130e4c26546ed87560c9435c42d587ce100a0a5c0bf0296026416a455f84361ec223bc14104510c9e165855c85fb0bf42af4315862a0c9c23b46db857e1b6a374c30905fe157a2dbc305061a16da36dc2c10d711b5601d82508d730f842004241847e0902335c0b500f119261f1838a8aef11440f181d70aed138e27183ee8c7304ec283462d8e1a0d2a240c03f099111de24084768947128c1f7461587ce0e2a300c48b0689) (q (ReplayFast.packedGroup 6 0x63c10a407b80f60f641e183d50806086c2c785a100fe17540e8822508b6114c10a818f0de6176203dc07b07b2176203fc3d90a8d01ee1ec83d7075e175a00ec01d00220372035c6b300d61a9c07e860c80d703dc07885f680c7099c13a866080bf1c14315405583ae1132023c3cf078e080a003c1cb105500160038004802f05840c04007800e19cc00b823a808b0a041c187af04c100ce144812a80470d441b640058bca001405680e71049005e0028440801703040cf4005800a19bc16988250bc90016002800b0d1e072433b8017038a19e40068089037e19ec011849b03d203aa011c18b008d005e002800b0d1e072433b80d10ce2072c33f81c50cf2084c0aa80b9004610e2005c00b000a0344338806701aa034c05c80170cf606e40dd86790cee00cc02a81190bca1a3402283810d05011633b80450562109405281750ce501560198439000a005c33d81bb0cee01140688671037219e40aa800b00ce02e40d1842500be1a0c058811900aa179202fc00501360074131403381a219c400280170cf606f433f81b90cf2084c0dd867702aa02e4011c411095d005e00b86770cfa07ec07540178362007400b82a705621a1c34184710d19005e233800d002e17941dd868d0f2e1a1a00bc00b01a219c403380b9000a026c00e80ad002e1a0c1b888010101005e131825b06de0994211400b800a026c04480d10ce2035406980b9003a004c00b807b023e045408e868b0ce619fc3cd8007035e071c34785e50cf619dc0c5806b0d0604b40004005802e004c0568005013a017c339882100661a3c005802280bf017c34180a90d0a00cc3478153003a018c15381a302fe1a1c1ab84710085018e0688671022a018c019868f002e004c0568005013a027c0a98677008a019c05c8429090a0eb2031c05f0d0602a4342836f0471017e019868f00be005c00980ad000a027404f807f0cfe054c33b80d10ce202e41b882b100c502a6019868f00be005c00980ad000a027404f807f0cfe054c33b80d10ce202e415680a90d060dc4031c0ab0ce6045403140ab813e001c410845500021792054c00501aa034c00e806b84c60f9c1e983770d19018e033808103d208da019c05f002e004c0568005013a027c03f867f02a619dc02280d10ce2019c06a80d30172007400d83fd07fe0f4c345811f00661a1415583130856115c03181990cf2085c1b783b880c70d5c083405f802e004c002807f0cfe054c33b80d501a60074346805f0d0611ac14085e50d12062c33d81af04a5017e03f867f02a619dc031805f0d1d018e00e80d101a603540028017002602b404e81530cee1a341ba8105013e01fc33f80450ce2019c05c83fd07a60ffc345811f0856115c0bd868500670e7414f400580fe19fc0a98677008a0344338806701720a84031800500661a0c055805f8362017a019c00502a619dc03182a1011601fc33f804501a219c403380b905860af4162868b0d0a1a3c08f83130856115c1b580330bca062c02fc67d0ff619ea002c1530cee018c068867101aa001434182c3057a0b1434583230d0a047c189806b0aa10016054868702a619dc03180050cf20a8402280d10ce2019c05c805f01571a3c16382c10d161a1408f8313045e10ac22b829480bf055415080d10ce202e400680b106e210fc10b8473023e017c345822f057e1a12054c063000a19e4150808b00fe19fc0a9867701a219c405c8017056e17ec15c86830d1e1a2c1b8811f042d018e03f867f02a619dc068867101aa02a406286870d1e0adc15c82b50d061a2c191868506e20c4c08980630bca029c052867b0ce61a2417881750bad018e33880a90d0e0ad434282b90d160c4c15b868f000e19cc055867b027a018c1c3413d8cee02a434382b70d060dc42a741138362203433d400580fe19fc002867d03ee044a002c2a10116054c33b804501a219c403380b9001a10a4213842b0f7e11bc22b813d0d1e064415e82b50d061a1c1b8805f000a02c40d881d30cf5017e150808b04b20a4c02f419181a219c403380b90542054c33b80450856115c09e801b00d6066202fc5e504ca017a035c6850542019c05c80450856115c40c819106261a2c1618683045e01aa0c8c2a1003a003414a822f045a1a0c340825104f61a3209ec2a1058a0b1c16086830d1605ec342407f82a619dc02280d10ce2019c05c811d00fe031409e82a1058a0b1c160842b0d061a2c342845702f70c4c0f6413d80fe035406981ad003a01fc0bd80c501a219c403380b9023a054c33b804501a603540828429088a006c09e81990cf205540c8413d808a0fec1e9839f027905ee03f80c501a219c403380b9023a054c33b8045003a034c06a81050856115c345817b0d0a0c4c083c295045e041a0bdc671053e01141d0813d832a19e2082c1050d160abc083c5390d05041629c8683020a0aa4342410587720e741fd83d2818b004c00b80ad013e02a404e82bb0d0d01fe0688671023a054c33b80b9018a004c00b80ad0d1e041c04f80a9013a1a1c15b82b90d061a2c1b8807f09260aca03fc0a90d0e0ae434582b50d0a0c4c03f842f090604141948335027a051433941078d1e041c068867100ce02e408e81530cee01140d1842b08ae10a4242801d02f61a2c0cd83710d061a3411c825f08e21a1413d868706260b5c340419b8172) (ReplayFast.packedGroup 6 0x162a023c1c107da0b5c125836d079a0bac108804685af170c18085b2857b09141608636812703441d783e70322024c11941cb83960c1c17e41cb8ade0c042b041c181c60af400180d3038101c61a8807103950af6071808f8006008c1f682bc80e30df43c6881880db01c40368083011e21720a6c14d10650b4e42d809c859b088413e41cd843e0732111c3e904460822160c2450c7e061c32341c786ae071a0e0c35107ce0ebc0e081c6813b0ecc1d8809c82cb05940e2429185221fc20e0c6f310320e3c0e08384857f000c01182bd84960e620a6c7a1057a0532087c1d1094502461f383570122043c0c842b3856616c2111c7d9080902ae24a80ab069905ae34f86970bd61a7434d816b0d29050604c8222810b050404242bd85a20d32130c1b102860d320bac17504c108361e8820c856f1e242da42b58eee195c137877485670e5411442b18be2061c2f942ad8c9a1d9c13787648487090c15640d38382034c37942af807a0942156c76b098a194a0dcc1b9090e18f40c5874c83731d6c0dc8744855718f43a9826f0ea10aa6154864304da18fa154c27104f21d72151c6450ebe09bc3b0424384861944136864e848709c419c42298caa1dc4137876c841b0f3c12141db8fe6209c35c417d82fa1cfa090c1b10fcd04060908171045103a61e588530256100a071c0e301d20c142bf40e981c60c3418283db07da16e407483f10942112410685690876036407882ef00d60a1c38340e381c614bc2bc83f30952118c253842d09421124280813903b604042b440e387b60fbc24f8413094211242b480e30875040606d81e7031a0402150c2a1027218e42d540278146009a02ac3db00a900060da8000818f031c0b642a18a0e050429040e381b6145c28580e30a050a7e06d84fe83270f240c9429b85ca0f4a14ac30b0bb503a607487d505be0ba2149c24d026700e41774131826604c4202427f8a721fd4200426782660822075c3e904ce100c0e48208812f092413f4047878e0f3c1e680eb0192039c04b8131008d09fe1a7824f04fd011e1aa8181008d0a260dd8184845b0fa4110822c84ff081c113427d843e027213ac85705d102e615b80b882170cc40854273843a0f4a107c20f0ee5071e0e3831a84cf2154201425d86fe03541044259840e0ba2129c2db089e0c7c195862c84770744040423787ce0ebc204422f811602640a141a38346100a0fec1fd045e1c6c07b86dc845f07f4311422d86621012003c3e1000e1ae20c9c3cd07a2064a0dbc0070801002600481b68453002441c41a38012068a0d9c0090365001e00480068233002408c419f8012067a005c0090015089e0048748826b002409a421d80121c4210bc00910510856004881e835f00240d742138012205204ec0090139042e004810a80430024010420780121e2a102c13f09a107ae0e881db827208a20e3c79f0715038609c80db01c107160cc88530386100a0bdc3d300120d6a049c32b080102461d78834810b105c1a2405f83ea0702026c1eb01cd012e14182ee8093092c011403f8d7e17d40c486b6802711a43a08759031a1902004c009002612ec024803f0c7a0244422864c807f00fc25d818b108a081201fc0130976024c026884f0e8a1e3c048875a802b18240c3860680270bcc01f4009802a004c00481c502e500fe009808500be012c0248015038e00fc0bd81da838f211425d804d00960124027c0a90da203fc07a81fd030e182201fc81307260842009c845097600fc0e3804f00960124009820703a2182c4268646840f12ec024801309b6071a009c4bb0026081c10980ef0972081420686c48427013402586f90e01081e25d81c703a203dc07f804b05e61b82102c4bb009a081407b874d03121d6a102c04d00961bbc101c1890de907e611383f6810b013402484bb012602140e981c70096074417986d109e107b6188829883b7012c02486330c0a03c42f74091809a01240c681870c89017e0488085009601240a1805e83af0d5c0e5c3af0c29071e24084cd038b0dcc40d41b9831a1912095c1c3025506de06682e5023106ce03784d6821f0f4c03ac319057e08fa032c2a3059a10840324027804e043c03a41b1869a04a41a44007880a0d2c003834882f30c140bc411790b2186408b8602835b03dc39e41a581ee1c8a0d1c071091d067e201860f0809066e0b387d0832b087c1db419381720e2a0c8c3af063501fe1d786bd00fe1f8a0bfc2c1053105ee31980fb0bd905d615b87b682c309fc12e405984ca0162088c10301b610c408841559096050c1a541538332068209ec4bf034104b626c884882570f2c1e8846c800f02fc003404386ae010a091c03903f1047e078863080ef08c403b411d816600da08cc0390895045606e803b1039018e031826704e209b4134865a80c7018c08a827704e6197a08ac77904f21962031c0630ef5044e09f841a81c708740ed80e281ab039c06480d505d1001e15d800680c7018c3c0410782b60d8c409410586ae0d640cc406980d2064a075c205040e071c00b407f843601fa069c37f024503461f3832f076a1002062c3dd08f6124417c40b9847a096a058c0890ff102b615a8298815700d43354079806a01e2054c0a9015618a40c4871e815706340c3862481531c5c311818b0e2902960188060810304e406d845c80ff)))) (q (q (ReplayFast.packedGroup 6 0x1ec088811590b60532088c3f1094211243e88594821316140ec83f10942112412281e0810704242dd8111022a13840a681b10526020a08ac0490bc104462f181098b5e1c242e340df859611dc3008460816f09940d540b3817203d407f861681630dfc264407980f205ca046c2310da901e600f835d00f1020e0b9815b00f3065c1d3817f075101de106821c80d70a0406f406785de00bc038405d80ba1fb2032c3e10479017616187f507221e72014c35706fa1e341d2401b80ca01740a3822f0052006c26583e1097a0d1c10f806280cb051c22782ef064608bc014801b05d202c40948213004e050c05f81f900020f341d283a9033a01941cb402980ee096a00dc00100360644117847500521f744178211056500a60a38253026e05e4014851280cb00040a3834904c20fec04180b3017a06840cb839f025a09f417440298ad61724088858c8037051c00d8073000200a41cc80650126008a032c19d02de0d9c379827d02021ea41ba4029845e051c00087fd04a608ca00dc147073612d410885b10caa1db4114826b04e220c4167877e802b06bc0cf40018002051c00a82ef05d200f41e482dd05be006c1308083034e04ec128401b828e0d1c0aa808d05f100560008147002a0d1c0aa801b10790056000803900e208bc05b8015003708542324015803a096c36a8365025a05dc1f480e302790006058822f028e042400084d5102e0cb410b82130342113c0cc801b0229000600a800100f202c40a3826100e202f40078152802b000403c80b1028e0d1c0388155001e0664014400180f202c40a38001068e05540928127050a0054267802988f2068200ac80503420664007801b01ba0ba401483c90676208a000c079045e02c40848147066a0a7405b8015049a0d24130809f017a0684267819900361f6406e8001005308440354001849609940bc87b507721f84009853f09e6019c2b480db000a1a8c01480650db21b3436080010bf9019e35485e90c39005605b8079045e051c0bc87e5027a08440a4826109960f8405e821f03420ba42678067002a06e209ec795048616f205bc0b7028d01e60598079006e0bba084c1b3021202f409e4149824a1f5c420413b8b9a047e1e2814c821b0c34086411d861a04740868215008d047618285de821b0c142d640ef83a2141a01fc39f0771004e0dc82bd02760c3c23e87c504ae004a00ac03f023e03bc0788014807f00fc158818d03161ad205bc0b704c103be08f864a81db0df43f686b8819f06fc0de402b80561cb438080ed0d89031e0d286de817318d40d686ea811f1c7439281870e5d01c606782ee80cf019c29e820b011e0b6c117823f017202c41e483f707a203540aa8403041205241bf806305ae0f0436487f10771019e29e806705ce0bbc03880c7024e02e40aa814900c5031e03382ef019e0b9c1e483f907ee0f341a6834b05720ffc10581f5032613641cb406787c20fe43d183f7043e0ba422783f90d5a13b429e80f9023a1fdc093820b004e02e40aa814303d207d40a4808307fe0434156816b00ce093c1cb406781de0b741038251029e0d9c03380950052031a086c30306320b242a3810d0a61087e01d801d01ba1b541b080cc81d7022410f809d01d5053612582ea80e300bc0a6404380e2010a080c2d5020109be0b3817883cf036c0f3426d84960e3c3fe42158496206c01c80ce84070d4c1b641a5834a1892067c0dd019e0b9a0d1c2150345072616983b8831f063c148831683530dfc0e4833c8277080c0dc411b801e200a077c2a90545035e06d813b0ec5019e155863b04f209b431b40278652132c1c880b9028e02c4117878f096a11d416f8261069216c43ec80d7004e0c6403380ef0e1609bc387406789a61b3a013c2f3004e199430880f10bf9009e020809f0656019c16482ad0c2617fc330811b054a009c21283bb035219b41ff82b4804f107c01342c984da0b242fc42f3800a0bcc2f5432b8c4209b430d40b985ba0f441e480b904b60b0c1a4814486530f241c6432390860b3c1a441a782e205bc010417784160f941084095834e061c04a40a182a202840c3817686370df441342c187be09160b380468407080c122831b030e0b0417a8608863718dc17a8606848b09140c6818b096d04a609381290979047e07e878301ee1a9207cc0f90c660c6c08f80fb0c090c6e31985ed0bdd0bf63af81870ea100ae17e86fd0dfe1a4401586fa85fb03d418d423d847a09fa101c2fd05ea1bbc101860a863f0a2c1a482c30e190c6e39586930e4e00ac394404f809e06e218cc0fd04f203dc35541c7875e071a188c09b0f790a661208298817702ec3c341bd837a1ec217ec2c10e8d0be60a481b685e703c42f3425f80ee097a178c2e505150bae16a827d05cd0b5e3a584c90f610b561aa816f06d909f61e684d9040d03161d580c4844f0f941fc41c187a2077c13a80dd05d101de00e807681cf01343d680e68363007c26e417d85060b9a0bcc0470ace011c28785bf02f2162202ac50f0ace15ec02a85be813b08b41f4809d08021af4197827c82f3036c0bc416386ae089a074c7df006e0a2a02ac30500a9028e0b180e880db0ebc16a4047808e01b41a7836d03820fb426c8249043a0fac1a7821102fa025a047c83d036101960518064808f023c023808f0ba20f5c2b485110dce) (q (ReplayFast.packedGroup 6 0x2e03c800b00ee0082001c04700ae076400a8083009a00f4031835100be00e426c800302ce014c01f81e10892116c23b401580ae011c0ec804b007a018c02f805505b20054014844703c61f4406c81670202024c15f402980aa0b64025803d00c6015c08180150052111c0cd804880530134014807e8153044419940978cc60c4c333406d828e0a84054806c81230fa41394003812e000c02482bf02c6034a039c073001501fe048831480f301e403f800a807f014c0e8803e817300e417440b3816602e438980f30cd902ee15c8332803700e400d40b584e2049a056c277024d02ae1658126814709a4093409d84aa049a048c2fb024d002e190800a80ff0a5c005407985c2002a03bc2e3001501d61c880ec80db13cc294855301ae14d2014c029056d018e01485ce80bf00a42724057805215aa02ac0290b89014e014859e809b00a42e5404b8052144a023c0290b1900fe0148544807b00a42e9403985b6002a014c039007a00a41a8885b07da03140234039807a0454014c055005201fc250844902f2066c2c44029807200f41f6802910b60d440a680c4805300e42ad84fb00fe12a423181eb005100e601c81350aa900e60bc803d00a600e201ec17902ce038c03f84a108920492014c4ed0a4605e40b3802900fe128422481e6805300a42608039829a011a014c1350a59006e18e800a801f205c0054007846209ec076400180021e54265801b000e1ae43d8800f00320f843e5880d065e06c401480390216070c0e6820a807304cc0b9815903260e5a014c283055d006e00084cb06ce05c40384007801e0004265800700360f8c3848367033a00a43f8807505cd00a615d88510771006e265801b072e0ebc2e6401b800e0cc400087950996003c0d881610032094c1f087b502160a0c05683b3005200e400d4029801e012c26540078696003c15d800102520d1c05f8769000e00641f181c8801f003c00084cb005206c402e812d0d7100a61f1870903b5003e0078013000200f426583670002094c03c85cc8027018c1458126801f000426587db0f9e0d32000c001001e030405e834c801f000406781d280030f844078013034200040db833100ad000605d800105a2132c00981a1101e0224043808b0f2a001c1058029072e02fc1f0800f0f62215401f8023009a017a007c3970f46003c02fc21f01f100a61f08029012201b41ff805f03260592036c3e104ba1ec2014c1dd03de01b40cc4001802600043ca820b03420f84014807703820c7a03bc12702ea018a014c7b5024e0344265825307c2018c1be802906ee0e0c3d8819302560f4a00dc0e700ee082a009c80f000e0cbc00980b50456006a03bc07701d5006e0038331002602d41f082f909961f7c3ca81270726082c3da809d0156039c07c401382420d32000c28d045a094c2658001024e1ed419a832301aa06841e0812704f60e4c05783ed0026150a000c28d04ca0f841168349065e06840d180890fca132c3ca8001020a013400d83af06fe0ffc051820880371ec40fa86488003132c14680af07c208b41a4832f0342068c061828d06920cbc1f0822d0346022400084cb04ca0d241298397023a0ffc00d40df846a1b52041c2530015014e42d8018808f0fb4086805301c60d44023817102de020c424810907320dec0ce83a68107216c12c4047808e014e09381350aaa15f418080530942112414f857680f70f941fb40438492093c10e400b8106002c2e4804301be036c186807b04de138a06fc00b0aea0c340218559027201ec2ac810f0a4d010e09b800b0a3e037c021851a826f002c132851d04be145412a839904221db206fc4f9026e04ea005c00b01bd04ee09a858081bf166c09e813b027a020c27781d10612037a09dc13f01060b2c09d85c90282044c0e8854082830b2c17d8547027e08140e8845f08c2105424583bf0dda0d0209ec5a50b0e14642b2823b0a9504ee1658307091104de16084fc826b05e40b383df0acd04b616287e8824f165c2c1855d0a7a08ec28640c5818a0fa4023804302de0e64103836904e504962b487d10b15047640c8843046605042034111880a0b1c20140d381a60e641f381c682130fb410740e187d208841338404812f09241014043808601fc2508449008e059c3e8809710b6131a04bc04702de059c021807f0942112413e834f07d6025c1e983d103aa0794176404388b20d3c02383eb00fe129c24580430aca072c193816f067e0c942b483c5038e08dc13e874e80870fac021856880ff0fc41f9811d07b20f0c1ea80e1021201b410d80430b4616442a484a5083201fa021c06d01a2094c1d788190086080414c410987e20f5c1ec85c081c30fc41f983d707b2038418585dc81c30fcc14a83f3023a09b42db40c582e2011a02bc32f0345005621e847f0206063c10c400f85aa008c3ab400b801e015c26f83e108f20c4400a800b0699015e00785a70a9a074404185710baa099418180570c9a12d441986af0a35002e0058134801f0f8c00785a90a9e07442b9851d0102164a007c083001e14dc2a3830304aa149c277853301b60384228821b088e12f43d883250189003e041826503b6003c2d081d10ada1454040858e801f020c02b826506060954330802d014a1ab403084c30046003c1f081c50341020e04185c70ac601ec084804702ce) (ReplayFast.packedGroup 5 0x1840148146802f001c00280170052003c3088147003e18ba007c03f0faa03240f98497093a1f640bb80990c3e003c04b824103d9007e07a8664802f001408f8465002e00143d0802f0ffe047c1a6807105420a1c0474017807e001400b84b10116022402d87a1069a012c0fa8047030a00e41998044802f0014003811f007e055c02f8669004a005c01f815f0782007c044809b0e1a03a40d0401f807e00140c08185003e00b202fc665007e06ec02f81fb0c221e3c030c0f50c5d017e023840e8007033c001405d80ba000a02cc0750005015e1f1800280ab01940014027804e000a029c1290005014636d8002809b1ae40014045897a000a01ec7b1000500c61fb8002804b0fd4001401987ca000a00bc391000500261c98002800f001c025807b0005001e0018007000a00fc1c88009009600c40fd801700a20c440dd828903020b9400f803c802f1d9c07b86fe80130014004818900060e4c23280168013000c1c98007001214a41c4845b09320efc1d5853b0abe0892004c03f004a05440048433086a1f1c20e805900fa1f4a004c151004a05b2003c007000a002401f80170f72006200bc753002e03dc3eb86f08033062c0538025016e025200bc75301fe1c62004c0030e120144002803f102600640d8840b02b605dc08c800905e20a3c1c8827e800f000c0028709000e055c0184007800a005c0c687550e86011400f8247000d01160018391007e0fd43a98045030607ec07b86f0802f001400b8010808b0144016c27f05e1005e0018391007e0fd40288031002e0b9c00982dd04fd005e01d82e5002e0224130802c80631d8407f80f70e421f5c37b402d89ce1e940a3873901ee1b92008c4cb0005001e0018051007e06343aa874307ea0e440c0815f0026026c38640058006132c00282ef050e17f417482df0da6001c35880f7100e1aaa003c00505de0a1c2fe80ff0da5001636b86d3000a001c36680b5015e17f2003c0050f76000c36b8007000b1b4c36580ad0bfa018402686c30dae1b4c36580ad0bfa00b400280a30d9a0114360801100621aec40580a0809b1b2c36b86d3015a17f405186cd025e0044188825a8097082c01f40498f2a000a01fc0030ede089c01f86c70faa1c0c07a80f70ca21e84398403f81f603f407887310ca20394381401b800600e417382470f6a017411c801a802b1fbc00a4001800600042b28557028e00fc3da86e907c202ac042821b08060ebc2b4403f807e000c00085650dd2000c0008565027202ac08981d10a4a14ac00181db013a1cda023c7b5000500fe00187090acd00f6131801280530004001402180de01ca00ac79f0035))) (q (ReplayFast.packedGroup 4 0x32c005814700a20e741d182cd013e07f405982a7002e150c0a381690542031c0c481b5022e01a43134015872e00540eb4023802200e400c82e700420d84021829a800f012401b8497002200a400c8007007a0b74172803f009620340918011006600c401480230296013c2a1404b802201340968067002500fe19980bb00ba022c2588012807b01240088019006e001c0f782e707a60d840578107007a073c00b85890b3a0204287403d805200c40364037806207040704031809200440fa803d003202c40ae81a9023602e41778007010e11e401b81a0805b012400c81f70262001a001c003066d001e0148006804b082c0244017800213da007c09d05f9001e0548044800b001401f800702ee003c105803100ae005c1728379004a0c6c0eb85cc804b00fc0028007001e082c0bb801700ae037c04683cf03e2185200bc03f02ee005c018400f800e00140128833001d0096002803f000e05dc0188397006200ec1b08848802f20cc00b401f86ce211a00bc01305ce097c16e8058801f097c0094007802e001400387a10962016c1a6808b003e009401c8333001e00b407a873505ea14fa016c7810f0a0bdc29f4025800e1f24008401f800a001c3d0834d002e12b427386e4801f001c1408010800f001c002801f001e184200fc0070cca) (q (ReplayFast.packedGroup 3 0x3e40358010800b036c00283bd00550026024800b03ee00a40a3800701f2000c00880330fbe02bc0f7803100aa00ac006850509d614242cc82ff01de0024052800e801b0744276400b80160034022800700621f6419d82e8801b0124018801903be07fc104400b800e00c400c83cf041200b405c4007803a046c01480070062004400c800b01ba103401d802f006a09d41e8803901c2088c01f81c5009a04b4009880d0341002e00e811b000e004400c800d019a01c41b0835f008e087a003c0d9006200440148019006e125c003803905ce09d401080af003e008c00a801b048e05f40e0804101220014104817b06ba) (ReplayFast.packedGroup 2 0x250006014c0148145000206541098007004e0ba2001c007002202e4177802d015e03e2000c049000e00440148147001607dc07c80af0fbe00cc001800d0056001400084e903a213d2002c049001a002c0fb8029028e001c07c8003002200cc3ef80af000a0022006c049001607dc0148147000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13083 : (runProg 6 (evenMask 217) (s13083,get4 s13083 0) p13083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h102 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u94 := (R (R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126) u128 128)
  have u93 := (R u126 (R u94 (R u86 Z1535 86) 94) 126)
  have u96 := (R u126 (R u94 (R u86 Z1541 86) 94) 126)
  have u78 := (R u126 (R u94 (R u86 Z1546 86) 94) 126)
  have good : Claims4 f s13083 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1378,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6745⟩,⟨(R u7 Z317 7),Z1854,Z3735,Z6893⟩,⟨(R (R u12 Z572 12) u28 28),Z2250,(R (R Z4962 u53 53) u78 78),(R Z7244 u108 108)⟩,⟨(R Z966 u84 84),Z2647,(R Z5482 u50 50),(R Z7823 u108 108)⟩⟩,⟨⟨(R u65 Z34 65),(R u127 Z1598 127),Z3380,(R Z6775 u108 108)⟩,⟨(R u7 Z337 7),Z1977,Z3859,Z7038⟩,⟨(R u7 Z723 7),(R (R Z2346 u110 110) u125 125),(R (R Z5036 u50 50) u78 78),Z7418⟩,⟨(R (R u86 Z1125 86) u118 118),Z2761,(R (R Z5617 u96 96) u107 107),(R (R u86 Z1125 86) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u65 Z1704 65),Z3519,Z6812⟩,⟨(R u71 Z370 71),(R u71 Z2019 71),(R (R Z4168 u50 50) u84 84),Z7102⟩,⟨(R u12 Z777 12),(R (R Z2478 u46 46) u64 64),(R (R (R Z5140 u38 38) u84 84) u102 102),Z7495⟩,⟨(R u71 Z1167 71),(R u57 Z2939 57),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z1816 u107 107),Z3618,(R Z6865 u108 108)⟩,⟨(R u12 Z499 12),(R u121 Z2126 121),Z4644,Z7191⟩,⟨(R u65 Z853 65),Z2589,(R Z5356 u90 90),(R Z7623 u108 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u127 (R u121 Z3045 121) 127),(R Z5826 u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1393,(R u127 (R Z3263 u125 125) 127),Z6751⟩,⟨(R u71 Z321 71),Z1863,Z3760,(R Z6897 u108 108)⟩,⟨(R (R Z646 u78 78) u93 93),(R u12 Z2260 12),(R (R Z4986 u78 78) u96 96),Z7273⟩,⟨Z973,Z2664,(R (R (R (R Z5536 u38 38) u50 50) u93 93) u102 102),Z973⟩⟩,⟨⟨(R u1 Z41 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3388,Z6782⟩,⟨(R u7 Z341 7),(R u7 Z1990 7),Z3864,Z7047⟩,⟨(R u71 Z740 71),(R Z2425 u63 63),(R (R (R Z5082 u50 50) u84 84) u90 90),Z7437⟩,⟨(R u7 Z1137 7),(R (R Z2770 u118 118) u125 125),(R Z5627 u96 96),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u106 Z1746 106),Z3564,Z6833⟩,⟨(R u65 Z415 65),Z2030,(R Z4422 u96 96),(R (R Z7133 u28 28) u108 108)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z5159 u50 50) u84 84) u107 107),Z7516⟩,⟨(R u71 Z1174 71),(R u121 Z2956 121),(R (R Z5730 u38 38) u102 102),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1820,Z3633,(R Z6876 u52 52)⟩,⟨(R (R Z543 u76 76) u107 107),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z7200 u52 52)⟩,⟨Z866,(R (R Z2607 u118 118) u122 122),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u102 102),(R Z7749 u28 28)⟩,⟨Z1341,(R u127 (R u121 Z3057 121) 127),Z6725,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),Z3328,Z6759⟩,⟨(R u71 Z327 71),Z1871,Z3784,Z6906⟩,⟨(R (R Z675 u30 30) u46 46),Z2295,(R (R (R (R Z5008 u38 38) u53 53) u78 78) u102 102),(R (R Z7288 u52 52) u108 108)⟩,⟨(R Z1044 u22 22),Z2700,(R (R (R Z5553 u50 50) u93 93) u107 107),(R Z1044 u22 22)⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1689 65),Z3454,(R Z6789 u108 108)⟩,⟨(R u71 Z361 71),(R u7 Z1996 7),Z3881,Z7077⟩,⟨(R u71 Z748 71),(R u127 Z2437 127),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z7448 u28 28)⟩,⟨(R u7 Z1145 7),(R u127 Z2865 127),(R (R (R Z5657 u38 38) u50 50) u102 102),(R u7 Z1145 7)⟩⟩,⟨⟨Z141,(R Z1761 u102 102),Z3589,(R Z6843 u28 28)⟩,⟨(R u65 Z424 65),Z2074,Z4486,(R Z7159 u108 108)⟩,⟨(R u1 Z814 1),(R u121 Z2538 121),(R (R Z5168 u53 53) u84 84),(R Z7548 u108 108)⟩,⟨(R u56 Z1200 56),(R u121 Z2963 121),(R (R (R Z5743 u38 38) u53 53) u102 102),(R u56 Z1200 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1827,Z3649,Z6885⟩,⟨(R u12 Z550 12),Z2194,(R (R Z4914 u78 78) u84 84),Z7210⟩,⟨(R u86 Z909 86),Z2632,(R (R Z5391 u50 50) u90 90),(R (R Z7761 u28 28) u52 52)⟩,⟨Z1369,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6734,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1472 u30 30) u61 61),Z3341,Z6764⟩,⟨(R u71 Z331 71),(R Z1919 u102 102),Z3827,Z7017⟩,⟨(R u7 Z713 7),Z2332,(R Z5029 u78 78),Z7406⟩,⟨(R Z1075 u93 93),(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5599 u38 38) u96 96) u102 102) u107 107),(R Z1075 u93 93)⟩⟩,⟨⟨(R u65 Z69 65),(R u65 Z1698 65),Z3500,Z6800⟩,⟨(R u71 Z366 71),(R u71 Z2012 71),(R Z4142 u84 84),Z7088⟩,⟨(R u12 Z770 12),Z2461,(R (R Z5120 u84 84) u96 96),(R Z7479 u108 108)⟩,⟨(R u71 Z1158 71),(R Z2874 u120 120),(R (R Z5676 u53 53) u107 107),(R u71 Z1158 71)⟩⟩,⟨⟨Z164,Z1788,Z3614,Z6856⟩,⟨Z440,(R u57 Z2095 57),(R Z4594 u107 107),Z7166⟩,⟨(R u65 Z845 65),(R u121 Z2548 121),(R (R Z5344 u90 90) u96 96),Z7582⟩,⟨(R u57 Z1242 57),(R u57 Z3021 57),(R (R Z5792 u53 53) u107 107),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z1836,Z3696,Z6889⟩,⟨(R u12 Z557 12),Z2210,(R (R Z4944 u78 78) u90 90),(R Z7223 u108 108)⟩,⟨Z942,Z2643,(R (R Z5439 u53 53) u96 96),Z7798⟩,⟨Z1374,(R (R (R Z3120 u108 108) u122 122) u128 128),Z6741,Z1374⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1389,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6748⟩,⟨(R u71 Z318 71),Z1856,Z3754,Z6894⟩,⟨Z609,(R u12 Z2251 12),(R (R (R Z4975 u53 53) u78 78) u93 93),(R Z7252 u28 28)⟩,⟨(R Z967 u84 84),Z2649,(R (R (R Z5521 u38 38) u93 93) u102 102),(R (R Z7828 u52 52) u108 108)⟩⟩,⟨⟨Z35,(R (R Z1600 u93 93) u96 96),Z3382,Z6779⟩,⟨(R u7 Z338 7),(R u7 Z1981 7),Z3860,Z7039⟩,⟨(R u71 Z733 71),(R Z2347 u125 125),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R Z7419 u108 108)⟩,⟨Z1129,Z2764,(R (R (R Z5619 u50 50) u96 96) u107 107),Z1129⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1706,Z3522,Z6813⟩,⟨Z386,(R u71 Z2021 71),(R (R Z4176 u53 53) u84 84),Z7123⟩,⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R Z2479 u64 64),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u102 102),Z7496⟩,⟨(R u71 Z1169 71),(R u57 Z2941 57),(R (R (R (R Z5721 u38 38) u53 53) u102 102) u107 107),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z1817 u107 107),Z3619,Z6869⟩,⟨(R u12 Z503 12),(R u121 Z2128 121),(R Z4650 u50 50),(R Z7192 u28 28)⟩,⟨(R u65 Z854 65),Z2590,(R (R (R Z5365 u38 38) u90 90) u102 102),Z7713⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z3046 121),(R Z5833 u53 53),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z3318,Z6753⟩,⟨(R u71 Z322 71),(R Z1866 u108 108),Z3762,Z6898⟩,⟨(R Z647 u78 78),(R u12 Z2261 12),(R (R (R Z4987 u53 53) u78 78) u96 96),(R Z7274 u108 108)⟩,⟨Z976,Z2665,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u102 102),Z976⟩⟩,⟨⟨(R u1 Z42 1),(R u1 Z1663 1),Z3390,(R Z6783 u28 28)⟩,⟨(R u7 Z342 7),(R u7 Z1992 7),Z3866,Z7048⟩,⟨(R u71 Z742 71),(R u127 Z2430 127),(R (R Z5083 u84 84) u90 90),Z7439⟩,⟨(R u7 Z1139 7),Z2825,(R (R Z5632 u50 50) u96 96),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u106 Z1752 106),Z3566,Z6834⟩,⟨(R u65 Z418 65),(R u56 Z2047 56),(R Z4442 u96 96),Z7147⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5165 u84 84),Z7517⟩,⟨(R u71 Z1175 71),(R u121 Z2957 121),(R (R Z5736 u38 38) u102 102),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1822,Z3642,(R (R Z6879 u52 52) u108 108)⟩,⟨(R (R Z544 u76 76) u107 107),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R Z4908 u78 78) u84 84) u96 96),Z7201⟩,⟨(R Z885 u22 22),(R (R Z2608 u118 118) u122 122),(R (R (R Z5371 u38 38) u90 90) u102 102),(R (R Z7750 u28 28) u108 108)⟩,⟨Z1358,(R u121 Z3059 121),(R Z6727 u108 108),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1461,Z3333,(R Z6760 u108 108)⟩,⟨(R u71 Z328 71),(R (R Z1894 u38 38) u53 53),Z3822,Z6935⟩,⟨Z705,Z2310,(R (R (R Z5010 u38 38) u78 78) u102 102),(R Z7289 u108 108)⟩,⟨(R (R Z1046 u22 22) u53 53),Z2706,(R Z5561 u93 93),(R (R Z1046 u22 22) u53 53)⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1692 65),Z3488,(R Z6791 u52 52)⟩,⟨(R u71 Z362 71),(R u7 Z1997 7),(R Z3939 u107 107),(R Z7078 u108 108)⟩,⟨(R u71 Z749 71),(R Z2449 u107 107),(R (R Z5107 u84 84) u93 93),(R (R Z7449 u28 28) u108 108)⟩,⟨(R u7 Z1146 7),(R u127 Z2866 127),(R (R (R Z5659 u38 38) u53 53) u102 102),(R u7 Z1146 7)⟩⟩,⟨⟨(R u12 Z156 12),Z1768,Z3591,(R (R Z6844 u28 28) u108 108)⟩,⟨(R u65 Z427 65),(R (R Z2079 u102 102) u120 120),(R (R (R Z4530 u38 38) u50 50) u102 102),(R Z7163 u108 108)⟩,⟨(R u1 Z817 1),(R u121 Z2541 121),(R (R Z5172 u50 50) u84 84),(R Z7557 u108 108)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5748 u38 38) u53 53) u102 102),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1829,Z3651,Z6886⟩,⟨(R u12 Z551 12),Z2196,(R (R (R Z4915 u50 50) u78 78) u84 84),(R Z7211 u108 108)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2634 u52 52),(R Z5392 u90 90),(R (R (R Z7764 u28 28) u52 52) u108 108)⟩,⟨Z1370,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6735,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1553,Z3351,Z6772⟩,⟨(R u71 Z332 71),(R Z1920 u102 102),Z3829,(R Z7018 u108 108)⟩,⟨(R u7 Z716 7),Z2334,(R (R Z5030 u50 50) u78 78),(R Z7407 u108 108)⟩,⟨(R u86 Z1103 86),(R (R Z2718 u84 84) u120 120),(R (R (R Z5600 u38 38) u96 96) u102 102),(R u86 Z1103 86)⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1700 65),Z3501,Z6801⟩,⟨(R u71 Z367 71),(R u71 Z2013 71),(R (R (R Z4146 u38 38) u84 84) u102 102),Z7090⟩,⟨(R u12 Z771 12),Z2463,(R (R (R Z5121 u50 50) u84 84) u96 96),(R (R Z7484 u52 52) u108 108)⟩,⟨(R u71 Z1161 71),(R u56 Z2888 56),Z5685,(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z1813 u107 107),Z3615,Z6858⟩,⟨(R u12 Z452 12),(R u121 (R u106 Z2115 106) 121),(R (R Z4598 u50 50) u107 107),(R (R Z7168 u52 52) u108 108)⟩,⟨(R u65 Z847 65),(R u121 Z2550 121),(R (R (R Z5346 u50 50) u90 90) u96 96),(R Z7584 u108 108)⟩,⟨(R u57 Z1248 57),(R u57 Z3022 57),(R (R Z5796 u50 50) u107 107),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z304 7),Z1847,Z3716,Z6890⟩,⟨(R u12 Z559 12),Z2247,(R (R (R Z4946 u50 50) u78 78) u90 90),Z7240⟩,⟨Z943,Z2644,(R (R (R Z5458 u38 38) u50 50) u102 102),(R Z7799 u108 108)⟩,⟨Z1375,(R u127 Z3254 127),Z6742,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1390,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6749⟩,⟨(R u71 Z319 71),Z1857,Z3756,Z6895⟩,⟨Z621,(R u12 Z2252 12),(R (R Z4984 u78 78) u96 96),(R (R Z7253 u28 28) u108 108)⟩,⟨(R Z968 u84 84),Z2661,(R Z5524 u93 93),(R Z7843 u108 108)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3384,Z6780⟩,⟨(R u7 Z339 7),(R u7 Z1984 7),Z3861,Z7040⟩,⟨(R u71 Z736 71),Z2401,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7421 u52 52)⟩,⟨(R u7 Z1132 7),(R (R Z2766 u118 118) u125 125),(R Z5625 u96 96),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1734 u38 38) u42 42),Z3524,(R Z6814 u108 108)⟩,⟨Z387,(R u71 Z2022 71),(R Z4182 u84 84),(R Z7124 u108 108)⟩,⟨(R (R Z806 u76 76) u78 78),(R (R Z2480 u46 46) u64 64),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z7497 u108 108)⟩,⟨(R u71 Z1171 71),(R u57 Z2945 57),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1818,Z3620,(R Z6874 u108 108)⟩,⟨(R Z540 u76 76),(R u106 Z2171 106),(R Z4688 u50 50),Z7197⟩,⟨(R u65 Z856 65),Z2596,(R (R (R Z5366 u38 38) u90 90) u102 102),(R Z7714 u108 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z3048 121),Z6713,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1443 u76 76) u90 90) u96 96),Z3319,(R Z6754 u28 28)⟩,⟨(R u71 Z324 71),(R Z1869 u108 108),Z3763,(R Z6899 u52 52)⟩,⟨(R (R Z649 u78 78) u93 93),(R u12 Z2262 12),(R (R (R Z4991 u38 38) u78 78) u102 102),(R Z7279 u108 108)⟩,⟨Z982,Z2694,(R (R (R Z5540 u38 38) u93 93) u102 102),Z982⟩⟩,⟨⟨(R u65 Z62 65),(R u1 Z1666 1),Z3437,Z6786⟩,⟨(R u7 Z343 7),(R u7 Z1993 7),Z3868,(R Z7049 u108 108)⟩,⟨(R u71 Z745 71),Z2431,(R (R Z5096 u50 50) u84 84),(R Z7440 u108 108)⟩,⟨(R u7 Z1141 7),(R (R Z2851 u53 53) u63 63),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u106 Z1753 106),Z3570,(R Z6835 u108 108)⟩,⟨(R u65 Z421 65),(R Z2052 u38 38),(R (R Z4446 u50 50) u96 96),Z7153⟩,⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z5166 u50 50) u84 84),(R Z7518 u108 108)⟩,⟨Z1177,(R u121 Z2961 121),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u102 102),Z1177⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1823,Z3644,(R Z6880 u108 108)⟩,⟨(R u12 Z547 12),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R (R Z4910 u38 38) u78 78) u84 84) u102 102),Z7202⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z2611 u118 118) u122 122),(R (R Z5382 u90 90) u107 107),(R (R Z7752 u28 28) u52 52)⟩,⟨(R Z1364 u28 28),Z3071,Z6731,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u30 30) u61 61),Z3335,(R Z6762 u52 52)⟩,⟨(R u71 Z329 71),(R Z1897 u53 53),Z3823,(R Z6967 u108 108)⟩,⟨(R u7 Z707 7),(R (R Z2318 u46 46) u61 61),(R (R Z5021 u78 78) u107 107),Z7398⟩,⟨(R Z1049 u53 53),(R Z2713 u120 120),(R (R Z5562 u53 53) u93 93),(R Z1049 u53 53)⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1694 65),Z3489,Z6792⟩,⟨(R u71 Z364 71),(R u71 Z2007 71),(R (R Z4126 u84 84) u90 90),Z7082⟩,⟨(R u71 Z751 71),Z2454,(R (R (R Z5109 u50 50) u84 84) u93 93),Z7469⟩,⟨(R u7 Z1148 7),(R u127 Z2868 127),(R (R Z5661 u38 38) u102 102),(R u7 Z1148 7)⟩⟩,⟨⟨(R u12 Z158 12),Z1773,Z3593,(R (R Z6846 u28 28) u52 52)⟩,⟨(R u65 Z428 65),(R (R Z2080 u102 102) u120 120),(R (R (R Z4532 u38 38) u50 50) u102 102),Z7164⟩,⟨(R u1 Z823 1),(R u121 Z2542 121),(R (R Z5321 u50 50) u90 90),(R Z7559 u52 52)⟩,⟨Z1235,Z3018,(R (R Z5790 u50 50) u107 107),Z1235⟩⟩,⟨⟨(R Z269 u38 38),Z1831,Z3670,Z6887⟩,⟨(R u12 Z553 12),Z2198,(R (R (R Z4939 u78 78) u90 90) u96 96),Z7216⟩,⟨Z938,Z2640,(R Z5395 u90 90),(R Z7778 u108 108)⟩,⟨Z1372,Z3106,Z6737,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1554,Z3352,Z6773⟩,⟨(R u71 Z333 71),(R Z1921 u102 102),Z3854,(R Z7027 u108 108)⟩,⟨(R u7 Z719 7),(R (R Z2342 u110 110) u125 125),(R Z5031 u78 78),(R Z7409 u52 52)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z2757,(R (R (R (R Z5602 u38 38) u50 50) u96 96) u102 102),(R u94 (R u86 Z1107 86) 94)⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1701 65),Z3505,(R Z6802 u108 108)⟩,⟨(R u71 Z368 71),(R u71 Z2016 71),(R (R Z4154 u84 84) u107 107),(R Z7091 u108 108)⟩,⟨Z773,Z2472,(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z7485 u108 108)⟩,⟨(R u71 Z1163 71),(R u56 (R u54 Z2894 54) 56),(R Z5703 u53 53),(R u71 Z1163 71)⟩⟩,⟨⟨(R Z189 u76 76),Z1814,Z3616,(R Z6859 u108 108)⟩,⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R u121 (R u106 Z2117 106) 121),(R Z4614 u107 107),Z7188⟩,⟨(R u65 Z849 65),(R u121 Z2551 121),(R (R (R Z5352 u38 38) u90 90) u102 102),Z7613⟩,⟨(R u121 Z1276 121),(R u57 Z3032 57),(R Z5797 u107 107),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z305 7),Z1848,Z3725,(R Z6891 u28 28)⟩,⟨(R u12 Z561 12),Z2248,(R Z4958 u78 78),Z7241⟩,⟨Z958,Z2645,(R (R Z5475 u50 50) u107 107),(R Z7808 u108 108)⟩,⟨Z1376,(R u127 Z3255 127),Z6743,Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1391,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6750⟩,⟨(R u71 Z320 71),Z1860,Z3759,Z6896⟩,⟨Z625,Z2259,(R (R (R Z4985 u50 50) u78 78) u96 96),(R (R Z7255 u28 28) u52 52)⟩,⟨Z971,Z2662,(R (R (R Z5535 u38 38) u93 93) u102 102),(R (R Z7844 u52 52) u108 108)⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3385,Z6781⟩,⟨(R u7 Z340 7),(R u7 Z1987 7),Z3863,(R Z7043 u28 28)⟩,⟨(R u71 Z739 71),Z2402,(R (R Z5080 u84 84) u90 90),Z7436⟩,⟨(R u7 Z1135 7),(R (R Z2767 u118 118) u125 125),(R (R Z5626 u50 50) u96 96),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u106 Z1740 106),Z3563,Z6832⟩,⟨(R u1 Z398 1),(R u71 Z2023 71),(R (R Z4408 u53 53) u93 93),(R Z7132 u28 28)⟩,⟨(R (R (R Z807 u76 76) u78 78) u96 96),Z2489,(R (R Z5157 u84 84) u107 107),Z7515⟩,⟨(R u71 Z1172 71),(R u121 Z2955 121),(R (R (R Z5726 u38 38) u50 50) u102 102),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1819,Z3632,Z6875⟩,⟨(R (R Z541 u76 76) u107 107),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z4716 u53 53),(R Z7198 u108 108)⟩,⟨Z864,Z2602,(R (R (R (R Z5367 u38 38) u50 50) u90 90) u102 102),(R Z7723 u108 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u127 (R u121 Z3055 121) 127),Z6714,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1444 u76 76) u84 84) u90 90),Z3326,Z6757⟩,⟨(R u71 Z325 71),(R Z1870 u108 108),Z3764,Z6900⟩,⟨Z657,(R Z2263 u42 42),(R (R (R (R Z5006 u38 38) u50 50) u78 78) u102 102),(R Z7283 u108 108)⟩,⟨Z1023,Z2695,(R (R Z5551 u93 93) u107 107),Z1023⟩⟩,⟨⟨(R u65 Z63 65),(R u1 Z1672 1),Z3446,Z6788⟩,⟨(R u7 Z344 7),(R u7 Z1995 7),Z3875,Z7071⟩,⟨(R u71 Z746 71),(R u127 Z2435 127),(R (R Z5098 u53 53) u84 84),(R Z7442 u52 52)⟩,⟨(R u7 Z1143 7),(R u127 Z2862 127),(R (R Z5655 u38 38) u102 102),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u106 Z1758 106),Z3572,(R Z6841 u28 28)⟩,⟨(R u65 Z422 65),Z2061,(R Z4478 u107 107),(R Z7154 u108 108)⟩,⟨Z811,(R u121 Z2535 121),(R Z5167 u84 84),Z7547⟩,⟨Z1182,(R u121 Z2962 121),(R (R (R Z5741 u38 38) u50 50) u102 102),Z1182⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1825,Z3645,Z6884⟩,⟨(R u12 Z548 12),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z4913 u78 78) u84 84),Z7204⟩,⟨(R u86 Z897 86),Z2613,(R (R Z5383 u90 90) u107 107),(R (R Z7759 u28 28) u108 108)⟩,⟨Z1368,(R (R (R Z3092 u52 52) u58 58) u64 64),Z6733,Z1368⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1470 u30 30) u61 61),Z3337,Z6763⟩,⟨(R u71 Z330 71),Z1914,Z3824,(R Z6988 u108 108)⟩,⟨(R u7 Z710 7),(R (R Z2320 u46 46) u61 61),(R (R (R Z5025 u53 53) u78 78) u107 107),Z7400⟩,⟨(R u86 Z1056 86),(R (R Z2715 u84 84) u120 120),(R (R (R Z5587 u38 38) u96 96) u102 102),(R u86 Z1056 86)⟩⟩,⟨⟨(R u65 Z68 65),(R u65 Z1695 65),Z3498,Z6799⟩,⟨(R u71 Z365 71),(R u71 Z2010 71),(R (R Z4138 u84 84) u96 96),Z7084⟩,⟨Z758,Z2459,(R (R Z5119 u84 84) u96 96),(R Z7470 u108 108)⟩,⟨(R u7 Z1149 7),(R u127 Z2869 127),(R Z5673 u107 107),(R u7 Z1149 7)⟩⟩,⟨⟨(R u12 Z161 12),Z1787,Z3613,(R Z6852 u108 108)⟩,⟨(R u65 Z431 65),(R Z2081 u120 120),(R (R (R Z4540 u38 38) u53 53) u102 102),(R Z7165 u52 52)⟩,⟨(R u65 Z840 65),(R u121 Z2544 121),(R (R (R (R Z5341 u38 38) u90 90) u96 96) u102 102),Z7581⟩,⟨(R u57 Z1239 57),(R u57 Z3020 57),(R Z5791 u107 107),(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z1833,Z3690,Z6888⟩,⟨(R u12 Z555 12),Z2207,(R (R (R (R Z4941 u38 38) u78 78) u90 90) u102 102),Z7222⟩,⟨Z940,Z2642,(R (R Z5425 u50 50) u93 93),(R Z7787 u108 108)⟩,⟨Z1373,(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z6738 u28 28),Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u127 Z1597 127),Z3373,Z6774⟩,⟨Z334,Z1923,Z3858,(R Z7033 u108 108)⟩,⟨(R u7 Z720 7),(R (R Z2344 u110 110) u125 125),(R Z5034 u78 78),Z7412⟩,⟨(R u94 (R u86 Z1113 86) 94),Z2758,(R (R (R Z5606 u38 38) u96 96) u102 102),(R u94 (R u86 Z1113 86) 94)⟩⟩,⟨⟨Z88,(R u65 Z1703 65),Z3506,Z6811⟩,⟨(R u71 Z369 71),(R u71 Z2018 71),(R Z4162 u84 84),Z7096⟩,⟨Z774,(R (R Z2475 u46 46) u64 64),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z7494⟩,⟨(R u71 Z1165 71),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R (R (R Z5719 u38 38) u50 50) u102 102) u107 107),(R u71 Z1165 71)⟩⟩,⟨⟨(R Z190 u84 84),(R Z1815 u107 107),Z3617,Z6864⟩,⟨(R u12 Z496 12),(R u121 (R u106 Z2119 106) 121),(R Z4628 u50 50),Z7189⟩,⟨(R u65 Z851 65),Z2556,(R (R Z5354 u90 90) u107 107),(R Z7614 u108 108)⟩,⟨(R u121 Z1277 121),(R u57 Z3034 57),(R (R (R Z5803 u50 50) u53 53) u107 107),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z306 7),Z1850,Z3733,Z6892⟩,⟨(R u12 Z564 12),(R u12 Z2249 12),(R (R Z4960 u50 50) u78 78),Z7243⟩,⟨(R Z964 u84 84),Z2646,(R (R Z5477 u53 53) u107 107),(R (R Z7813 u52 52) u108 108)⟩,⟨Z1377,(R u127 Z3257 127),(R Z6744 u108 108),Z1377⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13083 ok13083)
