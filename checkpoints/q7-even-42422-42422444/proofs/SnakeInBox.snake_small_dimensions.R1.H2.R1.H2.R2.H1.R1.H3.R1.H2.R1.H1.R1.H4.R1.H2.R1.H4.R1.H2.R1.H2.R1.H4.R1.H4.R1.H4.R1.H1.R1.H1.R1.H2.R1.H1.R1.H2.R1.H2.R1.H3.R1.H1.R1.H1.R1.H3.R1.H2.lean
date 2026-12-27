import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035922479140667403) (lf 90117) (lf 90117)) (node (lf 6778298373) (lf 8412535047308448284716) (lf 6778298373) (lf 6778298373)) (node (lf 6376005711) (lf 16845832200) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 130857453862920) (lf 2056439) (lf 2056439))) (node (node (lf 9887580933094851559428) (lf 1035937872303685643) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040468655) (lf 8265006136212335362102) (lf 16040468655) (lf 16040468655)) (node (lf 14161600663) (lf 1130525562596212762) (lf 14161600663) (lf 14161600663)) (node (lf 3293443) (lf 101165002588180) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1008900880973791256) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 1026940568519524410) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926708908190) (lf 1130534361642156102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 747685504979615776) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663781805736230924) (lf 7822194192156302082076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027628456416746422278) (lf 1026930673720262728) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805189808295) (lf 101165807435784) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473779) (lf 127554758049834) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1138823) (lf 1035927976698888203) (lf 1138823) (lf 1138823)) (node (lf 2617548809) (lf 7822284272944942678060) (lf 2617548809) (lf 2617548809)) (node (lf 16040714439) (lf 1130500272888872972) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 119856096428122) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 8486457137089800208438) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 138000520839204) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 765694402843934742) (lf 3211535) (lf 3211535))) (node (node (lf 10256524826167014998022) (lf 116553870163992) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1441187618913386528) (lf 7517061178) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 141302345375905) (lf 693631310173929480) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195211) (lf 891803990382395428) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 900805692213379100) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 1026937270387376212) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080077512) (lf 130849265975304) (lf 136355080077512) (lf 136355080077512)) (node (lf 3506557) (lf 1071984266475061296) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483134469) (lf 125351036928007) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 954857686519414828) (lf 94569476931722) (lf 94569476931722)) (node (lf 15101206673) (lf 1130511268542185492) (lf 15101206673) (lf 15101206673)) (node (lf 141303956300009) (lf 1044928581433901068) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214731789) (lf 125353386180708) (lf 2214731789) (lf 2214731789)) (node (lf 12416606357) (lf 1026920778115612726) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 1071947978631921702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 7674737329858134196246) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 1116998268757737496) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 8265123235300205346880) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 792714901499052040) (lf 15504007331) (lf 15504007331)) (node (lf 3490139) (lf 936857579513495588) (lf 3490139) (lf 3490139))) (node (node (lf 53328528777241) (lf 864776897878818844) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979639883) (lf 1035947768177016922) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 891809487940616200) (lf 7315693613) (lf 7315693613)) (node (lf 3892510727) (lf 909834882774548548) (lf 3892510727) (lf 3892510727)))) (node (node (node (lf 4899086345) (lf 1026926277217255488) (lf 4899086345) (lf 4899086345)) (node (lf 129754184655018) (lf 94565517049900) (lf 129754184655018) (lf 129754184655018)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 675621313871790100) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 85765799510040) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 954873077803057210) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101304989) (lf 138000521166896) (lf 15101304989) (lf 15101304989)) (node (lf 3424553) (lf 7305703371390492999706) (lf 3424553) (lf 3424553))) (node (node (lf 711654513434574986) (lf 1117012562409111576) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 1035933474928508992) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 936831191234035720) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408231) (lf 7305793449980110340134) (lf 3408231) (lf 3408231))) (node (node (lf 8265006124671624773776) (lf 8412724189696705167388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14832771269) (lf 126451354255462) (lf 14832771269) (lf 14832771269)) (node (lf 16040902830) (lf 127556502716424) (lf 16040902830) (lf 16040902830)) (node (lf 819740903416971292) (lf 127557308186704) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 155659) (lf 100059450884107) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 9150404810258172526636) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 138002668584968) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 666609713080860684) (lf 2056419) (lf 2056419))) (node (node (lf 10537246853) (lf 1008922871206674439) (lf 10537246853) (lf 10537246853)) (node (lf 1071953480082866342) (lf 864791191529979958) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135254830104774) (lf 1130494776672829472) (lf 135254830104774) (lf 135254830104774)) (node (lf 3482023) (lf 7674737328758622568468) (lf 3482023) (lf 3482023))) (node (node (lf 10182728842672787832836) (lf 100059450884120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362526767) (lf 1117012562409111610) (lf 4362526767) (lf 4362526767)) (node (lf 53332690018337) (lf 138004280197194) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 792721501253402656) (lf 3178821) (lf 3178821))) (node (node (lf 121506572230797) (lf 774704905331245084) (lf 121506572230797) (lf 121506572230797)) (node (lf 13490512067) (lf 109958679838792) (lf 13490512067) (lf 13490512067)) (node (lf 9076843046387410583718) (lf 87966836064264) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424633) (lf 7305793455477668479024) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1204363) (lf 100064618741814) (lf 1204363) (lf 1204363)) (node (lf 162730271342600) (lf 8486367059599694495788) (lf 162730271342600) (lf 162730271342600)) (node (lf 53331750412361) (lf 1130517865075179532) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 1026943869671735392) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 8265123229802647207990) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 138002668584996) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 127553415446550) (lf 3326223) (lf 3326223))) (node (node (lf 12282159251) (lf 126450682773528) (lf 12282159251) (lf 12282159251)) (node (lf 141300197630113) (lf 8265042170506912530496) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005126304) (lf 765688905285599240) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211601) (lf 1071947978161569828) (lf 3211601) (lf 3211601))) (node (node (lf 253975) (lf 1026906483658801180) (lf 253975) (lf 253975)) (node (lf 44535120437257) (lf 1035944470044786772) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 882796790993436680) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408255) (lf 936857586492899398) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 7114014731) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350187) (lf 981879283881033772) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107603027) (lf 1130525562193559572) (lf 6107603027) (lf 6107603027)) (node (lf 140754200477928) (lf 1044931879968833548) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3288473609) (lf 126452897808486) (lf 3288473609) (lf 3288473609)) (node (lf 1507476) (lf 100063075188790) (lf 1507476) (lf 1507476)) (node (lf 6510321755) (lf 1130511270018580522) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 127553415872534) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 109958276907032) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 981890279399964736) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426148) (lf 936830091722391560) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375457) (lf 15569977380) (lf 3375457) (lf 3375457))) (node (node (lf 87045020344130017658339344) (lf 8265042150715703230492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175328519692063694858) (lf 1117012562409291866) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1957999) (lf 127555160375304) (lf 1957999) (lf 1957999)) (node (lf 105557411430407) (lf 999906875724726340) (lf 105557411430407) (lf 105557411430407)))) (node (node (node (lf 106507) (lf 105562445267008) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 900819985864540214) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130491477735243802) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941725) (lf 6272613642368306118676) (lf 1941725) (lf 1941725))) (node (node (lf 3422773267) (lf 981870486713761816) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 1035937872303685690) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 138003608961118) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 1044942876024799258) (lf 3244331) (lf 3244331))) (node (node (lf 981871590588432522) (lf 123152819290136) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295834821) (lf 1116998268758130752) (lf 14295834821) (lf 14295834821)) (node (lf 128108608643271) (lf 84664811470856) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391851) (lf 8191246172719034187814) (lf 3391851) (lf 3391851))) (node (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 15906513037) (lf 16845283336) (lf 15906513037) (lf 15906513037)) (node (lf 131407076245678) (lf 108857557303304) (lf 131407076245678) (lf 131407076245678)) (lf 1035913683047514123)))) (node (node (node (node (lf 548883) (lf 900819990092513334) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 981879282807029804) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 138004682096648) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 1026937272601968724) (lf 253969) (lf 253969)) (node (lf 4362477613) (lf 8265042165009354391606) (lf 4362477613) (lf 4362477613)) (node (lf 135254830006422) (lf 1130512368859136032) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260681) (lf 127553281654804) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 981884780365135896) (lf 10537312389) (lf 10537312389)) (node (lf 483375) (lf 123152819290170) (lf 483375) (lf 483375)) (node (lf 12986944728738600517712) (lf 138004280246352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211591) (lf 1044942876427452448) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084564) (lf 7379517370382741323804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13893165251) (lf 981901274113589332) (lf 13893165251) (lf 13893165251)) (node (lf 128108608659657) (lf 96760244764680) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539321) (lf 8191246178216592326704) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597587) (lf 1116992772475125814) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 7822320301741961707564) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843385361) (lf 1130485979774369812) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023655) (lf 720652912099065868) (lf 2023655) (lf 2023655))) (node (node (lf 1433735) (lf 123154362876000) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 981884781841825846) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955625001034) (lf 1130500274633703462) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 747680007421476886) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 900825483422728216) (lf 13745439023113) (lf 13745439023113)) (node (lf 140750441808032) (lf 9150485886046581620800) (lf 140750441808032) (lf 140750441808032)) (node (lf 6913040483) (lf 891789696731021320) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 127554757672996) (lf 3424597) (lf 3424597))) (node (node (lf 10805829783) (lf 1116978477548388380) (lf 10805829783) (lf 10805829783)) (node (lf 114912455614661) (lf 1117009263874408532) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355929156955920744490) (lf 999890383049900040) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 9059893259) (lf 127557308973136) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 73735) (lf 9329049658) (lf 73735) (lf 73735)) (node (lf 33538393350181) (lf 8486511174787770613804) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 137998775910422) (lf 14698586323) (lf 14698586323)) (node (lf 140754200363192) (lf 909804096448970764) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5436219409) (lf 9060614250) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 954868679756480570) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 138000118513706) (lf 6510321693) (lf 6510321693)) (node (lf 3178785) (lf 765696601867190298) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 1035944469373550616) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1008911876761583680) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 720658405899026440) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954589) (lf 954848890023739420) (lf 123705863954589) (lf 123705863954589)) (node (lf 981897982089117834) (lf 1035951066711900256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929839) (lf 114361557975048) (lf 62129856929839) (lf 62129856929839)) (node (lf 116557561364504) (lf 8191291226307494019142) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 1155211) (lf 1116998268757737483) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1026920777309962294) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1130496975293464602) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640652382) (lf 765693303332306964) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 85769423388696) (lf 12013707411) (lf 12013707411)) (node (lf 4094124059) (lf 981901273039798330) (lf 4094124059) (lf 4094124059)) (node (lf 6376087631) (lf 138001863344196) (lf 6376087631) (lf 6376087631)) (node (lf 3522861) (lf 747685501624156192) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 125351842578456) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 954873079279550536) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 882790193923571720) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539307) (lf 127554489614374) (lf 3539307) (lf 3539307))) (node (node (lf 11476983971) (lf 1116978477548781596) (lf 11476983971) (lf 11476983971)) (node (lf 990906280788394124) (lf 137998641561608) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1657386792661942320) (lf 127556905418760) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1116978477548142603)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 94565114003500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1130491476795719692) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 7674512144379207122956) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 1117009263874179083) (lf 647199) (lf 647199)) (node (lf 7583834161) (lf 9150485880549023481910) (lf 7583834161) (lf 7583834161)) (node (lf 53332287332377) (lf 1130525562998865952) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 7674566193072293806102) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 100063074762776) (lf 1237015) (lf 1237015)) (node (lf 11732417493144888000542) (lf 1117018059967332410) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 141302345490641) (lf 138004280361054) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 127554086961184) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 819740901202378780) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8486511196778003169364) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 114354578292744) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391869) (lf 936845485422542896) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409359877) (lf 119852807700487) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 8265096202707324796972) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 1130494775867523092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1693419988264583256) (lf 127552744357900) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695919) (lf 1117015860944044043) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 1008906379203444790) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 1130517866820010022) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 8781442895090918227990) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 1026926274868150296) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 8486457142587358347328) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 693635708220506120) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 96762929217572) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 8265006121918684200988) (lf 14966579351) (lf 14966579351)) (node (lf 114362699792580) (lf 9150593986731289870426) (lf 114362699792580) (lf 114362699792580)) (node (lf 7315742821) (lf 93464394285064) (lf 7315742821) (lf 7315742821)) (node (lf 94560952975367) (lf 7674737355146901635140) (lf 94560952975367) (lf 94560952975367)))) (node (node (node (lf 1237127) (lf 136348770959418) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1026915280154820652) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728707) (lf 138001058545686) (lf 1728707) (lf 1728707)) (node (lf 892989) (lf 675621310382129172) (lf 892989) (lf 892989))) (node (node (lf 11879587985) (lf 136348770959466) (lf 11879587985) (lf 11879587985)) (node (lf 828762948696850582) (lf 1035933474257109050) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1810651) (lf 1130511270421233712) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 7231871359099246788634) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 1008926169741606936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953868501719538221060) (lf 1026926275271098432) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129757943210180) (lf 792716001010696200) (lf 129757943210180) (lf 129757943210180)) (node (lf 3424613) (lf 8781442903887011250214) (lf 3424613) (lf 3424613))) (node (node (lf 123708011454621) (lf 8412697168098940895260) (lf 123708011454621) (lf 123708011454621)) (node (lf 14832722117) (lf 1117015860944175200) (lf 14832722117) (lf 14832722117)) (node (lf 7449960551) (lf 891820483057057800) (lf 7449960551) (lf 7449960551)) (node (lf 126450682494987) (lf 936859779073704010) (lf 126450682494987) (lf 126450682494987)))) (node (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1116992771199549494) (lf 7449468967) (lf 7449468967)) (node (lf 117112082825364) (lf 1130512368456482842) (lf 117112082825364) (lf 117112082825364)) (node (lf 141303889002688) (lf 7674593213570546450452) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14161207443) (lf 864785690750451736) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 116555346772026) (lf 4362575931) (lf 4362575931)) (node (lf 15101321423) (lf 1130517868967493702) (lf 15101321423) (lf 15101321423)) (node (lf 3522875) (lf 87966836097056) (lf 3522875) (lf 3522875))) (node (node (lf 85837127537679366701088780) (lf 6715389547731715719196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125908377182341) (lf 9150566955237920948296) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 87963346403336) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 792726998811541546) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 7379517379178834346028) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472298741900) (lf 16844619784) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 811091) (lf 122052099637256) (lf 811091) (lf 811091)) (lf 864785690750451719))))) (node (node (node (node (node (lf 155653) (lf 94567328989228) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8486322023603420708908) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 138001863180296) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 9887652990688889487364) (lf 109960223342664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 8412580088802280210486) (lf 11745452199) (lf 11745452199)) (node (lf 16577716423) (lf 138004279803930) (lf 16577716423) (lf 16577716423)) (node (lf 3318163) (lf 7305793440084505690132) (lf 3318163) (lf 3318163))) (node (node (lf 46730922074131) (lf 94565113888792) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009373) (lf 1035947767908483130) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130517869235929162) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 1044926383752790048) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397525) (lf 8043555121041219354652) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 9150611991234194735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 882793492458504200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3252619) (lf 101166881636400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 100064618692662) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 8043645201829859950636) (lf 3288653833) (lf 3288653833)) (node (lf 16040845519) (lf 1130511268005314572) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 675616915825278988) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1117012562409111563) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 954863183674900534) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 16845832228) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 792716001010810902) (lf 3244303) (lf 3244303))) (node (node (lf 10256632912558071889926) (lf 119852807700504) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288670369) (lf 136347495776314) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564942032) (lf 720652908340805640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244363) (lf 936839987327189028) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 954848888547131420) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 1026937270790029396) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084331) (lf 765703198936973320) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539325) (lf 891820490707484740) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630683653) (lf 126450682773515) (lf 4630683653) (lf 4630683653)) (node (lf 95668988559498) (lf 9150539918246993887276) (lf 95668988559498) (lf 95668988559498)) (node (lf 123709085524113) (lf 1130512368053829652) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956299961) (lf 828759097855049740) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288473613) (lf 125351842578443) (lf 3288473613) (lf 3288473613)) (node (lf 1507506) (lf 9150611981338590085174) (lf 1507506) (lf 1507506)) (node (lf 9224371956933029609626) (lf 1130534359494672422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 891795195497594902) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421454868) (lf 954873077803057176) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161584323) (lf 8412697187890150195264) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 882786895388639240) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211615) (lf 108857557303332) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979607107) (lf 1035947768579670106) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941733) (lf 909823886718533640) (lf 1941733) (lf 1941733)) (node (lf 9060171800) (lf 1044946177378304068) (lf 9060171800) (lf 9060171800)))) (node (node (node (lf 4899151881) (lf 1035933476472012864) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693907596) (lf 1116987273641803820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132995625029) (lf 137998776336406) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056413) (lf 6272586620770541846548) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 864776894657298456) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 981894675969933370) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810645) (lf 1130525564072607792) (lf 1810645) (lf 1810645)) (node (lf 3457321) (lf 891813891624452122) (lf 3457321) (lf 3457321))) (node (node (lf 8043492070650799079562) (lf 1026943867054456856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295802051) (lf 9150620994035402981440) (lf 14295802051) (lf 14295802051)) (node (lf 13208400242012121219142) (lf 82469277843464) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424615) (lf 882796792335859750) (lf 3424615) (lf 3424615))) (node (node (lf 1008911880453079184) (lf 8486511165991677591580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906513093) (lf 1117019159479009382) (lf 15906513093) (lf 15906513093)) (node (lf 131407076245678) (lf 1071964470836232200) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235573788) (lf 1044957173300052048) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 286731) (lf 100064886734902) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 864785690750566444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 16845045768) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 6124985642184786214924) (lf 2056403) (lf 2056403))) (node (node (lf 11610988677) (lf 1008922873824018516) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 122059885166742) (lf 1130496975696117792) (lf 122059885166742) (lf 122059885166742)) (node (lf 3514795) (lf 891794095985967124) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 864791188308672536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532535) (lf 1026943867054456890) (lf 532535) (lf 532535)) (node (lf 53332689952801) (lf 1130534361910591562) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 101165807894560) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 9150359765465805717532) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520195) (lf 1117002666804592712) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266164902) (lf 127554086502408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3449251) (lf 882802289893998640) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 100064887177270) (lf 1335435) (lf 1335435)) (node (lf 162730942447624) (lf 864785693569187884) (lf 162730942447624) (lf 162730942447624)) (node (lf 62127843434569) (lf 137998105247756) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 7305604284502109274124) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1035951068658057312) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 8412697182392592056374) (lf 105564995960976) (lf 105564995960976)) (node (lf 52233044189259) (lf 138003608223780) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178773) (lf 6494001593950499291158) (lf 3178773) (lf 3178773))) (node (node (lf 12282224791) (lf 7114014744) (lf 12282224791) (lf 12282224791)) (node (lf 106115221553312) (lf 8412616123096857378880) (lf 106115221553312) (lf 106115221553312)) (node (lf 1153045214564843680) (lf 792710503452475400) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342673) (lf 792726996127137828) (lf 3342673) (lf 3342673))) (node (node (lf 6375596055) (lf 1035913683047759900) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 9150621005030519259220) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535475786) (lf 891803990382395400) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3441023) (lf 108863999901766) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 9329000506) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 981879284283686956) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1130534358286712852) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315186360) (lf 7305793435686459179020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957257) (lf 126451354222603) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1116992771199942710) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1130512369530224682) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 6272613645666841002010) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 1117002666804314136) (lf 50029859676187) (lf 50029859676187)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382180388) (lf 81369766199304) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408225) (lf 130857453862948) (lf 3408225) (lf 3408225))) (node (node (lf 87046200935750735069642768) (lf 8412616103305648078876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1026943867457142880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 1071953475719790600) (lf 62129856929895) (lf 62129856929895)) (node (lf 109960223064088) (lf 127556502880324) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 221195) (lf 105562176880704) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 954863182198292534) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 137999044345882) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754267504860) (lf 7305631310497920057364) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5570256915) (lf 1026906483658555416) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 109958276907066) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 138004682702958) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 891797394520850458) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 1117015860944044056) (lf 1286173) (lf 1286173)) (node (lf 15369576645) (lf 8043735289215570313288) (lf 15369576645) (lf 15369576645)) (node (lf 128108608643239) (lf 747682203089190920) (lf 128108608643239) (lf 128108608643239)) (node (lf 3441003) (lf 936839987864404006) (lf 3441003) (lf 3441003))) (node (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 14832672909) (lf 138002266234954) (lf 14832672909) (lf 14832672909)) (node (lf 62129856716849) (lf 999907975236206600) (lf 62129856716849) (lf 62129856716849)) (lf 85771235967004)))) (node (node (node (node (lf 548899) (lf 954863185621057590) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 1008900880973905964) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 1130484879725854732) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 1035944469373550603) (lf 385041) (lf 385041)) (node (lf 7583703085) (lf 8412616117599299239990) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568218308758) (lf 1130514567882424352) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326217) (lf 6272586621870053474326) (lf 3326217) (lf 3326217))) (node (node (lf 14295474325) (lf 1008906378532012056) (lf 14295474325) (lf 14295474325)) (node (lf 483359) (lf 1117015860944044090) (lf 483359) (lf 483359)) (node (lf 12986944728738600517664) (lf 1130534362313244752) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227975) (lf 891800693055733792) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084556) (lf 7822239228152575868956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15503777987) (lf 981901274516242516) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915977) (lf 107756703219720) (lf 136904835915977) (lf 136904835915977)) (node (lf 3187075) (lf 1044943977012838448) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 105557411708939) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8412616112101741101100) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192721) (lf 1130488178797658132) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 765688905285795852) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 123152416636939) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 9150566945342316298294) (lf 3959840803) (lf 3959840803)) (node (lf 12765570287955625000986) (lf 1130511269750145062) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 7231916392896497319958) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 954868679756480536) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027619828400288) (lf 8043735284817523802176) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181475939) (lf 76971719622664) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 101166881308708) (lf 3473749) (lf 3473749))) (node (node (lf 14966595743) (lf 7379562406379015110684) (lf 14966595743) (lf 14966595743)) (node (lf 128106595147973) (lf 8412724223781565628506) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355938164155175485482) (lf 127554489204744) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 100064886702087) (lf 15570763864) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 188423) (lf 136347495383047) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1008900881645305900) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 936825694213242892) (lf 2056411) (lf 2056411))) (node (node (lf 10805715085) (lf 7517061131) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 981890277923356730) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1130525563669954602) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 792718200034066458) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 116555346771992) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021443) (lf 1008911877164236864) (lf 55531042021443) (lf 55531042021443)) (node (lf 129757943210210) (lf 82465788182536) (lf 129757943210210) (lf 129757943210210)) (node (lf 3539297) (lf 7674638259462424887334) (lf 3539297) (lf 3539297))) (node (node (lf 123708011454623) (lf 954848890426392604) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027415749) (lf 1035951067114553440) (lf 14027415749) (lf 14027415749)) (node (lf 7584211047) (lf 12348751880) (lf 7584211047) (lf 7584211047)) (node (lf 123154362794008) (lf 1044949476047454278) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1269899) (lf 1116998270033264704) (lf 1269899) (lf 1269899)) (node (lf 385067) (lf 1035927976698921014) (lf 385067) (lf 385067)) (node (lf 121510330671253) (lf 1130500273828397082) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 792714901499183124) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 1116978477548142616) (lf 14161191059) (lf 14161191059)) (node (lf 3959840811) (lf 1008922871206674490) (lf 3959840811) (lf 3959840811)) (node (lf 6376087583) (lf 1130525565414785092) (lf 6376087583) (lf 6376087583)) (node (lf 3309873) (lf 765699900402073632) (lf 3309873) (lf 3309873))) (node (node (lf 51129237069837) (lf 126450951569432) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369674949) (lf 9150539933640156676168) (lf 15369674949) (lf 15369674949)) (node (lf 135805324288199) (lf 891797393312530440) (lf 135805324288199) (lf 135805324288199)) (node (lf 3285391) (lf 1071984265803972646) (lf 3285391) (lf 3285391))) (node (node (lf 12013854883) (lf 1116978477548830748) (lf 12013854883) (lf 12013854883)) (node (lf 1062963874826322060) (lf 137998775795720) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1657386792527724592) (lf 114355115524104) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 819749699509993516)))) (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 94565516656684) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 137998104821772) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 666609716570521612) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 1008926172627337306) (lf 647215) (lf 647215)) (node (lf 7583703057) (lf 8043735279319965663286) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865737) (lf 1130534359092019232) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 720658409657204758) (lf 3260685) (lf 3260685))) (node (node (lf 30238247673875) (lf 1116992771199516696) (lf 30238247673875) (lf 30238247673875)) (node (lf 1581121) (lf 126450951569466) (lf 1581121) (lf 1581121)) (node (lf 123710025113761) (lf 1130534363252768862) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408201) (lf 1044957170078826528) (lf 3408201) (lf 3408201))) (node (node (lf 2214846491) (lf 819740901605031964) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 1008922871877861460) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 5905874952) (lf 128108541542600) (lf 128108541542600)) (node (lf 3416479) (lf 999895880608448560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 119855827861562) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206735) (lf 1130496974890811412) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161204) (lf 1044926382410612748) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 1117015862219309152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 1008906379606097974) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 137999850078246) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 101165136805910) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 1035933474257109016) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 954868681233039424) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 720657306387382280) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 127555160375332) (lf 3391835) (lf 3391835))) (node (node (lf 999887088878043286) (lf 8412580074508629049372) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127556839325892) (lf 1026940568922259546) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742765) (lf 127554757672968) (lf 7315742765) (lf 7315742765)) (node (lf 94567328481304) (lf 891820484265033796) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1026915280557473836) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 1130511268676403222) (lf 1728659) (lf 1728659)) (node (lf 761917) (lf 6124994653782087483412) (lf 761917) (lf 761917))) (node (node (lf 14027071633) (lf 136348502524016) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675685277862) (lf 105560230330426) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853149) (lf 1130512369932877872) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 7305658335394219212826) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 1026940568519524376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940559313576148996) (lf 1026926275673751616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 101165136265224) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 101166210547750) (lf 3506533) (lf 3506533))) (node (node (lf 864779649745649808) (lf 981870487788011548) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15906463941) (lf 125351842627684) (lf 15906463941) (lf 15906463941)) (node (lf 7449960527) (lf 909834881834975240) (lf 7449960527) (lf 7449960527)) (node (lf 9060614168) (lf 1044949476315889738) (lf 9060614168) (lf 9060614168)))) (node (node (node (lf 24740957921293) (lf 1008916274136809483) (lf 24740957921293) (lf 24740957921293)) (node (lf 909359) (lf 7379562420672666271798) (lf 909359) (lf 909359)) (node (lf 990909030104334484) (lf 1130514567479771162) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 8191102047635353419796) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 900814488306286616) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 116555749425210) (lf 4094124077) (lf 4094124077)) (node (lf 15101321375) (lf 138001997561926) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 127554086535200) (lf 3244351) (lf 3244351))) (node (node (lf 85837127663781805736280084) (lf 774704901707366428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 1008916274808094792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 747685501624123400) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 1044931881982099498) (lf 3482023) (lf 3482023))) (node (node (lf 1017911383730471075) (lf 7822239236948668891180) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1695823) (lf 137999849668616) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 15569977352) (lf 811059) (lf 811059)) (lf 864785690750451723))))) (node (node (node (node (node (lf 286725) (lf 94567329038380) (lf 286725) (lf 286725)) (node (lf 3691372583) (lf 819749697295401004) (lf 3691372583) (lf 3691372583)) (node (lf 5302214727) (lf 138001997414408) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 9887652997285959254020) (lf 109960223391816) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452267) (lf 8486367065097252634678) (lf 16040452267) (lf 16040452267)) (node (lf 14966907031) (lf 1130534358689366042) (lf 14966907031) (lf 14966907031)) (node (lf 3350935) (lf 882786896731209748) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 94565516541976) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362559543) (lf 119853881704506) (lf 4362559543) (lf 4362559543)) (node (lf 53332690051153) (lf 138002265997386) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522881) (lf 8781397864592202580000) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106405347334) (lf 1035937872572366920) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394278) (lf 891800691847462920) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375481) (lf 127555698294832) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335431) (lf 100062672109579) (lf 1335431) (lf 1335431)) (node (lf 3288637449) (lf 8265006130714777223212) (lf 3288637449) (lf 3288637449)) (node (lf 8781650092566125297862) (lf 1130512367516958732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974951) (lf 693631310845132812) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 1026943867054456839) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 954863184077553718) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 138001997414436) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 936831191234150422) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856673923078) (lf 123151745237016) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 141300197695665) (lf 136347495825466) (lf 141300197695665) (lf 141300197695665)) (node (lf 1013431976714698912) (lf 76968229961736) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 91265370996772) (lf 3342667) (lf 3342667))) (node (node (lf 253979) (lf 981870486714007580) (lf 253979) (lf 253979)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930564976683) (lf 792724797103849480) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359103) (lf 107764488273988) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 7114014727) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 1130514567077117972) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905775456441) (lf 7305703363693911605260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957261) (lf 1117018059967332363) (lf 5435957261) (lf 5435957261)) (node (lf 12349489300) (lf 1035927977370370102) (lf 12349489300) (lf 12349489300)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 8191246163922941165590) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421454856) (lf 981894675969933336) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235326147) (lf 8486484164185122619456) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 891794094777597960) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 111056580591652) (lf 3277151) (lf 3277151))) (node (node (lf 35736342700049) (lf 7822320292945868685340) (lf 35736342700049) (lf 35736342700049)) (node (lf 12175256455500754599946) (lf 119854284488794) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 936845484885409800) (lf 15906676909) (lf 15906676909)) (node (lf 3892510731) (lf 936856480538820676) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 79791760533807327459983364) (lf 1035933474257109003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129753983303820) (lf 1116987273641852972) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076869) (lf 1130525562327777302) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105581) (lf 7305604288900155785236) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 900805692213133336) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 1008916274136809530) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 138004279984176) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 127555698114586) (lf 3522857) (lf 3522857))) (node (node (lf 981871590655615114) (lf 1035951066443415576) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15369543875) (lf 105560633327680) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219110) (lf 127553415331848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 7674737338654227218470) (lf 3457383) (lf 3457383))) (node (node (lf 1008911880453062800) (lf 1008892085552283676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027366541) (lf 1117019159479058534) (lf 14027366541) (lf 14027366541)) (node (lf 16040706222) (lf 909835981346619400) (lf 16040706222) (lf 16040706222)) (node (lf 900805696441352220) (lf 127558247759960) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548875) (lf 864791188308672523) (lf 548875) (lf 548875)) (node (lf 100617059360931) (lf 900814488306401324) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 138003608223752) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 6272559594774731063308) (lf 2056371) (lf 2056371))) (node (node (lf 11611119757) (lf 1008922871206674443) (lf 11611119757) (lf 11611119757)) (node (lf 4362477615) (lf 7822320307239519846454) (lf 4362477615) (lf 4362477615)) (node (lf 135254830104726) (lf 1130500274231050272) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178761) (lf 8191246162823429537812) (lf 3178761) (lf 3178761))) (node (node (lf 10537312403) (lf 900819985864507416) (lf 10537312403) (lf 10537312403)) (node (lf 532511) (lf 1035951066443415610) (lf 532511) (lf 532511)) (node (lf 53332555735073) (lf 138002668650576) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227973) (lf 127555698163744) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682645) (lf 819740897981153308) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893181639) (lf 1117002666804641864) (lf 13893181639) (lf 13893181639)) (node (lf 9076870067985174806694) (lf 91262015537160) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 7674737344151785357360) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597579) (lf 1116992772206690358) (lf 1597579) (lf 1597579)) (node (lf 162730942431240) (lf 864785693971841068) (lf 162730942431240) (lf 162730942431240)) (node (lf 62128917192777) (lf 1130525561656688652) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040055) (lf 6272613637970259607564) (lf 2040055) (lf 2040055))) (node (node (lf 1695883) (lf 1035951066443415563) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 8486484158687564480566) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905995) (lf 138004682096676) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 819742003734659206) (lf 7516667928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140750441873584) (lf 900825485704495168) (lf 140750441873584) (lf 140750441873584)) (node (lf 1153045214430625952) (lf 101164465094664) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375445) (lf 891806189405683748) (lf 3375445) (lf 3375445))) (node (node (lf 778271) (lf 85769020981276) (lf 778271) (lf 778271)) (node (lf 48933703852041) (lf 116555749605460) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164705535475754) (lf 936839987327189000) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3473791) (lf 127556637884486) (lf 3473791) (lf 3473791)))) (node (node (node (lf 107762072780933) (lf 7516667911) (lf 107762072780933) (lf 107762072780933)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1130488178931875862) (lf 5704933395) (lf 5704933395)) (node (lf 140754200477880) (lf 882782498684698636) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3288604689) (lf 1117019160485757030) (lf 3288604689) (lf 3288604689)) (node (lf 3691307031) (lf 1116992771199991862) (lf 3691307031) (lf 3691307031)) (node (lf 6241869853) (lf 1130514568553513002) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 828750302701420570) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 981901273039798296) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 999880487445102600) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440993) (lf 6494019617145101828134) (lf 3440993) (lf 3440993))) (node (node (lf 87046201075363972919787536) (lf 9150485866255372320796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14698537163) (lf 1026943867859796064) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 107764488110088) (lf 7584211051) (lf 7584211051)) (node (lf 109960491499544) (lf 1044957172494745668) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 352267) (lf 105560632983563) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 981884780365168694) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 1130494776270176282) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974943) (lf 7674566191972782178324) (lf 974943) (lf 974943))) (node (node (lf 10134659219) (lf 1035913683047514136) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 109958679560250) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510338127) (lf 1130512371275055172) (lf 6510338127) (lf 6510338127)) (node (lf 3309867) (lf 1044949473094664218) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 1035953265466703896) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726957799) (lf 765696601867108360) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457387) (lf 1044949473899970598) (lf 3457387) (lf 3457387))) (node (node (lf 3422904355) (lf 1026906484464451612) (lf 3422904355) (lf 3422904355)) (node (lf 15906414733) (lf 138004682154094) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662171728) (lf 127556636950536) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 85770967580700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954863185889493046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1026915279751823404) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 1130485979237498892) (lf 14966989007) (lf 14966989007)) (node (lf 1126035161941164210) (lf 7305577262904345001996) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647185) (lf 116557293158484) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 900819988146356278) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332425) (lf 1130517866417356832) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 6493974572352735019030) (lf 3178765) (lf 3178765))) (node (node (lf 14295408773) (lf 1026920777309929496) (lf 14295408773) (lf 14295408773)) (node (lf 450607) (lf 125351439925306) (lf 450607) (lf 450607)) (node (lf 12986944727638820388896) (lf 138003608223832) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260743) (lf 936836689329520672) (lf 3260743) (lf 3260743))) (node (node (lf 990878240020267148) (lf 8043600157037493141532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 9150566961834990714964) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 108856349065224) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 8781541988576371720240) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929082) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 900814490990870572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 1130491477332590612) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023607) (lf 891789696731217932) (lf 2023607) (lf 2023607))) (node (node (lf 1433759) (lf 123154362925152) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 8412724203990356328502) (lf 3959840787) (lf 3959840787)) (node (lf 12765570287955624935450) (lf 1130512369261789222) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 981890277923356696) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 8265096213702441074752) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 127552744161288) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 891809487940616228) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 7822284264148849655836) (lf 10671579287) (lf 10671579287)) (node (lf 128107132035271) (lf 1008926170412744794) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 1071947978161569800) (lf 1941613) (lf 1941613)) (node (lf 9060614155) (lf 130854232637528) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 319495) (lf 136348502523962) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1008900882047959084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 958557) (lf 127552744783884) (lf 958557) (lf 958557))) (node (node (lf 11879456909) (lf 9329049706) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 1008911876090232890) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 138004279935018) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 882790193923653658) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 116555749425176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 9150593972437638709312) (lf 55531042054213) (lf 55531042054213)) (node (lf 127558718603460) (lf 747680004065902600) (lf 127558718603460) (lf 127558718603460)) (node (lf 3375461) (lf 792724799788285990) (lf 3375461) (lf 3375461))) (node (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906513099) (lf 123152819372128) (lf 15906513099) (lf 15906513099)) (node (lf 7584211023) (lf 15570763784) (lf 7584211023) (lf 7584211023)) (node (lf 123154631229464) (lf 999907975236354118) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1400971) (lf 954873081225707592) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 100062672142390) (lf 7449468971) (lf 7449468971)) (node (lf 120960574963908) (lf 138001058578458) (lf 120960574963908) (lf 120960574963908)) (node (lf 17249018049) (lf 936830091722522644) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 819749693805658136) (lf 10403111059) (lf 10403111059)) (node (lf 3959775259) (lf 1026937269984591930) (lf 3959775259) (lf 3959775259)) (node (lf 12913153249393756454942) (lf 1130534361507938372) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359035) (lf 792721498568949792) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 7517061144) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295801989) (lf 8412697192288196706376) (lf 14295801989) (lf 14295801989)) (node (lf 135805324288167) (lf 84668301131784) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408241) (lf 828759099868315690) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 819749694074175532) (lf 15235080355) (lf 15235080355)) (node (lf 1062970472298791052) (lf 137999044263944) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 974947) (lf 127557308121096) (lf 974947) (lf 974947)) (lf 94561892663303)))) (node (node (node (node (lf 1335429) (lf 1008906381418037302) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1116987273641410604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 1130494775330652172) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 8191020978444014092300) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 1035947770123173978) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 8265096208204882935862) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972287513) (lf 137999849668644) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 1044923084546768918) (lf 3326221) (lf 3326221))) (node (node (lf 30238650343447) (lf 105557411708952) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575921) (lf 126451354222650) (lf 4362575921) (lf 4362575921)) (node (lf 141302345490593) (lf 138004683096174) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424585) (lf 765703198936973348) (lf 3424585) (lf 3424585))) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 1008922872280514644) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 122052099211272) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3441021) (lf 127555160703024) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630585349) (lf 119856096297018) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 8486457131592242069548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 1130500273425743892) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 7305676342096147333132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1035953265466703883) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 9150593966940080570422) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 1130525563401519142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 1071957876451164182) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233365) (lf 105560230330392) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570617411) (lf 954868681635692608) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 81366276538376) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 12348751908) (lf 3440987) (lf 3440987))) (node (node (lf 1318945) (lf 8486367050803601473564) (lf 1318945) (lf 1318945)) (node (lf 127557309112518) (lf 1026940569324912730) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584194661) (lf 101166881308680) (lf 7584194661) (lf 7584194661)) (node (lf 100064618266648) (lf 8191246189211708604484) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1630343) (lf 981890281211904064) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 1035922479409578028) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 1130512368188047382) (lf 14698569923) (lf 14698569923)) (node (lf 1711431637323710524) (lf 7305586274501646270484) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14027202705) (lf 136347495825419) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685277846) (lf 105560632983610) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 6494019610548032061466) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 119853881704472) (lf 120407194837147) (lf 120407194837147)) (node (lf 13490495683) (lf 9150611986836148224064) (lf 13490495683) (lf 13490495683)) (node (lf 56631493189671) (lf 882787994900283400) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539301) (lf 127555698212902) (lf 3539301) (lf 3539301))) (node (node (lf 1008894837821505680) (lf 981870488190664732) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713357) (lf 1117018059967381604) (lf 13624713357) (lf 13624713357)) (node (lf 7449927759) (lf 936856480001851400) (lf 7449927759) (lf 7449927759)) (node (lf 136348502523928) (lf 127556905533514) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 24740957888517) (lf 1008916277022687304) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702699) (lf 7822284278442500816950) (lf 11879702699) (lf 11879702699)) (node (lf 120960574849172) (lf 1130517866014703642) (lf 120960574849172) (lf 120960574849172)) (node (lf 3227907) (lf 6494019607249497178132) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 954857684640038936) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 1117009263874179130) (lf 4094124061) (lf 4094124061)) (node (lf 14967070927) (lf 1130525565549002822) (lf 14967070927) (lf 14967070927)) (node (lf 3277119) (lf 6494001599448057430048) (lf 3277119) (lf 3277119))) (node (node (lf 85837127663781805736280076) (lf 7084324429206577840156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 9150593976835685220424) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 765699900402040840) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 882798991359115306) (lf 3359091) (lf 3359091))) (node (node (lf 6778298403) (lf 8043600165833586163756) (lf 6778298403) (lf 6778298403)) (node (lf 5436465227) (lf 138000118136840) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 130849266401288) (lf 679987) (lf 679987)) (lf 864785695783780396))))) (node (node (node (node (node (lf 548869) (lf 1116987273641295883) (lf 548869) (lf 548869)) (node (lf 6912598055) (lf 819749697698054188) (lf 6912598055) (lf 6912598055)) (node (lf 6375989323) (lf 138002265882632) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 5903624713299868942348) (lf 2023603) (lf 2023603))) (node (node (lf 10537279629) (lf 1117002667811340360) (lf 10537279629) (lf 10537279629)) (node (lf 16040452263) (lf 864791191127326774) (lf 16040452263) (lf 16040452263)) (node (lf 16577519767) (lf 137999446999072) (lf 16577519767) (lf 16577519767)) (node (lf 3449251) (lf 1044942875622146068) (lf 3449251) (lf 3449251))) (node (node (lf 46730922074117) (lf 1116987273641295896) (lf 46730922074117) (lf 46730922074117)) (node (lf 532539) (lf 119854284357690) (lf 532539) (lf 532539)) (node (lf 53332690018385) (lf 1130525565817438282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 6494019613846566944800) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 1035937872975020104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 936836688792256520) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408249) (lf 1071957878195994672) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597575) (lf 100064887128118) (lf 1597575) (lf 1597575)) (node (lf 162730942447652) (lf 8412580083304722071596) (lf 162730942447652) (lf 162730942447652)) (node (lf 1712209) (lf 1130514566540247052) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 6272586616372495335436) (lf 974903) (lf 974903))) (node (node (lf 1695889) (lf 1026943869403299936) (lf 1695889) (lf 1695889)) (node (lf 105564995961004) (lf 9150539923744552026166) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426767385) (lf 138002265882660) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 82469277958166) (lf 3293455) (lf 3293455))) (node (node (lf 10256632915856606773254) (lf 125351036928024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197695649) (lf 7822320312737077985344) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 747674506507681800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 127554489204772) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 1008892084880883740) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 1035944469642133588) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 101166210138120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 127556503666756) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 9060565050) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8412697176895033917484) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130517865612050452) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 792710506137124876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731785) (lf 126450951569419) (lf 2214731785) (lf 2214731785)) (node (lf 1458324) (lf 9150620988537844842550) (lf 1458324) (lf 1458324)) (node (lf 1810525) (lf 138001058709546) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 936831191771381782) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421438472) (lf 1008916274136809496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624729795) (lf 981890278997311552) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 909808493555515400) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3318163) (lf 114355115524132) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 8043681221830785957916) (lf 53330676293657) (lf 53330676293657)) (node (lf 12175328513094792527882) (lf 1117012562409242714) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941677) (lf 96762929217544) (lf 1941677) (lf 1941677)) (node (lf 9328607256) (lf 1044949475913236548) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 1138699) (lf 105560230330379) (lf 1138699) (lf 1138699)) (node (lf 129754184654988) (lf 864791188308705334) (lf 129754184654988) (lf 129754184654988)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105565) (lf 693635712381304852) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 954848888546885656) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 1026930672914726970) (lf 16711622839) (lf 16711622839)) (node (lf 1810589) (lf 1130534360165761072) (lf 1810589) (lf 1810589)) (node (lf 3195179) (lf 7305793443383040573466) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 123152416636952) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182403) (lf 1116998268758081600) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777123) (lf 720660604922314760) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359083) (lf 891803991590617126) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 1008892085954936860) (lf 1335331) (lf 1335331)) (node (lf 14832771213) (lf 136347495825514) (lf 14832771213) (lf 14832771213)) (node (lf 131407076245678) (lf 936857579513495560) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008892087766876188) (lf 130857453863000) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 286739) (lf 864791193341919286) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 954857684640153644) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449862223) (lf 16846225416) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 1008922874092453972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 8043681236124437119030) (lf 7583703087) (lf 7583703087)) (node (lf 135254024700054) (lf 1130511269347491872) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227913) (lf 936830092259754004) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 954863182198259736) (lf 14295408787) (lf 14295408787)) (node (lf 483383) (lf 123152416636986) (lf 483383) (lf 483383)) (node (lf 53332287299617) (lf 1130525566220091472) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 882793493800976416) (lf 3162439) (lf 3162439))) (node (node (lf 720662262378037388) (lf 7084369465202851627036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503794375) (lf 8412697198885266473044) (lf 15503794375) (lf 15503794375)) (node (lf 136904835916005) (lf 93461307228168) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506553) (lf 891809489148756016) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335443) (lf 1116992771199516683) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9150449846254446313516) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1130534357749841932) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 7305631306099873546252) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 123152416636935) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 981884781439172662) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768341) (lf 136347495383064) (lf 18143619768341) (lf 18143619768341)) (node (lf 140750441873568) (lf 900825486107148352) (lf 140750441873568) (lf 140750441873568)) (node (lf 1859683) (lf 882782497342062600) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 93464394285092) (lf 3391829) (lf 3391829))) (node (node (lf 10805829787) (lf 85769423634460) (lf 10805829787) (lf 10805829787)) (node (lf 12101460473106039078920) (lf 1117009263874359380) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13355938164705535279146) (lf 91265370996744) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506559) (lf 114361558040656) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 7516667915) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 8412724198492798189612) (lf 33538124898317) (lf 33538124898317)) (node (lf 1745107) (lf 1130491477466808342) (lf 1745107) (lf 1745107)) (node (lf 136905708339384) (lf 891789697939456012) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5436088337) (lf 1117019159478976523) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 900825483422728250) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1130517867088445482) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 7305631313796454940698) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 1008922871206674456) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 8486511185782886891584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 127553281097736) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490145) (lf 828759099599880230) (lf 3490145) (lf 3490145))) (node (node (lf 106113677910173) (lf 8412670146501176623132) (lf 106113677910173) (lf 106113677910173)) (node (lf 14698504387) (lf 9150612004428334268512) (lf 14698504387) (lf 14698504387)) (node (lf 62129856929871) (lf 108863999754248) (lf 62129856929871) (lf 62129856929871)) (node (lf 116557292929048) (lf 936857580050448454) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 614411) (lf 1116998269764829248) (lf 614411) (lf 614411)) (node (lf 401455) (lf 1008906378532044854) (lf 401455) (lf 401455)) (node (lf 102762974726248130400518164) (lf 765696606900404250) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 909407) (lf 720657310145576980) (lf 909407) (lf 909407))) (node (node (lf 10403094675) (lf 85769020735512) (lf 10403094675) (lf 10403094675)) (node (lf 4094124075) (lf 1117002666804314170) (lf 4094124075) (lf 4094124075)) (node (lf 6510338079) (lf 1130514570298343492) (lf 6510338079) (lf 6510338079)) (node (lf 3375405) (lf 127553684307994) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 125351439925272) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 8412670170690432434248) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 792718200033984520) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506539) (lf 999890383050309670) (lf 3506539) (lf 3506539))) (node (node (lf 6644129827) (lf 1035913683316555804) (lf 6644129827) (lf 6644129827)) (node (lf 1062970472298791108) (lf 137998104625160) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1657386792662171696) (lf 111056580591624) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 85771236016156)))) (node (node (node (node (lf 1106053) (lf 981884783385329718) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1035922479140782124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 1130488178260787212) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 7453151215494289850380) (lf 991349) (lf 991349))) (node (node (lf 253963) (lf 1117009264881107028) (lf 253963) (lf 253963)) (node (lf 4362477585) (lf 900819988549009462) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769429) (lf 137999447425056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 828750302432985110) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 100062672109592) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 450591) (lf 125351842578490) (lf 450591) (lf 450591)) (node (lf 123710025212113) (lf 138004682096728) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293511) (lf 1044949473497317408) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489035404) (lf 8264961085922410414108) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486430125394151096454) (lf 8412724220483030745172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 111055640756232) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375485) (lf 909823887658270768) (lf 3375485) (lf 3375485)))) (node (node (node (lf 872488965) (lf 116557561364538) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8043735273822407524396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540187664) (lf 137998641692692) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2039929) (lf 76971719819276) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 8486511180285328752694) (lf 1499315) (lf 1499315)) (node (lf 12765561280206010400794) (lf 1130514568285077542) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 792716003695263766) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 1008911876090232856) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 8412670166292385923136) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 675621309442588680) (lf 7181459491) (lf 7181459491)) (node (lf 3539285) (lf 909823886718533668) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 8043645193033766928412) (lf 14966579355) (lf 14966579355)) (node (lf 128107132035269) (lf 1008926170815397978) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194667) (lf 792726996127137800) (lf 7584194667) (lf 7584194667)) (node (lf 85770966892568) (lf 130857454469230) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 581639) (lf 136347495383051) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 9150593961442522431532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794259) (lf 1130500273559961622) (lf 1794259) (lf 1794259)) (node (lf 893021) (lf 5903633724897170210836) (lf 893021) (lf 893021))) (node (node (lf 14026940557) (lf 136347495776267) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 1026926274868150330) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853205) (lf 1130534359763107882) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 6272640667264605274138) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021381) (lf 8486529200181396406336) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741859012) (lf 765694402843820040) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391845) (lf 1044931881713664038) (lf 3391845) (lf 3391845))) (node (node (lf 123705863938193) (lf 8265123215508996046876) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027415693) (lf 1117015860944126048) (lf 14027415693) (lf 14027415693)) (node (lf 7584210991) (lf 130854232637448) (lf 7584210991) (lf 7584210991)) (node (lf 126452897726488) (lf 127556637098054) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1663115) (lf 981894678989979720) (lf 1663115) (lf 1663115)) (node (lf 385063) (lf 100063074795574) (lf 385063) (lf 385063)) (node (lf 120960574963860) (lf 1130511268944838682) (lf 120960574963860) (lf 120960574963860)) (node (lf 17248821441) (lf 999880487445233684) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013723795) (lf 94561892663320) (lf 12013723795) (lf 12013723795)) (node (lf 11584825526706189451290) (lf 1035944469373550650) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321435) (lf 1130514570432561222) (lf 15101321435) (lf 15101321435)) (node (lf 3391803) (lf 891800691847495712) (lf 3391803) (lf 3391803))) (node (node (lf 85835946946058649289785356) (lf 136347495776280) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15369543813) (lf 981894677043822664) (lf 15369543813) (lf 15369543813)) (node (lf 128108608413863) (lf 127553683800072) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441009) (lf 7305703380186586021930) (lf 3441009) (lf 3441009))) (node (node (lf 12013887651) (lf 7084369473998944649260) (lf 12013887651) (lf 12013887651)) (node (lf 1062970471896088716) (lf 137999446966280) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 974931) (lf 1071971067906097160) (lf 974931) (lf 974931)) (lf 94567328596012)))) (node (node (node (node (lf 1597573) (lf 1035927978913873974) (lf 1597573) (lf 1597573)) (node (lf 3288653861) (lf 7379562415175108132908) (lf 3288653861) (lf 3288653861)) (node (lf 14966972615) (lf 1130496974353940492) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 1044916486805815308) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 1035947767908483083) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 8412670160794827784246) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865689) (lf 138000118136868) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 747680004066017302) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 109955995090968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362477601) (lf 1117019159478976570) (lf 4362477601) (lf 4362477601)) (node (lf 123709890896033) (lf 666609712007053320) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162443) (lf 101166210138148) (lf 3162443) (lf 3162443))) (node (node (lf 270367) (lf 864776894657544220) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 15569551368) (lf 136355080093896) (lf 136355080093896)) (node (lf 3473789) (lf 1071953475720118320) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1409392645) (lf 123154631229498) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 954857686116761644) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101206729) (lf 138001058529300) (lf 15101206729) (lf 15101206729)) (node (lf 206716307144792) (lf 765688908372852748) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1140957193) (lf 125351439925259) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 1026920777712959542) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 138004279902246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 882787996242837526) (lf 3522841) (lf 3522841))) (node (node (lf 48929945329673) (lf 105560632983576) (lf 48929945329673) (lf 48929945329673)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 747678904554258440) (lf 15504007363) (lf 15504007363)) (node (lf 3473755) (lf 15570763812) (lf 3473755) (lf 3473755))) (node (node (lf 35736342732825) (lf 864776897476165660) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 882802288551657480) (lf 7584194605) (lf 7584194605)) (node (lf 100064886702104) (lf 1044943978355015748) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1677860873) (lf 1008911878707740736) (lf 1677860873) (lf 1677860873)) (node (lf 96768634470540) (lf 1035922479812231212) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 7674521155976508391444) (lf 2105595) (lf 2105595))) (node (node (lf 936845490254913676) (lf 819740897712504856) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076626847213796245654) (lf 1116998268757737530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843421) (lf 1130517867491098672) (lf 1843421) (lf 1843421)) (node (lf 3408169) (lf 828755800259641370) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 119854284357656) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 1035933474525855808) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 891795194289242120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 1071957877524906022) (lf 3359079) (lf 3359079))) (node (node (lf 1008911880453079196) (lf 9150566931048665137180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15906463885) (lf 1117018059967430756) (lf 15906463885) (lf 15906463885)) (node (lf 16040902862) (lf 107758045659144) (lf 16040902862) (lf 16040902862)) (node (lf 136347495104523) (lf 999913472794493008) (lf 136347495104523) (lf 136347495104523)))) (node (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8043645207327418089526) (lf 11879702695) (lf 11879702695)) (node (lf 14967005383) (lf 137999044771866) (lf 14967005383) (lf 14967005383)) (node (lf 3252619) (lf 792714904183635988) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 981879282806915096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 1008926169741606970) (lf 4362575917) (lf 4362575917)) (node (lf 14967070879) (lf 138004280164422) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7305658338692754096160) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 7379472334386467536924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630151028807) (lf 1026930673317609544) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 792721498568917000) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 909820589123387434) (lf 3391859) (lf 3391859))) (node (node (lf 6778363941) (lf 8264961094718503436332) (lf 6778363941) (lf 6778363941)) (node (lf 5436465223) (lf 138000520839176) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 127558247759880) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 900814492534374444))))))
set_option maxRecDepth 524288 in
private def p33494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc4294915f850244aa8add08f226a456c0779081016a457605b81b718ca19bc2f28c66a2b7198c305847715f2423c89a913b2292183416282eb12562c8c24f8c62a29f0e3c249513594ea189c4258653160a44ec8a4865f1256453c19782eb1646456c080863d15f2044c0878167226918f630b8449093e132c31e515b8c1a0b1a8a7ca751256212c3298b052276452430681bd229e06bc0b4816501de07641628b0f05d613ac2648b230c2e129480690550a25453e53a82cd0232211c89d91490c02182c63a8c6d0646453c143821b0afe45668928492a2af187c31d473b8f361cea8aac13b17e5454e09d8bf4a26b44d463451518c02182c246513d89d212323c4c78b0f111a9e353809c98b331648478c748e5f1e6c397513b863644f489d514f990a31cc329866f1902404463e914d8bd62c828a5ca19060e28aa8a4d13d15b544fe89f8a18a28f32148a2c66f1901450e636860d0c02313417182cd228344f453a513f861e281289ec30f060e2a1a89dc30b14e944e60ec8330a26f156c2ef5135826a2fd2899c073048208fc01780b5210144c60d790b2866742fc199508f836a423a897c0730ca603bc0c38166a17f034c85f512d826a04c461a90b3182544ae20b85e4a25331c42d38c7aa02b40545fa51278c161804249512588461792891c4170175440e2058407220544861128c9ca113028c0549088a23f447c8908c1302da305a890c17502de30ca88fcc3518d205c460c510d87f61792379c6f300aa1a9436d809d0bba082a87dd10d21f6307a88ec653199a4144665511ba1fe00dc04051198f061b6288bc0e70d05445662a8c3b17fa444e098811ea22303240618beea21f087c1118bf8a21b094c1258c9e8d1f1e0c347510b8ca6301c8288c04a213014c09051078b4e32da882c65308121034881ccb720a232d2341c0530d054406068809c8deb1e9c37a50c18192030c86083d717dd43fe3299051184a0f5c67c50fd819a03245fb50fb848e306a87cccb70abe33da87bc7950d2d400e2ff865d20061df287accf9090a343a879c7950dcd43c60cd816f013a0204877c69f0f261a52876c5cd163543ae204840d19ed43a638c8685813a1a14354467f8cfe439e351809ca1cb02741c186a321c71e0c38950e180aa015c65a50df83ce090a86ec55f21b70cec1c350d9805e090a86bd0b3191943563298409081a434e66e905119b5423e039908ea1a3414467e50cf8d66047a14fc29f01394336864809ca18f431c04e50cb8f061aca864c6b30f061a8a863c6a50de7410c08f4683813a1a8c33f86b3024d0a7e353829f0d061bca862c5a718bd430e035806d18e1430606880c9181142fe038818b211142f63c986aea147014c85150bb813a4236846868c8d8f1dcc36350b983e2090a85bc1e900da0f941eb8cf51a16011419c8014a16b0c6c0e450b3830a429a858c22319cd42be3ca86c2a03f194c82883dd07ae340467a8d1300ae0ffc19b839b2156346c20d85010a06407a856c7930e1d42ae1ff8057034e0274351867f0e260e02854c7950d41429e32990a580e60592845d08b02de01c461750a381ce428604e909f8d46427633f86b30241426e1118cc2a13303b409646ad8d6a1dcc36d410982121b4c3ca86aca06f01dc81b50978d061b7284ad0510925424e3d490918f361da2847c65301ea05a2846c7930d3d422e0b5816d02de312c6179089808e023a843c6530816101c3bccd0120a2342a344c6890ef14216331860b06da11d2841c42707dd4206329907f80e605a283ec36920f7138c23a507983e607d430a429d89ce0a72345c5930c9118f623587350c7a1a2c3c7507789a207042895075829e05ea839c2b7058941c631782e70c9941be317867505d21932836c29914b541ae22784e5022611da834c51120cf1cbc3cd874a8d0f1a1c381506589b219aa831c6cb0e631e2c39846bd8d161af239cc7a70e71418630a905f805e00c42a1429d83aa021e0438192838b0a740e28320a0bb0a0c11e505b8ce6192282cc63920af144482ac7890f161d32829c48508fe03fa828c07708320d1c1e8504f8ad21852826c0a3014e1402825c0a7016e0772824c3a11bd9411e02e8631072d411638a90438ee61ad2820c05d083240fe1cb85738ad215cc30a503d815a02cc01a503b8cba1d643c5879c891718c4245805d08320e5a81cc077181a40de20d83d0a06b18b43245033884602ea818c4df07e940be301860f0919194633a8650a05b18ac327502b81da045a0f2c4df07f1078605080af03c1077e0f280a303bd40a62e3866aa04f146c812c4150889408e06c902186460aaa80fc381203b10d4387901b8f261c9a290c2810bcd124624886050915147e290851f0cd5406628c85170cd5405e20a84450146140280acc07095e3032809c48d091618c41d8c41300ba0ec419f8396a02306cc28d84150a01403e30982c2a01b188c252863ca017171c305900989ce19aa803c4b1200b197439c90038f4e1e5a800c285047d3ffe30b863b0a923ff63c387578f361d5a7fdc60b1ff3171c7fbc4df0cd5110e26484b2887b10f422180ba8f4b1e9c3d24ff581fa058a7f9c6170c4618f27f8cff105f20c044d74ff193820bf456e4fef86020c0c5164fed93820bfc4c4445588a6115401a4feb8b7e0a542f94fe98412089a31cc6170c71) (ReplayFast.packedGroup 6 0x31c09a806d04e6472404e869f0d461e4c3c186950da21acc8ca811f06360c7c070800301c6338c0b38c49054a05ac897824500fe30b28e4c1b7016e02d432991bb1a0e414467e840d0bca346a8ddc0b7016a10142048cfd1a3634662bf85e886130c240db82cb234232f48bd8cd3029242e405b80b5015e02a432982151a3200cc8d983d11a361b4e2d38d06861345748d081af033202dc05a80a900a2194c8dd9131191204d488191c5238232bc8998243048a00bc019816707a232740b58cb700de0c243ca869700fe30748c4822519610c2635086d3013a0c240e451c1a342440c89881492172066405b80b500a201b4139809d0d461e0c38991c1196e169c8e3c5e51985471601b8039183a44bc61c51c1a342440c05b80a900a2194c82883d1196a0cd41a08381073e32ca881c653220546ee05b80b5237646f620785e5210d46ee8dd87130f061a8c8bd81af033201448e08c8b018e46f466a806f236602748e1c27b19ad47068dd87130f061a8c0a490b9035e066405b80b500a201b4139809d018e46f48cdc5a7233546fe8bd8c9ea37746ec8ded17b059645740d78199016e02d405780a900a2194c10a802f0066059c1e8816b19263334063813500da09cc04e869f0f261b4418581c8a37745ec1658149217202d405780512376169c10d8cd50ab615dc86d8ccaa3770b2c05a80af00a2086c2ad90db19fe34042bb8d1c99ff15fc8d98cfea3730e7c1c151b78ab6085a8dac31b055546ce05b80b5236315c42f451af818e43f46464ca1844232828d6c40f210d46ae32991a9860e29b28d3cc9320a232428d2c6b50332468e02881350249468611081b7016e02d465585e50cde32b28cfc66f19ad46763b986fca337179464d5195833202a40288653026a047c0e480e12329466605180b50555457605a915ca32f0c6c12282a4a32b05ac0b35193859a315a85ac199014602d43308265190e42d415250a9802a0274854867a8ddb1d1c376518fa31e32128c8c3d1194d463e17a8cd68e1b1e0c386518d8dfe1c628c5c269231209cc657518980e2096c11f518787f644146619185850217928c1d0ef01394606350809ca263031c05f8c89226230728bfc0e501c631b48478c52a2fb0bd4662517b80ea30ca381c703064144d60989134992f459c64b517985ea05528bac051017e45d28bbc0c7190d30de01c8c36a2eb01fc032868f0d3145ce073811ea2e30bd411a516f81b2423c306860122a60b8a8b6c06d0469455e30b915682cb01cc331865304fe0a9405180d502ca45ae84080ef032d45a609f813918611b8617f829106411a1e34386e0a17331d403986530c1a42e40d7816503060b1a8b1c27d048542e641190b905ca458a37bc79b0ded459602880c7033a072408f90cb0da944b6039865302ca198c84080ef032e01e4847912ca2c731d484788230c1a180416e512da25a30c489ac13b189d42e663a8823226a423c03986530c1a1804330914322c604ec09a8c312172315a8b1d08f00e6194c30686010cc232346278131186a42e689780ef05c605a413f80a3217209941525143844a321c09a8c5098eb2fd48b28bf52286208c306860118ea0b9416e4c75a286208c306860118ea0b9416d5143a286455463ac82305a631d28a1d135189a450c09a827f18d2458606c82aaa2b71bfc34e515598da0884635515384fe0aaa381c7890e051a16342872aa26b24ac183893c986707c414182429047208c8aa915b186644d48a99162a2ab208c0de915b226a198c329807322aa45840db8165032e01e48b49163225a2fc28b4d13522b6208c8b49154a2c344d48ad882322aa0c3c8b08c49025e245a8b0c653155e06f489d91490cde13ac55c9161189645a60979162a2ab423c8aa46818dda00543a38680a2bb423c8ae5155986245548b1508d84fe085263fc63b18b319743c3879b0f311b8e3bd86e29047208c18791349047208c8b44c3f8746209604e908d00c9208e41288270ca62abc8ad9135104644ec8a48c59186606bc8408165005e076461f8ab9064613ac61e8c490446140461c80b90429316689a9163104a208c89d9149026204fc62c832318fe209c3298aaf211e06bc8408c5702ca00bc11181d918a62ae410a84eb017214046324825a26a0c4c18888270ca62abc412913b22922fd484781af210242cc5f9816501c22fbc0ec8ab909d6300460683230a022ffc1fd80c30d0545a68ad8c69186a423c6278bf70262245a8add13522764524329915b00e6423c89780ef02ce42040c180b5016e06dc8b1916922da04d464c830f155e19bc275916b193545b63308bef22da0b345fd90b917f22ff4132824d227d45b6606913b2292194c557866f09d630448b5d161157145a6300860b18ca2fcc0318493061e19bc54a8c67071e17a28b3d167189e05045f95167827204dc5fb4c9798c6325c09a8c0a90470c3c411515ba26a44ec8a4915b189a458c5fa813518ea31a4191916598e608946355163861e245a8adc05901da04b405a80b70372320433785e5190944d689d91490ca62c14423913522b631348b180ed025a06c40dc8c810cde13ac6429161161d458e8ad913b2292198c3058c3322c62c3c23b8c7f15f212644955163a2ca458c57c51658cc6459c0c89164a2cf07648b2c92b020a26b28b1c6630c1611da8b0c6630cbe)) (q (ReplayFast.packedGroup 6 0x3136118830922f6430c8e7819900a209cc04e869f0f261c2434a8663032631346478c19007a0e7c1ac808108c2045c88f4c4d84e6473c118830922f6430c0288c4d0372320467991d51859313613991cf04620c248bd90c300a2474c62d8c15189a475601e90f0a3a708c4184917b2186473c0cc805104e6027435187830d661a7c3c9868d016a02bc09a91d318ee00f41cf8064a3a745cc8e8c2cb0429473e8bf837d061245ec118819900a2103420583ff21d6321466b8d1b1a260f5c0d981b9185e0bd464d8c6702de473609a9134a10f05bc4d04ce584e60bd4008801302b60f0c11d415382a63394118815318e60c248bd8cc505ea066402886612366339c8438c8d0cde338c0dc8c57026a44d40b5816d02de30f461082612111421e0d9829f8cde338a0a9c0b7016a179414f830922f609bc0a9823121860664028865f210e46fc04e91cf0d4631a464583310f060bd456d87130b4e47328dfc409237d473e0d990870cde32ae1128caaa10f0894656429f861245ec13781530462430c0cc80b701520144329829f190a326c8c781b10366319c68d80e7210e027435086a30f2a1e0c361871302b612bc685905107a2340419a834123930e041cf8cf4853f0144118830902a645ec13790c303320a7c8e485a7237e027435187830e2647368df80b701520144329866f0bb246ac0d98c9320a20f44648833506820e0c1cf8c8ea35702dc05480510ca6341c82883d119fa0cd41a091aaa37f194c8cd840f237d472e1b28556853f430c63a829f2393322c8e2c1b3228719bc669429f8332194c17a866f053e450c37387950d4202748cd91bf881a06cc8685191a0a2341a8a1c29104710a7e204809d0d421e5437387210476004c1e3415382a60a6418480b7016a179432f81bd0662054c149917b04de08c4330829f190a335c13091c4a19f1e0c867429f861202dc05a80af0152194c112829f042a46fc8a480330b4e464214fc231061245ec861819900a2175404e86a50ee61bf434f87930da206f432982cb0632173463a8b4705ea053c66381c905a6450a0a9c65f037a0c2405b80b50bca0cc48bd82310ca60a7c1488b4915ba2d941198cd718e219bc0a9814f061e334c0dc8c5522cb04d48b2429f861245ec05b80b50bca09bc32f81bd066208c40cc8051063e430c14f8add16ca176c8c750eba1d634042028d0aa38f1a7c04e51c5863e0bd45054309816e02d42f28308a38333942b78cdaa37b0bd457f51b984f609dc6614309861246be661822119590c26184866f234f469c65e50d1a1a2341a8d5d1b919e5469e1108caaa34b31b41118c728df7194c37d518b8b4e2c1237dcc9305ea169c2578b0486130c240dc8c5304423142184c30923161bea8cdc653081210348d3518b8442321c11181b32316466c674832319c54686089847a8eff1e6c3bf85fea337028c05a82230556338a8cac2450469462e274811922a1461e18591aa8df702d405b86fb238d45763298c9d94fe0c3c56946fb861232240d9866f19791a6e122908886131a6c64e82210232183430082e3061208c46358199026a031c13b8221016e02d4028865300d6039c8b991650d6a1acc3b987830d4a1bec04e83190bca053c65686d7955e173c558469b993a08c41848135033202d40288c6d22e61a6c3598c1d0f061bec36b8caf04e60bd418c4c9d846204d406380b500a20b34636869b183a45740b5816d1872422436b8c9d0cc209828bfc0b7016a17928aec69b183a08c46368135033202d4028913505ea32bc36bd189224232c234dc23118da01ac1848135018e066405a80a900a205bc0e491350dae0bd43b98caf0d3608fc122803700fd32760358199016e02d48c48caf193a09cc17a81e9226a05b461c9089048a08d42f286e719861e548829180a26b039c035913102a942760b581c9213a1b52898d09d0d890c26185831b026a031c1188199014602d4028913118da01ac8b986af0d6a1e4c3b986950d4a44d404e8c9d0076089465882a5231609141848c1ca26b0c7c8c38cb0a263088c8cc8ca0a16b156c2f4430982de01fa118c199016e02d40548653036e06bc8d0915d061208c48988cbd191247148e08caf2266090c122802f0066059c1e8816b196e01bc85a831f196246948c48773183a1a6c03f50b5826a471489881c922ca1b5c8bf877318721a6c897807f183908c60db908f016e02d48bd9195212a46f411850958ca61804305806d00de42546664231a2f606bc0cc80510462322c0639135216a027289ad17b016e02d413d85e519ad42d68ae81af22f6322c09a91c8846345740d7908f033202a40288653216a08c489a8135233630d4139803701de02740b3869f02d61e4c34a807f049a321a118d0b5061245740cc80510462000c8d74231a16a0c248ae819901520144329823102ce03848d7c11f0d6a1dcc35291caa16b02fc85a4231835e08c48d78273033201448e4809c846306640288231216a47248e5c27301394726184915d033201448e486a2a33730648978c34a16b052485c81af016e02d406380cb192a30641eb919b192508c60b5917b029242e40d7819900a201e405f91cb0462093404e869f0f261b4485a51cb817e0c248ae819900a201fc34c91c98f061acc0925195a2f60c248ae81af036e066405180b5015201443298c9919a6) (ReplayFast.packedGroup 6 0x1aa6354809c81370124118830922f6430c0cc80b7016a0144329809b036640ac6118c41013a1a843ca86c30dce1c848bf8c3520a2327c62d8cff8cde341a64fcd1b095e1de261acd010cde33f204dc0490612066405b80b50ca630d40dc809b205633fc8448c3720a2346417a911f218a327a88fcc670812317a862c051239930de0dc804904620c248bd90c3033201446488c5d186e039c09a9130a11345ec6658d1918a140ae139917b199634648d54cff813630d40dc804904620c248bd90c3033202dc05a80510ca6027435087950d861b9c61b90511a32072467f8155001e039c11d90c518cd33fe61a809b05ea072635187830d661a7c3c986d1061245ec0e48c8a986f317466580e722f1026e61a81b9186e45fc04d8c9fa37e326a04dc30922f60124628809b029a053c0b5823121860664051805102da05bc64f8403081243fc62f8c45184e4224653824503d208d437487830d6644d264fc16f013605340a78779211630bc1fe83c1048a344c11c8cad216e1ba43c1867c98a344742048cd6986f0c248bd8c37235630d40dc8c37029e0124118830922f6430c0cc80510ca6027435086a30f2a1e0c36186e70e421acc6248c4d20a2314464d8c9318b733942d383c698a305340a7816b037208c4184917b218606640b6816f226a31446184c4d82d632440b6816f18863094844919519493126118830922f6430c0cc8051013a1a8c3c186b3009202d40578ccb1916315409a91730596086c2bb8cd4986f012418480b7016a33fc2f44c3586120124620917b184608c4861819900a2194c17a8273013a30dc35087950d861b9c8bf8155001e08ec61a8cfd1a3641443694c35809230d2620c0b7016a194c2f291ad19fa46ec8c84c3782d60c248bd8049184609cc17a8231218606640288653013a1a843ca86e722fe30d467e8d1b193241440b6816f1a0e312461685a72112091411c4c35895e19bc3bcc6530ef1308e88e84af19a51c262e68b0682a70df4893404986120df48bf823122f6430c8e7819900a246ac04e8153009206c40d991268d37450c66b4153a39e45fc1848231016e02d405780a90ca6474c1e88c5b068231da024c231061245ec86191cf033201448bf91ab013a1a8c3c186b30d3e1e4c368804902a6335c8ec8c8a82a70124118830922f6430c8e7819900a245fc8d5809d0d421e5437386c302a6028c05a82f502aa003c11a824505510126118830922f6430c8e7819900a245fc8d5809d0d421e5437386c302a6028c05a80af015205ac34d8709223e308c17a919702b6003c072823518820914024808e9847322c0b68c3a8e131a6c0b5870904620c248bd90c3239e0664028917f2356027435087950dce1b0c05180a9186a0bd40ad902b0022003c6118235048a023c8eb83a3185130d63848231061245ec86191cf033201448bf91ab013a1a7c3c987270d1a333c64583a3193e00ec21a81c100c91a6e0b58231061245ec86191cf033201448bf91ab013a1a843ca86e7029e40ac61a8005007630dc64f8c1b0d3608d261ac30922f608c4861917f2356473c0cc8051013a1a843ca86e7029e1a8c3c1902b029a05ac3598c4d037246d48e28c4f186a476e0988120a38b05b489a8c30a36b08c4184917b2186066462891351832322c8da8c8698a3315460a8c51236b42248cac1e9232944d60288135024140ae0b78c8b190e07a41268234989b45fc8e78231061245ec861819900a246ac04e8709029e05340b586a10f2a1b9c33d80b7015e02a433186530cc2182c0dd8c4d02da05bc89a80ed184640ac23a836307a200d41fa81e721120054122833b046a333289acc4b0cde3122611c30922f645fc8d591cf02a608c48618199014602d4057804b008e307c8cb8c22989b0c248bd917f2356473c0a982312186066405b80a3016a02bc05486531936322c64c91970df6323c1a083d08e1308c4184917b2186473c0cc805122fe46ac04e86a30f061acc34f87930da231348e991b519ae33348e28c8b226a1c248ecc1c922851c2619d86a10f2a1c8433d869f0f261c248e78231061245ec8618051193e00ec1f28cc9073e0f141ad814d03fa00528dad17f189a474c118830922f6430c8e7819900a246ac04e86a10f2a1b9c17a91b5046a09148ec51b5a2fe31348e982f504620c248bd90c3239e066402891ab013a1a943b986fd02a6028c05a80af03ce45ec8d58215059646d418c51d982a6028c05a82a8a3af08c4184917b2186473c0cc805122fe46ac04e86a50ee61bf435187830e26054c05180b5015e0e0c2ad91d584360a94165831b0631465e028809d0d4a1dcc37e86a30f061c4c35087950dce0e7c19b83830ab6085c10d81e7059608d48cb8318a3a70c248bd8231238742e48dbd12919090f2e2d383ca839308c4184917b18e2066402881c8a26b0c248bd8c8b046231c40cc8051183e05bc3378cd3039306e462a813522e644d418281c8a35709cc8e14c4da39e45fc118830922f6430c0cc80b7016a02bc05480510ca60efc1e883d307ae313466b8cc904f6316c04e4c4d866a007c0188033239e45fc118830922f6430c0cc80b5015e0144139809d189a316c3378cf498b71a8c3c18713066a00cc028839f236e0e0a626c231061245ec86191cf03320144139809d0d461e0c38980b5015e31340d991b72355))) (q (q (ReplayFast.packedGroup 6 0xc2605f80cb061132ae6798cab19c533ce329905119e6346c67e840d04ea014404e869f0f261a8c3c1871321f6016c35087950dce1c9c024827f216e343c8f591d90ab6085c0f385d9047547ae13a80130476173421b50fb9a3633f42068051197a157c1c24ce9813632646748cd299e7194c8288cfd073e0e8c67983d31a1d33a603b908a993319fc04d8d1b1a0e43ec06380c9017e32646718c2d2312334c2d382f523d609fc8118ce8a3d7032c6878d1b23d647b48f7c5d3164147b63048601163601842c283b515d547ae65e8d1b0c12180467e91e98b1a47862af8b1aa31309f48c450fb8136341c33f809b1a3610240358051034a09ec04e86a10f2a1b0c373872121f645ec62d8cd2a1f719fc04d8d1b081201ac0d2805104f6027435087950dce32f487d8cd30b4e0bd40f5823aa1f7026c65e867f1a36102403581a500a209ec04e90fb0446338a87dc0750d3e1e4c34a809b00d609f48c4823f185a09148f24c23829a005204dc67f23c2026c87d81a700d647a413f91eb23d209fc61151e9a3d209cc8f68c238cde46b41398051013a1a7c3c987270d2a194c8288d0119ce308c0e4824b23c947b63378049216e46b4028809d0d3e1e4c393865320a234046118d12a393029c15550fba3c219fc87d80770ca602e41e88341066a09a482891ad034e01ac02891c9013a47a605f80cb0cde07228e4c66f0d461e0c38991ad00a2472468051e7873e0e0285bc0770ca642da87dc67f23c2026c0d3806b0cde43ea8f1c34101aa0fe287dd0fb017e032c0e450fb84e646b4028809d0d3e1e4c39390b10ca641446808077235a01246118d13216f104406e90aba1560f42611c3a3216d1bee2e685d321da053c4f7409ba3c201dc33f91ad034e01ac028865323c602e413483d1066a0d048f3917b04fe308c6648cc50df600f4064809b013a01e434f87930d2a43ec04151e7a3c6479c13e91e8a3d7032406591d707ae337a8f4c67f0cde42c68588cc2a3cf19fc8cf51e3a3c219fc8f391e322f6467a8f3c077009202f406480bf0196026c12180250176104466f91891851478e33f91b923c246b40d3806b00a2027434f87930d2a19bc8f151e5806e020a8f1c07700d6012466b823f048a32b480f803b010630ba8f0c67f095e469e3378d0a8cff19fc8d391e1191d469e33f91e1225619fc8d391e185020a1c8efcce323bb088c65e51a7a34e17928e9c3fd00a20cec8e951d980a2474e1d18382a34f19fc6838d0f0cfe108467e83a3067602b41fe80cb00d601440d2908b19a609cc04e86a30f061c4c1c186818ab6178233fd1a70d020a1c1408269017202ac25781a700d6194c8e2905107ae0f4c1e8833523ae177c2ad919500a2102c33f91d2a3af032405f8c20a3a701443898383073e32cc1118cd8a39f33148e6c223195d4716143828122ed469e3408287050209a405c80ab095e194c8bb905107a20cd48d351bf8e4e10da8d3d1a7237732e41118cdea34f1bec8caccb522f3088c66d517799ba43161118cb68d0344ac3404c4d80ea090c0128c4c8d03323c340827321891a06257865304621a0403b841d004e0f42626c66100ea08fc62680baa18b179403584af1a06032c0d380510802027434f87930e4e108467b83a3218945460088380a18b340c20090b789d610d2340c4af04623124340911ca157009c05d508b9866469a647c41d0bc9313606b8266989301d414282430066194c20e83d09883105c61bc2850bc91a0625780490cc6194c330823100ee10741e88033066a0d041fc80790d021bec04d828504851bee03580cb074642aa340c26904de02ec12180d5198908c66668075186632dc049c221194d012605a80b70462012405f80cb0126305c63e83d70bca474a049c093036606c48a84309985a0f5c68741c9985e0f5c689409b99a6307c66784af07ae3332049c049018e02fc60c80cb192a0f5c649809306720f9464740938092031c05f8c19019632541eb8c93061245ec645917f1936169c049823121861bec17a8c990372313c073917700a200ec0f48681047501261848231016e02d43298049013631e48288d1923a5026e0248231061245ec8618199016e02d4028809b039206c40d9902b1882027435087950d861b9c3908c371a32194c61b90510d3646548bc8c66986f31748bc8cca8393026c0248231061245ec8618199016e02d40288653211606e4815917f189230dc82881c9189a1b0c3ca86a1013a447c17a8b05218a176c64d4c4d85ea05620e4c0b5016e0c24024902b046245ec861819900a231440e4809c989345fc84581b901360124118830922f6430c0cc80510ca6312462691b520a2447c07382f5160a056c2ed86c519361de43c1816f07fa19f46178d13216e32b28dacd01192243ac201816f21fd3136624917f016a02dc1848049211640ac0dc809b046245ec861819901460144329809d0d421e5436186e70e42327c6269051232b44c48bcc0e722e70bd40ad513198be449e67283ca989b0bd46264c49a2fe02d405b83090092422c81581b922f63144624508b8612422c05a80b7009240aa845d17f06120124620809b046245ec861819900a2027435087950dce1b0c86181992116056417a869aa1170664051869b193e194c17a8c4d160a4144369c66f0da5327e64d908b05ea09140ad800f0469) (ReplayFast.packedGroup 6 0x1c8462d433d86fa182430091e91971055604d80490ca6306c17a8155077e414420d8501067a1b1437d884719b247b490285db0ef1336620191ed0ef11bee329809b0836414465a86fb230a45e237dc65320a20efc0a486630c1218043bc858d080643fc67c8079202246d40c986fb135d1b1619e809b02aa106c60d82f504e610341ff86c523da308603b865308360f441a080490a020bd4117865f0cc246148dd83d7202210fc1318331184208e45768a0d052a2b3a610c6630292064c66c8c21191a0e7c84346c580ee194c04d841b07a20d04024850100d605243318cf5203e0724689839f202210fc64d8193210d0cf6329809b0092055420d85010a0601dc1e88341066a414460d8273034a01ac028809d0d3e1a8c3c987830d2a1c9c38986b3067a33b401e86c523f2211c66d900721fe092c0415007875210d2423c0770ca60f441a080270cc209fc85b80bb01aa0792362c15500ee194c04d841b07a20d0482880490a020cd460d827300d60694028809d0d3e1e4c39386a30f061c4c19e8ced007a1a843ca867b0d2a140c0f58015029a446c67d83ad08690cf6028838104730e941cf8cf082ab306c17a81a5013601ac02480510ca60cf41fd85010a0632cc11c8cf700ba121462f8d0501ce04e409086af0d6a1acc3c987730f061b4437586c502aa211c68c8d0b0806340c8088c93039a05bc18f8c2719ba01c413f8ca69a330a1c68c484787f609cc65b81eb0476176c1118d0b230a337211cc09b18360cf4659865300920fec280850305ea09cc0d2806b08120ff41e088471096401c8f690eb2406344c24286af0d6a404422087930ee6326c64b8b2101761b44375827f039a08e414a8ce6a00f0fec30686012276461487590071986121416682e314e944ee27486530c1a180432f9205090a0b8c89d8adb0662404449591ff02723432902c6530cbe33e466d901119220cc48e2c31f15b532ce1be840507fe43ac68191c522550cf660d8273034a026c0358051013a1a8435187950f061b0c37387210d660cf46598c5b19ee121462f80e7024204e46824cb3867a306c139806b034a014404e86a30f061acc04d8beb240647b4659520380a2401c07381210272345a900c27f0bc932ce04d8beb183609cc03581a500a2027435187830d660bd48fc8c99200e32cc8fed1fd0bbd47fe87a8c60a3fb088c8e04cb3850232ca803cd01090a319a64cc1a500d63262659cbeb0092183430085e51a0201742428ca705c6319c166880a97d7107c2118d00867b306c139806b034a014404e86a30f061c4c35087950e421b9c36182f5013613a46598c5b17d6168c19e83808b470e94682433d8dce1b0c035801100260cf40aa823b046a133418185a3200d47de053913781720aa262dc1a500d6316a876d0ed163932ce04d8cb3226e342c8f9c42323d944de60d827300d60694028809d0d461e0c38986a10f2a1b9c3618ce523fa0a1c8f94cb3a3ee32cc8bb47698ed21e6c3d486709967306c139806b034a014404e86a30f061c4c35087950dce1b0c117809b19ca32cc6649195051244dc1c351fd983609cc03581a500a2027435187830e261a843ca86e70d86026c6728cb3232947de04d91f71956342a8fbcc1b04e601ac0d28051013a1a8c3c187130d421e5437386c3013633946599195050247ce1c091f1874a345a8cac05119920e041c383a50ab617a468b4cc9882a108c6894cb380a247ca60dc1a5013601ac3298c1b00ee414420d83d1006632cc6478c331892090c13e9195081a42c2647c0770ca6106c1e88341009214041df81490cc6197c88e8cc9081a0ffc1cf8cd7199e0f5c6479011087e307c0c9828119160cc40b78cc5063e26ca659c653083601dc1e88341066a00cc828805123e230cc6248243237209f404e86a30f061c4c858919500a20e041c3839f0abe32ca8f8c653083601dc1e88335077e014488e91f70e261e0c351809d04d2323c8d54c1b813601248e791f118361034875840918a2017403a8c33220a088c66e827d194d306e8f8827b034a026c0358051013a1a8c3c187130d66306c8bd8ccd23f63346665848518aa039c090813919a147ee8bd833b23ef01441c083a519a147ce1d18380983747c413d81a5013633a460d91f30136069413d806b00a2027435187830d6647dc8fcc051196a121462980e7024204e465d51f784f6014404e86a30f061acc8bc8485044647d6028919319c2315c09c8124a3e709ec0d2917700d6014404e86a30f061c4c19d90dd07020e9465d50dd86760144611c09d0d461e0c38991f2983701d40358051013a026c024827d231208fc1218245004a079c60d8c23194f198c329865f083e140405d80dd01b214b2611c69f0f261a5403591e51849306e0358051013a1a843ca867b0d3e1e4c34a8c1b0076088465b8c1d0676308a60dc6a10f2a19ec34f87930d2a01ac0288ca718360cec01b8c23984601fa674c27b00d60694028809d0d461e0c3898ccd195e4374665848519d1437602890dca3e7157c1c351f18136473c8d7ccd700ea30cc8d751cf8846473c8f6c2870bc9473e2118cab186e473a8f5d0fb19ee332c1fe8c4119f143ee20283ff199a31046814cf384de09dc6584ce999323152655c42323093266073867f859a1a0a04dc67f013632646748309861201ac0d282f51955)) (q (ReplayFast.packedGroup 6 0xf4c808843f032633b48da8cfb0756271a0e6c65307f60124280806102920df420690eb1a2642dc1e9843f04fa08e48c78ae282e7194c0b991ad1a3610342049191186905ce1fd918481d30694009806b00a203a40b991852372027435187830e261acc3698cbb23f203a40098173034a01ac028804900c246148dc809d0d461e0c38986b30da632ec34f87930da2194c280850309d218343008c9923fe4044652848505c6313c64b918703991b4e028920323e21c620b9c0610ca618243008415083e108c66481c91972163407540e9994646148de81a500d601440098ca3230a46e404e80610ca603a41be905102e62f0c17a86d316092f0e02e80490abb19bc6878cd301ba30920b9c1a500d6014404e86a10f2a1c8437386c300c246bc672877881d346e400980610ca61824300858d186a03a4075c55f178217345e140e98d421e5437386c3034a018403586531a362fb468991af01ba0bd40f58b0502b2056c11a8b030cda327c07280eb01d2091418185bb0aba400c6258173217e30ba651c013194646e46748c35082633ae687866f1a2533a6304860106fa16348de81a500d6014404e86a30f061b6405c80ad00c2194c674855f16060bd4187866f19a6437c1054ce9834a01ac028809d0d421e5439086e70d86018468d8d13235e10448d38ce599ca0f12651c0b9034a004c0358051083a105c2108d03197233e419d8277013a1a8c3c187130d020e1a1e4c71101271e54390401380260fec1ff840307fa46143bc4013834a004c213806100d6012402886630ca6197c0498501230a46e404e86a10d461e543c186c30dce1c8438986b301360f2490191f900ba41442428c99226214b467480d9184b01d413e80ba8793461403581a500a2027435187830e26026c6528cb4813701441d1871881270694009806b00a2107c211841b2372027435187830e26024c65a809b196d024e03581a500a2027435087950e421a7c3c986950836107c05c80ad00c2024c1d18beb19ee0f241e285a7000e3092049c423083e106c652806b034a014404e86a30f061c4c35087950d86018404982f5046345440ad409380d60694028809d0d461e0c38991af0abe474c04940138462004c643c65308020ff486840139a2a08c48c291b9186a46f4329905100d60694028809d0d421e543908061190e0eb40098ca319fe345a009c39900ba01ac0d28051013a1a8c3c186d90d421e543618061066a004400983972412056a643c65320a21a843ca87210d860694030806b190e422c17a815902d633fc0248c8921f233aa845c65320a2328e35087950e420184035908b235d321e35087950d861a7c3c987270d1a0694030806b00920144003801100ca056c0ab822105ea05ac65191af190e43e606c915a99ff0f2c67f508b8cde0f146834d158462014403090f907f601ac0d291b9013a481c61a91bd21160eb468a52098ab60c3c1054d158cde3452903c6a10f2a1b9c36181a500d61de48d78ce5240d46f665e866f1985422e32990510d421e5439091bd2116481e35087950e420fec030806b078a1de2845c3fb015a0184035866f2116341c1e58cd2a37b1a843ca86c30d3e1e4c393868d034a0fec053806100d601240288007002201940ad815704420bd40b58ca3235e321c8adc32303b5321e21386630ca6197c2948c8703822ed42e68438a1f306941fd80b9015a01ac20e842119ee32d413b809d0d3e1a843c987950d2a1b0c3738721078a001c6728c259996462411f8c25048a020a652c221194908c6118918523720e8c1ff806b00a2069404e86a30f061c4c38c4c1d995e462460e4c89884e197c331852900c2194c68d8c9b235e142c8de471986fa0e041c283350676446c87c8d0a84630ffc0358051034a08c48dc809d0d461e0c38986a10f2a1b0c34f87930e4e1a340d280a707460ffc030806b009201441c08385000e0044032815b02ae0bd40b58435235e140c0e0855f03ba3222118c41d034a02e405683a307fe01ac0289207013a09cc13b8231195e0cec8c4823f07023074122871922b64792903c0510d421a8c3ca87830d861c4c1c09205834a018403580110676056c17a8230a3d31b440e65179813a1a7c35187930f061a343898065000e0e0289dc0d5203d32ee206837d00a232ec19a833b223643e42d18384a237194c843c07707a132ee206805107020e1c1d2855f197530662e990ec867b088c65a409b8746014404d41559926459462f409b86760e02030c09b0092194c306860102aa02f406380c9017e032c6468c5b05ea306403880610392407c87f833d2022324c6488c89090a46141718c4f19362ba616685a714e90cf60e484e90c1a180468190f523fe32e417182cd230a29d42d38d128393105420f8cf880c3026c0aa80c7017e032c60c80710192323462d82f5017a0124304860106fa018480f9185067a07242c683d719720f742af823907722ba280fc05b04fe02ea030c09b0836018260cc6531852404460c433d86fa194c3048601230a163419e90111926326c64485a723c10cf66818d130b4e0cf2646c653191a404466f4c5b8ca6306c8088c8b2312306260dcc292312333a37dccd7231230ba030c155019602fc06480950136014420a8cc91a06337c614833b2312333c17a85a70d8a1e54388806123de0e0a362c6c30dce) (q (ReplayFast.packedGroup 6 0x5660759121044603ae009806100d601440d2829f19ce09ec04e86a10d461e543c186c30dce1c84359815919b60394075917b224e3312075cce7034a03ac6584159802606940358051053e339c13d809d0d461e0c389809b062245ec0ac431199ce337c0b9841519750a7e009809b19be105c8f6809b0026337c20b81a500c201ac0288cf3013a1a843ca86c30dce1c8414f80e5186e3394662429f8026069404d8cdf188205666628159074a338204dc01300c2194c306860101360fec1ff840307fa321c3bc8cd901ca0c448288485196e0a7c8e7431187fe0cf214fc2e318be08c617a82cd14d9039632990d28137039404d806100d601443298231062245ec8d581a5013a1a8c3c186b3053e17ac3378b0717860bd45f6429f81ca0c448bd91ab00d6014411881a5013a1a843ca86e70d86052414f4311834a03948dc806b00a2027435187830d6608c404d83110cde088c8fc8cbc8623039484d8230853f335c8c786d68463004c072809b00c201ac0288cdb19ce168c0d2827b00ea30cc04e8cb10d461e0c35980eb853e12148fa40e581360184035805101ca03ac8bd91ed04de107421081a519ee0c4466540eb834a01ac028809b01ca09bc04e86a10f2a1b9c36186fd0136039407585e5050a4732075c421067903960098cdb084234648fe8cb081370694075809b22f646ac0358051013a1a843ca86e70d861a7c3c9872700c2004c2d180e50746012437e865319ae17ac21c866f0a061404669409b81d6039403580512372026c0d2809c81371a8c3c18713013505ce14f8ce681d703948f681a5074601ac02880eb04e6027435087950d861b9c37e815980d601440098273013a1a8c3c187130d421e54361822f00c245f411840eb802633cc0ac80e500d6014404e91cd18920a1485a80ea82b3004c6628c49050a05ca072c1a500c2004c1e5917b01ca168c8d5806b00a2027435086a30f2a1e0c36186e70e26056437ec2f50daf0184035865302b62c1c00782930469168e329917d0e12339a0acc653198a335c2f58bc50cde176466991d308363332072c1a5083a02e4035805102b210741e5917b0172004c0358051198a09bc07243cb834a0f2c8dc8013079601ac028809d0d3e1e4c39385a3074610dc2f590b08797004c21183cb034e477a2d1cca119610f2e20e80b902e7004c035805119e603920acc27301cb05cc04e40138092004c02d917b04fe03941fd8159079642242f291ad00c201243298bc305ea1b4441e8ca6879705641fd827f06fa101420581c9216e461487541c98ca6343c68188470a0105661fd865307fe100c1fe8c870ef2140468c884719ed03960d2815901ca004c13f917b00b60184035804900a207242f2902b013a1a8c3c186b31912467c32986d6839307241e585a30da719bc5e145a38796344c2098d008797105c2108cf882b30394009827f22f60184035804900a2194c1e585e52356027435086a30f2a1e0c39087130da61c641848501108e05642d1833b039a4652369c01304fe03941e585e500b6018402486530da61b5e17a883d0cde02ec06e8d1287970394009917b00d601441e586fd2356027435087950e42039437e801322f6018403586d70612105420d8cc9039a340a37ec423082e343a1e5c0e5002645ec0308051079646ac0358051013a1a843ca87210d86029c072801304fe016c03086d305ea465c0ad866f19ea004468983d3078a469a1e5c06b083a105c6818ccf067609cc04e86a10f2a1c841e240e5834a0394009827f00d601441e5902b013a1a8c3c186b30dfa47b4644c27f22f6016c03080490ca62f0c2809203108e2fb417a8b05107a169c6538cf697db01446684bc38ca633f46698d1b20a20bd48c58d0687970394009917b00d601441d186fd079646ac04e87198d461e0c38986a10f2a1c84361801322f60184035804900a2194c1848501108e0e040ac801122e50c26030806b1a36334c18481cd1a0d1bf637e80e5002609fc8bd805b00c2052402486530e32036405d883d0cde463a38cc4e90cde322237ec0e50797480400941cd86760f2a072c1a5002645ec0e691ab00d6014404e80e500c2194c903866f0dfa0bd4384c70916091bf6669841f199503960d2801322f607348d5806b00a2027435287730dfa1a8c3c187130d421e5437386c301ca029c13f805b00c21b5c17a815b0022003c8ec82350ab609148ea46d7a2f6334c20d81598d461e0c389917b23f63332072c1cd00d6014404e86a10f2a1b0c1d180a7002609fc02d80610ca61b4c17a919715c605640ad866f19ea05ac07080e51896012c1b481168da719bc8d741cd802645ec030806b00a2107421081a5039a332c67b82730623027435087950d861b9c3908ce4839b01ac02881cd013a09cc009917b0622331a0e6c41d03990c4620e8423014e004c13f917b00d6014418881cd013a40841398c8a8623109c009917b00c201ac02886630cbe06f429481cd013a0c44285827319a50c46329831115fd0736009827f02e71a04075c6a30f061c4c35087950d8648148ec40e98ca603aa009c01300c20124329860d0c02069407483fb02e614048c28503039a1b44828848505c6447c8c386d3220a0b3436b46d38ca6344c9018d1720221abc8b38c9b0f2647a2368c65307f6012428080610292198c8758cf907ae) (ReplayFast.packedGroup 6 0x447462e8c4300da04c404e908d0d460b2c8674425a2f6004c21390b9084a15dc34d8d1d0b4e1b4e33786d297d7004c0a980eb01d20f2c8dc8bec81d702e405980ad002642e40248beb194e106c07585a719ed2fb606583fb017202b402480510ca60a7c8478169005e0384077824303920efc828911d196a3174621806d059a04c486341c987f6004c85c8051039201b404e86a30f061acc38c85a7196e317c5e18c448e3301446338c4b1786330a0e4c3fb017202b402881c9195e315403782cd013a432488a429f81960fec05c80ad002642e4028865318f23214828912918f6462411f806f18d6305c122809d007643bc0414153817202cc05683cb002642e402486530e32423c0b4802f01de090c8d58153042e156c14f841b14da20961d180cb07f602e4056805100be072462f8c4500da00e40988824853f183430083cb0e32423c0a980b30ca602b40248169005e02e410b908d05ba156c12191ab0746032c1fd801300a203a434d806d013a1a7c35187930f061a343898383000e408c896806482a702e40568653009205a4017824301de038484780132172054c20d829f14db06a46338c5f0de7169c62a429fa356032c1fd8013217201443798a6d00da027435187830d660a7c028855f18ce312c5e1c2cd22251bce06583fb017202b4028805f1a1632dc0e48c5f0de631120a9d08f02a52c0e64d90b3185d1bce03681eb059a04c43794a6d99ae157c6574719802642e4642884722f61c62423c01322a91c66894841b22891576009914687970a042f2915f002618043058423084215741e5871918f91576009842301d210841fd80b3015a457c37e82810092014432980eb18f201b4139908f02d2027462e80e101de1a8c621878302621acc08f855d059a32d21e5c0130846108420e86010c160f2c63d8719a11e124a1e5c3cb22f6004c21180e907f602cc056915f0dfa0a0402480510ca61c648478169005e038407782170ab6474c02f871504e61dcc62a8c3b0d6a476a38cc3cb22f6004c21180e907f6457c37e828118e209cc03043cb8026108c074841d07f602b48af86fd050201243298719196e072463d827700da0f2a38cc013084603a41fd80ad05020124329871902d200bc1218847113b09cc13b8cae908f457c37e828100c11c66009842301d20fec8af86fd050231b413b8060861301cc8538169004603bc18480ba8dfb004c02480c7017e032c64a8c29216631f237dd1db188d1576009804900a2194c63c908f02d2317401780e101de310c098811f059642321e5d08f02d2317c070867e8613035406c8196846b42b434640eb802601243298c7901d6332a0e4c0130092194c63d8ccd01d743640b440e9835206b4632908f19010186340805f80a201bc87491d28027017c00980c9019603ac0638061191a05ca030c013017e032c07580c70df6316c030917b2285018600980bf183a031c0658c5b01d61bec024806101d2072461a805d0ab9072632986090c020df42af858d113a1572074c04900c2004c06480bf019603ac0e486090c02104c2c680e91869072632986090c02337c6898c1b05ea19bc5828d0f0b4e17646818b0320a2106c0e4858c81d703ac20b91850026032402480cb00be08d2075c013019602fc0648cdf1836017e17a801300c2194c02f8922813733742038ce2802703ac00980610ca6197c184809b235a0c441e582f5160a176c68d90110662326c368c31f15a5026e075809b050e443204dc09b0dfa1b44184801300c2194c30686010cbe0bd438c901106621b5c56982e3063e121464847198e324774368471981d61b44111910281371bf4368830901d6102c202809b0026018417a8719184232ca38cc22f0ca6198468383d704c630b4384c24b14211bf618480eb07f6026c03086530c1a18048f682f519721bf467c90511a06101c8ff90f5059a0b8c53646fd81d60fec8f6809b080a102c6818c211a1d1b4607583fb23da004c04d8cdf061203ac03086530c1a180432f86d119b603942038ce32022121419882e30daf461c8ae46d181d6026c0098405081633746108ce2861303ac04d801300c2194c30686010cbe0c248d683110796168c206840918a201d461986d320221b44198919b090a0b8c18f915c8da7194c86845a399ae01d4619909a879703ac8d6809b0ca6344c687840d08121b448288d0286234354673430981d60c24188911d080e473c6694311881643ec6478cd286130fec61b423599be33141428c4c82b341442c640eb81d6026c030806b00a206940ac917b04de027435087950d861b9c390831106120f2c13781a500d6194c17a8b0502b6003c07382350496091c87f8cad226219bc2d38bc3090a33da1e5c30906220694035805101d609bc04e86a30f061c4c35087950dce1b0c030865305ea2c140ad8011001e08d41238cad0bb20e1a184c311034a01ac02880eb02b245ec137809d0d461e0c3598cc70612335c0308bed0da50c260ac917b0136333c1888cd7034a01ac02880eb002609bc04e86a10f2a1c8403086530cbe0f2c8c3915d0662404418443cba2f601ac16582d3222e3152184c66f06110c4604d81a500d60144075815904de027435087950dce1b0c18882870136018403582f502b6003c11a8247225632a2188c28722f6333c20b85e90ae2335214fd1071985))))) (q (q (q (ReplayFast.packedGroup 6 0x16348f08c04813346140098bf50846004c04d80991819026e0098c068133108487083fb00c22274861809b0f2a1a843888743013a12bc21090e107f6457c0098c09180a0cec04c84f481370fec39086e70d8612bc6724099885e0e0204bc01317ee033c604406180262ff2024c2810555004e075801300920144329806120a2026c8bd842501ca025c0488099033e03a420d850122361bf419a8341211e31cc63c8c8518d208e428d838118fa1c3c80d8154812f194c8288077077e004c02480970ef231e40b4803107a2106c36940978ca601dc02480510242025c0b486af0062038407783d107f6104420d817302a6072484a809c8393014434f86a30f261e0c39386b302aa1bec6304155874617ac21b415380a2335c6338c4b1a2601b401c8131187d025e0098051012d04860098051211e025e63990c3190a0324206809d0d461e0c389809722360cd41a091e718ed039620e91ec813703ac329806120a20efc184833d01c9025e20d855c80c3004c85c8061013645ec0a9908f14da018404d917b02a6194c039804902d203bc07080eb0d5e423c00990b92356025c02881210ef2317c6228ccd026201b40aa85db01390556028909e8243018404d917b02a6194c039804902d203bc07080eb0d5e423c00990b9024246ac028865f00de0c4c0aa809d080e10241e083fd1896346c689813120220cc464d831f1269055600990b922f60c4c02886a30f061acc0aa85a70795055635187830d66014436b409b81d6004c02486630ca619840aa908f013606a40cf80e9189e404485983f4813703ac04b809b218a039204dc061237203ac04b815500e6423c3578653009205a401780e101de026c0e4822f06fa0c4420485a286fb01bc3298073009205a407780e10d5e423c028809d0d461e0c359837d044644821bec05118ae30f45e18cb08393194c039804902d203bc07080310046429c0b5908f17d61c6204bc06101d6004c85c809722f6054c84786af14da46ac0a9865300e601240b480ef01c2423c1be90eb002642e402881c900de027435187830d660c4c35a85a70daf476c62546b580a20f2e8ed8c3a86271bcc63341c980a2333462f8c4500da04c4850412199ba33142d38ce6812f03ac03091b9012e1804847837d0db5026e05c82430391025e1be86010c1216348758013190a31ec636855f012e0c4c876409780de004c63980c921b9018603091ed0796018407580130092194c0aa8073211e429c0b4816b01de1794142809b012e06a40d6819f01d2315c6188c55189e00e4859901118c630548ff916904960eb48ba409b81d601840aa8073211e0124357865302d203bc2f2828501c233cc028809b108e32bc6298c39196e01b409881210d6a1dcc35286d70139211e03085df0796088c42346d78c1a180417180eb002642e4329865f07fa0f048dd86d720220cc2423c0eb2381026e03083cb013632d42ef856f197d026e075815500e6423c02486af0ca605a40708cf3044603ac66e919318ae026c0378682904b12b4255900287970df41e5908f0dfb180436dc60b091d1abe02480c70192435c8eb43cb80c247b4423415580264692030c0eb002601240288653015a02cc05c83fb082e108c21086fd01d205548478169005e03840778243084a018466d8cf718ba310c0378131013a1a8c3c186b30446047c8e88cb480c303ac05c80ad0ca601240aa8169005e090c21280ef211e004c21180e9082e02cc03082170ab615c41e5442584e609bc66243cb904a3442030c0eb082e46ec8bb83fb01d633cc009842301d2105c37e80b900c10556009842301d2105c37e842107f602e46398c7b18fa31e4137806081d70f2c02486630ca6198407586af22f609fc0aa842502a6109c03b83d123c6407a357c0eb0026012432983090d5e01dc82883d118f200c40b446af86120f2c8dc80eb002642e402480510ca62c0c039908f214e05a40aa816b004600c407080ef04fa1c645f685a7196e33dc62f8c4503d60b3401c81311a0a048c35786b50f261dcc35586db0216082c233855b19de0e5c1d98d0897db423c6668c5503522faa38cc05118ce312c66b8cc31a0206a41668039026207ac38c8d170d5e1ad43c987730d561b6c085820b08ce156c67a8397076634725f5c65300e601240b480ef01c2423c00990b900a201bc20485a7195e30ec62a8131059a047c35a87730d4a027406380bf191642cc60f4b038026012463c8c8502a6017403a827d194e4512184c37d0c02182c423908f091d0a7e187891e82ab198c329830882a7004c8e140eb8796004c075829f01d2054c8bd91ab017202cc1e5917b084a423c32980ad009205a401780e1214e05ac1fd860d0c02423416582dd02aa42dc37e8c61199e1a6e036868282ab029c05c80132172408c155831b0d362c0c2d381549607319c8b28c9a8d3731548b28c8a884b004c85c804918fa321485b912882a703ac0a9829f817202b400990b90092194c20a8cc9083631f468181690b4e00bc1218cce82a70f2c07580b90092054c85b8cea82a7004c07483cb237202e405690b90092194c423908f02d200bc07080ef0486072406380bf0d362c0c2d38c932166309a075c3fb017202cc05683cb0026012402886530196054c07580e917d645ec8d5829f211e05a401780e101de085c21283bf20a2) (ReplayFast.packedGroup 6 0x563c180148e331e4c8e347078f261c7a382c7070e091be638386f88de31c1c37846e58e0e1b92367c7070d9d1afe38386be8e271d443a7470f8ea21d02385c7510e691b363a886cc8e131dec3b646ff8ef61d9233ec7a70cf91bf63d387668df71e9c3af46f38dfe1caa373c7730e8919ee3ca867a8dbb1e54385465d8f46197236dc7a10cb91b663cc865c8daf1e5c32e46d38f3e1972368c79d0cb917fe3c085fe8cfb1df42ff40158cfa005233dc67b00291b1602d908c8d8318ac345464d8c5a193235ac07520b91ace06d9026842b016c10a421d80b6087210cc05b0431085e02d82168437016c10d424380ea090a11ec075047908fe03a823e848301d412044c18ca61302261c6530985131632984c4897f194c25f439780ba0e5a096c0590259023e038808e8d4701cc7fa416380e6058a0b0c07302c1059e03981668d4301d48b146978026442a340c013181919b60098c0a8b53004c60445a5802630122d1c013180510960098bfa8797004c5fc433d80262fca18fc01317e108de0098bee83cf06c40e4c059213105ce0698071011e077407481da82d319dc7fb412180b206c409640eb8b8e0982074c6771ff1030e2e383ee813b1bfc39240998f261b0203fc0690186094c020807e812f025c04c801301d6301c03781af214e060c0b590b3211e004c3298bff17e644445f78bf104de014c0d4803f024201fc34b87950d4203a404e8c09080e4044606412180260914125913317f903ae0098c07012e03ac8bd84250cbe0cc404c806f211e004c5ff90fd17e62fdc02981a9063e04845f880e3025e05a40db8c0d080e42820b4c013211e2fcc029909d214d04860098bfd17fe2fa43298661225e03bc5f782632102092c8a58a23036e282c2d285a902423032075c09707a1026e071812f023d025e04d805b0132423c03986530c1a180404b81af02d200bc84682dd064645ba04bc099211e05243068601012e0b7407540978132052404b80eb9046026c8bd8013180e2ff407585a71821025e04d827f00b602640098c0701d6304404b817302cb01cc0db8230812f004c8bd8bfd0b4e1024139908f17e6014c5fb819f00de025c04e86a10f2a1b9c1728165048a08dc0f48bf881d70724189409b813201cc329809b035e05a401791630132026c847860d0c020b8c0d790b3029203ac41141cf80263002075c0130cc619846038bfd0b4e30448af83f481370264847860d0c020b8c0a48823211e01cc0098bfb180e2fdc5f98277033e0b3404d8c110b4e2ff413e8243005e42040db8172813701bc02a80130502457c604809707fa027435187830db2026c10581e703d6090c5fe409b85021a0204cc09922f6026c07582870bc215c4641409b8d6a0bd419e809b013245ec00986530cc22ffc1e581cf0b462b4c14882611421168e00991f32029073e04c865f065a1acc00e81ce8797004c5ff8c070ca630442d190110cd9073e8bd83cb01a601c40098bff00b6194c330828717f20984123808f1422073c81990148d671acc143805b0c02182c10a82d322b10f2e0098bff0cc6194c3308263079640441fa46b5813245ec030433d8136026406c827f067a0aaa294c1b101750cf600983231801072613f85710bc1026e0098c070132026c32f833122f6004c5ff833d23e614a204dc09b0132072435a46c3871e123a35ad17b002630445fe84090b4e0bd436287950e221ad4602801322f62ff417a85a7164230642bb8c0e8d6b102419d88451642174c1c341c98392026413f91248627004c60741c9839202648bd915f06251ace2108d188627004c5fe82f506251abe03a90008d4b0a142f4469f860e29da336c01317fa302417a85a72299168e00981728abb004c5fb4529802630445fe8bf70b4e0bd48e2409981320f461e08013221e2fea1e5c0130ca640543848bee8783004c5ff437d8d4a027219ec0130ca62ff45ff8bf7202a0bd436840e987fa440204cc0e50026301c19e91b901320df40d980e9231201ac0098bfb18222fdc5fc8bef00aa10240a9c041018243c2074c60d0c0203a4171833d02a50df60e4833da2fe0262189c65f0cc614a40098653202a30346048bf70a162bfa188c013059a2fca11cc0131821054e0098bfd05ea054a074c099016e46140dc81c881330264072c01317e9026603580e5013201d413e8243004a08fc1229189034a08e4184801301d2301a184c0dd082602ea074c013182210245fd805501d108e604c807504fa090c0129189047e0914072806b034a43ac87080e9039208c606e8415017507260098c1102e719bc60640e580262fd404c8173084203920b9c27d0bc9039603580e522be026403a827d047e09148c4822f21c247ac074c01317f630245fc8bef04ee01040628083a306020a04cc09901ca069407540e5834a32ac07440998132039407580610c1a1804171889d05ea05cc65b8c5f1a1601540f580e7059a29d42ec820b0dba1d1c35b812682e70bd4306860105c6054a0aac98d0616267a0a9c01317f62fcc5748c1081cb004c0728bf4824319b417782f3104903968af82810132198c330806101ca01740908ca700e20fd2090c60d0c020b8c009865317f62fcc80a823081cb18043058cab09250266030809901ca03ae8db8c7481cb004c32986090c022fec6038c1105ea169c5829015090a)) (q (ReplayFast.packedGroup 6 0xf747a245af910231a44498c75115a20042678c6b0c36170c2d74c2d80de01a472883e518663f622d7c177119e01bc0368c7d18f619d4463886505fe30b42d74c7d82ee233c16482c70c8e18343354c7b8c92180c2a94c75910231a44498c6b02ee233c035806f0ce631b45fd889f0ca631d43354c798c22155a63bc70b0db531d64408c69112631ac037806b18da2fec44f865318e6186c2da85c7181220043848c4b0da531ce32b8c731812170c463876b117a14cc38f83550a8d31ce0bb88cf18e319cc3354c6d91961cfc384806f00da316a3ecc49d0fb131ae63584df115931ae035806f18d62fec6364c6b98d631b626c889e98d71cec3a58495098e13ac619851098d3138c4104c6789d613242894c6589ae114423b417782ee318e3c3915682ef05dc45e9091118e31862dc8c0698bf1cbc3ab85470bf211a20bbc06f00da05dc3c3909118bb232c62dc8c7187f16dc61f4c4180de01b42da8c411195312e17d8842985301ac0348c2902f905de0bb88810c3e312c45684a10c7116be2dd86d70dfa16ba62bc6350925314e31a82dc82ef312c45681770c3e18e424b8893189f0db423cc44f08f1312e0bb8c4f18a6312c1b6847c98ab19dc2914c5389ba312e4498c4b0c7d313e30f8881189e18e2628c6d30e1216c2627c1770936224c622c4dd1043113c23b46cb8dfa1bba0bcc7870c7d05de0bc81771126134c3f484cf104222b20bbc61f022618ec0bc87e90d96227c32984c70cae1e1c8488c0902ee19aa61ec3730aad05de0bc865b00d2040403586c902ee1344456867710ca06fc3ec4c3b980e231a365c179099a132c6224179820201ac03481790cb21b2c0bf8c3c8d97311c365417982f230ec3f48c4d85fa210a625c49f0fb105e60bc889f0202185c035806f00d21b5c36d87390d9a2fec0bf8c4498931b44623c78922ad30f63f48c3b82f2227c080811311261f6424f8bfc82f305e462388ca82f330ec0bc88ad0202312442184d50ca60be461e4c498c2e1b6c366806b00d205fc3f488219042210a623c665187605e445684d50c3e01bc03688c70b9a30fc38490910f5a1dd433884e90bda109c2914c458fd2044c4494c43983e11aa620c8c7187f17342d74c3d97fe219261dc8c70b6e232a613c5bb118d20861878821060e219417285b38cee07641974179820205e4449849700de01b461385b30f0d309e0bc8c27112530e65fe8457113d05e60bc81130fd230a60e087d882f305e430f87d9094a14542fed0550c7105e60bc84a50fb105e62fe88930c3e18e43c3878f0e2605e46148c3482f317f444986c9020201ac034850b02f230d608987e8986710b44654c318a7a00d2617c4eb096916ce397909108d617e446385b3185b17344654c29a0ee1f6260fc70b0f1e18e25fec06b00de2fec224873d0def1cc423545fd8202210c24b861f183e01ac037806d0dee1cbc848846b0bf217f417b865917f9309e24b863e98430dac1fc46dd86b61b743944c1f8f0e18e260ec78908d617dc31c4c1b8a7a14ec01a4c198dfa1b5a60bc49708d611a40808351032e0fe40de84270a29305622884be982301bc03685b70b5d2fee2658bfa83a3075c0e880ba981f044c1634c0d80d601bc26384d509ba227c5fd88929817316431c4c098b86231c45e8c0780de01b46004c058b6a01bc034806d0cb6171c2e18801118e22f429985b10ee21bc412cc1ff04b1300e3c4876a980314cc2d84bff8cee19aa5fec5b1118d2fee22484b697f301c406980ba853b139c14e80bb00e2064a5fbc4d9098917fe2b286ff0bfd2fd6843834103c91d160298745208a049a5f9c4e1032d08d611a806497e32fbc7c783ab1f112fbe1cf83a51f15178e14084170bc513f627e8457097d2fb60da80f502c12fae2e383f6897312e4351452b814e02942f245258a56199c2924be981f605825e1c1b502592c0e22b84d509ee12fa574c0ef035e060c0b0457d81ba0aa22bcc5790afa1852536c07103290d261a583490c29227628f81de908f104c1cb4845889e11d2412c3250cd51e9e22484b08f471df434c47a1856e0b0a3cfc0dd05551e761d983968f3703541554799837204b23cbc281055114a602c85288f2b02d40ed479389c619aa3c5c11701e20b0a3c1c44f20f91e061a1837a8efb432c884477b86f6170c81846f58dea1b5a355d109217a1aaa3bcc719237d042608481ca8ee70cfc1cb476d8b7a1b623b3c72708690d1619f837a86870d141a186148ecb039c0934173808e062c0b947638c6a0b6a170d0cb024d0b6616c860705c11d7e375919d0631020e03480828eb3017481f405f880a017a245c48b09191d461a390408e9f01b48b847478196401a0e6c06f03991d1620390da8137067404d430980ba0c223a1c19d22691d0603491e48e6b0eb4824472b8ca640e2032c05100c90216034808482af01ac0ab415b80d6056a1c1c05707050f1e03783c68703015c1c0438780ae0e1a1c2c0570709082e02a820a824f014c093412380a6048a092c0530249047e029811e878b01bc1e2408180d20202236c61b08d911be30d846e88d7186c235423b80da08ea31dc6170c7518fe30b863e88d3186c23447259fde3fb22a5c6190a95151e30c85468a9318642a447218f161d8a38ec78b0e391aee3c586ba8e3f1e2c3ac46d98f361b62364c79b0d91) (q (ReplayFast.packedGroup 6 0x3d3260cc221043e36da402c0ab0056085403a8f1d0fdf3cac1118d8e8fcf323c1758ca3053a32c465b8cbb05f6091440288030fce30640a78ca9194a226c40c84d119691f9e17d80750fc21f9c3f78623052618ec63f8f070f1a143463e4c8d995e32343f04cbb846632543f54cb799762014653ccb7194d32ee0558245013e01c403a80731c4e3b4465cc25305523b7265bc07100e609341238e28996b188c63fc61718fd32c633b82450156027c1548330983301d460c8cb102de05c47344cb1983201c403a8e0d02da38b2646c07100ea38cc0b78ef2915301dc04b4805848a32323f5c8050fd50a760388073053a224627081d903250a76055802b042a0bec05680a9004201dc038807309ce0a740ca8323064e040408980970cd616d42e18891183a207465888a8912302ac0158215102a2244658c1ff196130762678c1c99671b443c4863e983b185c24b86db0da21c2c60e4cb180ea329c17a8caf9d420b3478e4cad893232ae224846a994b01dc03984d71949328e6518858995300a400c8116994f01c403a80731c4a3b441258ed2994b11442624c6f8cd2064a2b3c5670c291bd603a807305ee31bc37a4ca3861e20c2650c1ff0fd13066038807500e6389c76581751cc523562998548914330642d64805829e2282401c80511aa16fc40148058b6e16ec4024c9f8b76209a64dc44507e9326627584b2992b01dc0398c9388ae1312648c815092e2072647c029015204b2646c0ab013e0aa2645c6890da51bde37b86d09817185c6054c89850607c410b4c8783ee07e430a4c8580da09ac353479d867e1e72641c0d906460a9263dc55f070931de8438c7589b216ba639c06f080e1c62636c277035a439a635c323054d317606c81b30175316e2de87e8989b3ff431d4c4b88b2120c1a58614985701646154c41980616b261dc5ef18731a243c64235846a0e02619ce1b0272380a616c2231c1530ae02e84909853036c0698e18984f0e8c1c24c0d8e261b6a604c0e301ce3812602c05321412ff60f4824d22d9232e29f88c78c6618523d7c5c30aad176e20c8c2a824b06748668124855b1c3c3d7873f0e1217342d585f50ce10a9e15680a5054d13c627885db0ce122f6273808d032d22b62118520913f174c2f748658f4a19c2421c9a306022b423f4c5310a911d562b286fb0ea91bbe33a866a8d9b137423a45af88ae13021efc0ef02c105de0bb87e9189a16bc3b788430dde1b3403481770fd201ac0be81bd0e1e0f7c43288ad181a224e21f852c90cb1b34377817718521fa2377c1770fd2134c2668893113e114483e83de82ef05dc45e8865115a1384377889f00d601bc03688cb0b7a231c61f85330ed61dbc38f870f0a8e2fec1a88c26919f1804335417790ca22b40bb88cf0ce60f7c440c59520692196377889f00d601bc03684c9185e30cc39f46ef89b6194c377866b1087210c0bb88cf0cea0c1c432480188a241f2377c8cb00d201b42da86ef117a171462088010ee21bc41498c4b04ad1bbe2e386ee8e67114423a46ef9002312c2da8c090c3216d43848c050da50f7e037806d11960f7c3a5909118b50f7e0bb88cf0dde19cc45687331126133c1ef8101110212545fe889f119610b461c867510ca199c03485150a22070c27487e9098212fc0c3862d1ca612242088c2b868e0e5a399c6ef0cce1ccc42246ef91021bbc63584e311251bbe3998177119e1bbc4008c2b112611d4302860b0c9219ac2e2859a98571bbc4008c2b113e194c81446ef8e661bbc613c84511251bbe61686ef115a186c6158c27099e227c36986530e1231043354c2d82ee233c17f8865180f0bac32646ef82ee233c60388010dde0c0c17f87e910ca0764175832e980f220461d8733180e22f42e2866b185a182c23a8892980f220461d90290e6622043058c0708ea0d5444946ef80de01a403688cb0b7e0a4c12b86ef0dfa316a61dc4dd18d6224a399c73311260dcc45e8351180f231c2dc8533180e30d62a387d98e3e1daa399c7d91002171c1a883df02022204037806d185a22b4267849508de1ccc619c70918b930b66358177119e19cc615889f0ca619aa615c06b00de31b45fd47d987be30ac4498c2718962204635835107be04040bb88cf186622b43ec867306820f6c1e985230836446c33547d986a222043ec888107be04046358c33115a186c0378d0518e630b2619c61b099e1254616cc7708dd30ae1b98c2b117a170461686ef0dfa30ea616c5c100d201b412c4c2b860630d22d7c06f00da31721efc3df110231a44498c75115a125403485af07ba232c21683d31ca516be1ef888118d2224c63a88ad092a30b21efc88118d2224c63a88ad07be12546358177119e01bc03685af06aa22f42e18c2b1a0a3dfc5f5866b04b619d47cb88650532232a615c88118d2224c6358c75115a12542d78355117a170c6198177119e01a463d8c2b07f219ac208867510ca111406d81971c62070c3f44c7b87ae05dc4678d0d0cd6156432382c88b5f2204634889318ea22b424a806f00d23f0472688cb085a0f5c7e243df910231a44498c75115a12542678c6b0c3605dc467806f00d220042d788bd06aa170463d8cf11f8239341ef866b0cea219446582ff052a10b4640c6d318fb1a242f94c7b8b5e22f44408c69112631d44568801092a07fc03780691c6e) (ReplayFast.packedGroup 6 0xe64653c0b30142016c22287db9ed608847a3458b99761f6c21483990166028402e858a994b128424a8897184718c4663458b888a3f3a2c3c58b0c06161a46dc0af0142078a44ace79044239d2225cca5194d10a602e84290896373c1d68faa8d031a0476781711c5d1a060ba816d1c55112e22583a9075a10b467088db19ca1a0465d80af014207740f1818d064e22542e1866a91b7338422583ad0852017402c88db02623b0a46dc429089623461d6805d1d15230609a8e60912b19ac2da88d111b62304299881d0c7d1fb630f8670889732ec22587db8942128c3ee47b589761402225c05d085237a2217c5c7011a0fe2214c429085e10b465d83a107460e6c46d863f0f0e1e143c7872f0f4a1c4c3f68895099e11bc23485130bee112c3da812f0fb51ed63da805b00b2013c6aa8671033e09dc61147ed99f210b41d0839919c6113c65d88db0c7e1e3c38990770fda138c8d083730b4133e61d083a31bf533de0d190a299eb02bc011900902c533ce26b866a8d0302cc05786530a021a02678ccef1a76347c0b78d3899df33bc69181711acd33be0ba816d1a41047608e881a99db133c28944b38b8212ca08ec42d1051046e08e811b215133ae01380170a9e0dea674c5bd00f9334e110822319a60c8c79c4ce580ba01641d18ec3026a3c4a671c7d319c310b43ed4c078cea301a66fc2990641337602e805b1b563c841128f5099b718b46634cd980ba016c1d083ad1b55335e02d8dad1e4608947a94cd5843e08846e34cc599aa331c6624cd58fa61f2c66384950f9d32e605980af00ba016465c850099a701647538d9b026a3be2668cd3d0266354a667cd5902663502666c05b00b236bc75881351e01332e02d80591996355409f8e5a9997016c09c81331a7d332602d80591b1a04e474f4cc780ba0164227848e998b331424e849910f1331644584a310e9330e3cf8f9a997f206c10488aa995b32b43de4cbd8f3e3e4265dcc2b016602bc02e80590a0218b465cc457091d32de6e981371ab532c610586ad024d32be43c87cb038e216a656c2090fad32a605880a10555329e02d8da71e9e089478f4ca5844608847994ca38b8a31e41614c9f844237d2648c5390b11323605980a1088930d6348871507460e04003806486b30ff41e283590e1b1c3439148a9a07a0e5a44dc421072d223e05b80a703c517a605380a50bd1214683c8214907f12bc0ad476583461d9241ec0d3030a023a1a6c459069a185241bc271041520c60d4812689fb13641e684fc887b148c615843c90571b4c38485aa8e7f1c2439f482780b6085c01580ba903b1e1c3ab85469033113c40ac6350c291fde1aa85f98a66151a156c5b709d60ab42fc85f70ed31da42d542ad89d616dc15684b08fe70d5462f45fb8a7217ea3f5c5bd0b9a14cc61a85aa8fc70aec08782c68963132427584b08fc3172c29a85aa8f7f171c0468262849f166c12747b38bb215923bdc71f0eed0f0e315824f8cea192a033c0670786216414e880b0c4618ec3bd86170fee1fac3c386d910a21fdc055809f00e201d415482931c86093c7ba477b8f6620fc40287e3099a134c3bd47b3899e13243bdc837194a20f237ac07700e200b400c877b07e1019e18780668bf716442a844c38aa6184416144b383fe152a1e1c675053a02ac04f82a906590ad6056809f08890ace30982c480fb3034289407b8cea1932033c067106219d414e864c80cf0a7464780770fe6130c3df830f0fc22074447806716062062033c81509a6327c17d8617029e112436b87390dfa2fec2598407029e20542698c9f0f660bec038806700ea01cc415882704660f0c7138e930dea01ec03e81ab0bf60ad415985ad0cf617448c0488f994a20640a7807500e63b7c11988268f7f224427387be90071c2c23447bf900a223c3ea881d0c4601c403981950202325431e889a89871fcc40184c28db7139c1fa44c3861e140c17d8617193e1f844488c91102a133c36d870b0e261efc267807100e6130c0de8193031e136c45444c3899e144c27484e7099e01dc0388073032a130c454c101195a2062401c29d10060c3c40a8ca51032053c0b585030152027c03988a90f7d200e3f9849709a20bec30b8803193e32ca401c2fb0c2e3fcc3c388030db122a60ee81c11d990a7614e88a90fce1fce18787f29907187c63f4c7d80e201d41324c5980e201d42e2826498331e1c31d48a9853a1fdc3f3c07100ea171c13247c78cd2098a14ec2eb194622a414e880b0fce22443e38836912301c403984e502260652402c07100e622423e3c62300e201cc3e38805107a18f408084e70329201626d8c948fcf1fac30b87e306061f9c41f84d118b21fbe311863a8d8718c436147eb8b76212a3f3c7e30c4601dc3f38b0310791f9e33b8ff7099a0c0c2da8c7e853b0bac6518c8f053a1f9c3f580ab0056085412280751e3a1fbc03980751da202ac0158215190632323f5c0ab00560854122809f00ea1fac4028da3044a0aa47a64805815601c403a82211832355c6948c831afa0b340b787e08fd70914055809f00e201d40398cb91c4d1f9e0558245013e0aa43f38667191e0bac651829d066208cc054809f194e1fac26a81dc8fcf1f9c1918805194e02ac015821500ea01cc76b8edd044635b2402c323015600ac10a807505ea201460c8da3044a)))) (q (q (ReplayFast.packedGroup 6 0x2fc241ec10b02a604ec0808bf308c21eda233c5030216054c09d80c70396118602e8153021610a40ba846107c6392c1d58e4e88c301742d29019185510a60b6816b015e008c1f283d708522c0c0b1442980ba3b9c1d58eea821701740a98dcf021637a20f0c50b085102060ba8080831301b40f5867a81030304040410b80ba0e6405780a10216118424a84671bb2062441e81e109be077241ec05d00b2357c09980af0046346c3e98d73092213dc0b141e1994a01742d281e08d57147461541898732042c230805d08ce376465280591abe04cc07184e703121aac08081968d5701742d2866b064e32f405780a100ba37ac28e81e283130e6400b84e7194a016c02e8dab00b2357c2d283dd07ca02346f28de700de0ff46878dc104da0344602819d0346361441e8d728217017402c8d5f0266040405780231116042c69886ab1ae6058c0c488210f9d1aae02e80591abe04cc080888b021634c42d280a1002e1aac0478d1b1a3a171c0f0c05d00b2124433583270a3a078268ec05d07ce0fac6f383a71bb1346e02e80591abe04cc6c2816d0f6d1aae02e80591abe04cc08087cf09ca2082085c05d00b2357c0718d1b1ae6068c355810a9a3702bc011907e9117017402c8c65092213dc65d81719116128444b410b807e05c40854d198c1e11ea68bc0b30162179a68ac63f187217b2689c6310925344629c85509a1f20946544d0d80ba016430786030925307e30f8c1e9a1734146e783ab1f4534161d2839d1b992fbe1118bee82a732f40a94d0380ba340c67fccff074a0e8c7d74cff9f560eb47d44cfd9f7e0eac7eb4cfb873e0e947e5431f874a0c7a65ec4e918550c7e1d18fe082a70c7c67f84df02a6137c65e801311a302c40508d0c82a733fc0a9831f197a23441d2839f002602c402d8059009e009433583e31f923afc7b18bef0a360f54064826d1e1e3f040ce85c707d2101411e8e4d19f63df2468c3a50746016c7b582231f31054e0a9831f19fe32f402e8cfd112a23441d68ca691a301740b7801307323f3c1d488d11f7533f667f805d19fa016c7b382211e8533f667f83ab063e33f428b8cbd002602c4050805d1a0a342c5f88d0da0520aa2685c05d00b6088c7b04cfb806e33ea682c31f19fe33f428b8cbd07c63412684c28b04463372682c0130cd533f665e801300ba3f541d583ad1f7a3f441f08cfc997b02c402e86771a0a341c68485191979342602e8ca91f1a0eb47c74d078cee02c41d183a5198614646548f989987330c7ef4d0580b634141d183a504463dbc28c8f6a9a0b017402d82231ed2146444a4cff863e054c1cc805d19d633fc6828de9112a379c6f683a71bb2365446886771952341a682cd030162016c6828daf09be366c685852d20463422685c05b1b5e19dc6548d09843e371a682cceb0732016c1d0839d1b5a37d46ee8d9911a219dc6548cdb843e3712468c4df11a219ac2a78cda91a3009c00b88d09a0701746e78dd307423742680cded073a378267fc31f1856340428d85190a2e33ac05880a100ba016402780251a0a37a46b18d891b36377c0ce80450cd60f542e383e91bde0aa411e8d33080a371c68180c119fe020a682c5190a2e33ac682901900ba365402d8dab016202842e382a91a0f087c6e04d058162028402d839d1b52364c33585c70552087c6df4d0380b609b41358da29a030f8c1e9831f1856025c80c4cff8496094c6c74cdb9846336c2cb4cfd87c619aa67dc24b010533ae059802719b3446c04b4cab899632aa653c2211e81329601380170b860dea468c37b0b8632922c5c5c30b410c7e18f858b11a233641d183a519d60e6402d8ca7191a3daa66cc8d1063e162c02d8cd91b5e329c675cc231155329e65d88b70ac315842af88658c7221943c248d1863e162c65d88b7073202cc050888b093623446538ddf073611146f94ca780b6162c65d88b71116126c4688daf00b2358c02e83510c7e1e1c397846d088e123c31a8cea91a3162c65d88b71116126c18f83990746329a18fc05d063e109c44a8cd911a10c7e466831e99b3162c65d8cfa863f017402d8f65063e379a468cde9063f088418f489580ba016c7b38cd91ec90c7e7a183ad1e8105be7e983ad1fad054e0a9805d1a8a05bc4688e8882df01740a98d451d1a233474583ab1d0601746a280591cba3a2c09c851b1cd613dc44a83e51cca063c0b78e1482a7054c1d28e9102a6162c18f80630fa533ae166881a863f0e640a9839f074a0e8c18f4895815e008c0b183e517e50c7e02d831f1cf6088473b431f988a016c27b8895063e016428c851b1d0a39847378ceb026a0f9467a8e1b031e399c0b7c16f0f6d054e6a68cff197618b43398d4b0c920e841ce8cfd1a92054c6a14cff9a9a162c6a583a1073a35246a78d4319fa054c67dc7d3094e22da0a9c31f0732013c27b8c4519f614641e98ceb1a76351c69e83e519ea01bc2028d1f02a634e267ec05b04ee34fa67dc51b1a960e846a447158e2a438c82190e700124422466c3991919162e281858b08520e6405980a100ba23342228de699f314cc2dc8548919b162c1cc80b3014211144664ce58a72154a671c60f0c06123a652c023002e402408b48cd885232ec05980b100b636b46f984a1194a23342af85e71bed33862d0859f0a72155a663c5310a8d162e2c583a50852) (ReplayFast.packedGroup 6 0x2342479c1c302f5239e2db85b913d9236e2db85b9179923462dc853318a123365f385bd17b922560658c3486b30ce41ac488b80aa31b23a2c1ab0e89017e065805e8a2f0bf428b486599f633f2156c5cd05591bd626f86f4907f069c41f47f78b721fda421c40d18f51f862648c2e8e9f09cc3a741cd880a0732167c1f3059d119e1fe846687af06dc1eb442f89ce10ba3a0c5b70fc11cae07a8bc2817f02fc3a0401380261caa41bc65302ce00c485280b7210e025a40ec61720191fa6339864c8fb71f6c6cb82231e6d1f6e10f82211b851f4e3c4863a8f6f1f8484887750bdd1ed60ff85c10fd11b7e13f821a845307fc2e082290fd21d5c36f47b1a2f2000400682348f4703b400d803118d20dea167c2cf04311d5660186388e6b17cc61c863e8dab184c16f46a5883a1a9235cc1eb106d1ad642182f905fa26d2355ca3f0b7e2eb2340c8e711ca126c47945e189ba11da2efc94d099a239a2c5c0dd01b2149218fc5d30b9a2e120b7c16f1bea1cd46fd416f863e05ba28fc77b0bdd0f7e0db83de8a33031420180828a2f133483a44b98a8200d2234c61f10c9119e19c83c488c315bc44d444b83e21ad2214c0fd097a41fa1ebc41b0f690dfe3188582867b177c05c85e084db14c462d85d30ea905d613f821682a701ac07381a3215103363108531103a18ea01cc7d3092e32ec3ee40078166028402c839902a600e400380cd074a0e8c7638445000e00e40a98059019a0e941cf8ebf07463b1c1f28e23020209b474d817502762fcc3db426d819a0e9402c83a31d8e0e7c75f83e3067a147a066c0590202358c1d0839d1ac235741f180cd1856016419e90188397139c0cb4189843e354a0b8c2b7058d0476271847a821702cc05885e48213132c224846881c7111c24940c19b66372410f8d9e8137303428a4081833a030201fd16d0dda3212003c0810072001c1d183a50136137c02d8f6b007e02c465e80e30a5a04248118f988213016c1118f6a81c700e41118d06813702040038039197a026c28b8519073e0e94009805b01c602040038cbd0136004c1f19018813700e41d2839f00263f241f184df17fe026a071cf6311a22fba04dc03907460e94058805b1ede088c6614081873202cc0508445000e00e41d183a500b61f6a003c1530202026c066803901360e840038153026600fc26f80810fba19cc296805b1b5a02c46cc902319b5020604d81530266040424d888a800f054c04d81330072020400340cd98d232ec0b88495093622da040c05d00b2124428d8108800f04cc1ce80e300ba01642488ceb0212146427b80811b06067488486b10d72432c87b918d0daa0334003408187ca0f8c67a808082131f4c65d84a10fb902060808cef031e1eda003c39d016602c402d8da9000e1f5c2af85e71bc5001e2ad8387000e0cec0408ddb07ae34ba066c05900ba12441ce8399015e016c0138017012a0dfc3eb8c230c621f3c24784950936183c0e587dd0b1205ac0b6858f09720dec6b8409b82a6038c01c8109021636240ce809b07fe10146f991091bde1ac41e990f71bbe010c04083d71a65026e08481530216362402d8daf00720b3404d40c1819a301204dc7b1033a016c6d780e301620284027809b0d62047486380cf018203346f98d331b8e0f946ef8337008606246dc825b0551047602d82771b5d042e1cc80390d0237cc1cd8ddf023a137c0a981010215047601f80390d0237cc0a980e302120ffc46d805b1b5e013c1918dc704da034416681a90f62431a084c66d007e00e40a98399015e02840978d890212377c1cd8df31bf604742c581e283c3170c804411d991a119c28f410982a604bc6c4805b1b5e19b401f8101073202bc05081091be607840ee81e3064e0b34804839900b601643348ca508ee0474302861305c507861cc84df02a604040978d890217042c4108ca4821719b4355866a821319b41f18108807f054c01f810b026204cc6e9410b807201646ad83a51d7500fe681810b007200fc6828dd2807f0e6405980a1088a054c08583e51a5a00fc02c8d5b01c6162c6c0819d0f460202085cd0300720e7c1d28fa5039e0e6422583e3016602c4050879f088a0f845ff4039821601740f08039073233fc2c58c8c83c300e4085839900ba10a40f088951f1e0eb42308f8c912b078401c810b07321184111889488c30f8c23041e18072042c02e868103c1222e62287ce907b0a5417f83208d0323342c5c51b1855119e175858a88c302cc050844500ba169428f44298162408a0f0c1e1075a0eac7dc41e19f760ea47e741098166028428f84448073042c02e805b00723bfc1108ef6807300e4233810a807310a40f0810b075a11840a9813b018e00e434080e3033a04220f0c50303c11a0602e80591d8510a623084290216054c02e805b00b23d9476080e319520c6c166916488c310a4085805d00b611846538f6488c3054c0b5810b07521a04230477d89b20fd2340c0af00460582230c16d00ba169402d86811db63b8c77383eb07da343c1118ee0885310a40ce805900ba0684762810b02a604ec2d28101119a406428b846107d2065c3db4429873202cc05084290889119e684805d19ba088479a44298216054c23386d5107a04ec02e805b00b210a475680e30ef910a6214813b0202088c3db80b10142017445e83e50552)) (q (ReplayFast.packedGroup 6 0x251c30a4e939ea23a4a7e0c30714d13efe19f8f909f7b12845704faf967e0c1c57e4fa98c6a336a7d1c5530c2214ec29e82c71f37043401a4f9185720aec01a4f3d86ce3cf24a3c2bd128d3cde02d8f369f1b02dc1cb4b6d9fce19bc7f24947857e00d24a1c947128612945b64947893e125c4a34f899f020bd47774f3d82263dfa749cadf061e2a2a721cf5b1e7a08846e949579c86255c7498b9e9eff1f8c16382b900693df608982c89edf18d422d82bf0c293da616482c7056e0bb27b2c08d0db53d8e31a861305b5307e60f8aa69ec3032c3d8c0570f613d4e568830f14f93d46185830714f13d3e2708c7081e303c407986149843139c6104f4d89ce2faa7a0c0f7091d3cde02c82d89e67117c2604c47988e1fb2624c61f18992dc630f8619189a11946244a318c3e350247dca310936127c47d4a319462129c47e495392a6126c24f894892a72dc425389529e470d547624f218c62161278fc48f0f32122278ec5a11f653c4e00387fe8b6308bc1df85b09e1f14cc2d5477b883a1dea783cf711f3a088c6fd4eff8cee0764270889291ab187c46a4ef78b9a30ec31f4ef38c3234b2066c351019933fe3ab8cfe9dd71734773c1ff1dad1b2e17682c284af1b2c12b468b8c5619cc3454ee38ce6224a770c441087602ea76fc6310c2a12e629f84b89dbb369c01a4edb86c611ea6b3cc471bd523562dc81ff11a9350629985b91acd1bf62dc88d484931734124426b88ae1852124c5c10c32092436c86d71a821dd437e85ef048e3b2a01fc26b007d235631c8ffd11a91f6639787d908d51b9e17682c48dcb1d743728fe889eb0df437384f49daf16e414c851f11a93b4e1858aa89da302240e5477b80ee42aa391c723078909260ff88d50ef609223ecc101058d110e2fb844284a317342f742498a6617bc12482510fb23b2a728c6d90e023942767c1311d6d298653085b70b7616e452d4ecd899e360a765c5330b593b1681d85f89d83133c2648b928ea7133c2648b8e8d7f1afc3a94ebf8a6a18a42e58ead841215921a6c41d06991cfe5fd873f0b553a860ff8a229d3f0a4c1048f549d27128c5b9473585321cd2746c299143d3a2e38086e09d130efc8414e8588b20e241a74e838c5a0b9c3274e7b852617ba68ac5cd1a2939e622c86149cef0a4c39a4e758b9a378a6e8cdd10fa539ae1df835107dd39a617390729ccf04441634e65853217ba2aac3710aa9398e14885ee9cc30a4c14c8a249cbb1734313867086ff14e41bf4e5b850e0852729c38f07791ba60f480150dd245b21bfc38f06fd394614a83209c9f17342f648c78a72231a64cc4491931390e72189569c9b125c24d849f128d3106620863a8d571aac2db85bb1481392e82884889c87126424e8b7c983f2af424a8a9888db307c2364e3383ce404a5dcc4cf09962ee2717ca9d09362a42716c4cf09962d024abc96b129612544ab4c9b80e201dc04f80ad19351f2e00387ca8a173f8478c850b1fc938ae2648b949c5314d42e585ac9c4f139422791a094db01cc5364e258a7a07ea711c1e3032537de0c8819501a6078a6f5c5cd0fd929265248bc50b76292a524c5b70b7e2922531ca630b7616dc5324de58b7616dc5034de39876455a6edc5d30bd937468ab8c490f0a1e942558d6c9b8b170c2fd44b7829212da6e1c6d91b731c041904a6397ce16fc5314db3899e13245c84a6194c216fc2de8a5894c32f6c2e08a609b5b04b424948f389a223ca6d4cab306162d2a6d3c6330a82185206ac0d5011d368e03181469b2f183c30282110b19364e7fe86388fa71f4c6a64d8d96aa13444e14cb38c2e32ca6c2c6310c29357e2dc8d5e9b0728dc2648a389afb415c31f4c4d8b7231342fc4d739a9a424c6b648038b821b623adc3550fee200c3ad4bb58996133c5da4d6d8bb218943384d6783fe3ffa6afc5bb144d1c2e385875a9abb133c4cb46fb8df61e126adc5310c423ffa618c5590aa60ddc61847378e6e1afc0a34d578c620e3c2444d4d8a6a17642d54d47883a1632385c70b08dd05e662f81789a8b01e41334d4386162a6a6a0c5330b72152681d8548905714cc2dc882a9a7f053c5e34d3d88221112688c0a5014e344269cc1c3037e258a699c6310b192f0e5e189ba91df070c47745fd8bfa144a698cae90a4d221e003888690b7001c42d4883800e220a697c0b5016e3442696c5bd1965348621685ec804f009c6904d2388b200d2381c7030c7130062dc8c009a4302cc8434c1789ce1e1c3c7872f0e26305a60cc5350c421dfc60c4d1d883a0a146884d1ba00a2fea688c2430066421a3aac6210eaa1d02687ccfd188f311c3d545fb86d617ea0dac1b501ea058a684c0db08891f4e30f87d30ed50d361a690869a0f070c0c04d058b1e3442681d09119ff1dd42f64cfd8c4a174c3384cfb98b617bc10f856499bb33745d64cf58c56160a677cb650ba62d7a66ec5d3174d2e1e2e685d9170d2f4e2e685d917a52ea62e685d9175112c622484b099b7116c30a4cc388b604a462b4cbd84f6020a653c1050c79329605a81e2991b415431f4c858b9a11a263dc307163131b618f8b8898a310fc2914c3586d6155a617c3770aad04960298124981b16f432e47d98fb215225efc5b717bd2fc630f8ffe97df09f41554bc3838224e23f2c0070fc92e166018c3e90eb001c43a48d18c32) (q (ReplayFast.packedGroup 6 0x202e183880a831f01c4039818f0152027c0f184e114d934966948db71a4a091c6954db7849609346c8480b8616202a6c7d18d209134a66948d8f04a636da618c5c3186142ae2e68cba9a33176c42383f48aa3170c2a84bf789c60dcc68c8c3c93472fdc4d384cf13452fde26884d315e5278e018845d17ee278c25f50a7966a13444da4d939b2617e2852c9d5099e27a2851d0a3099a132c4d150a3934a134c57850a187f20fd41a883bf0fd5427e2db8c0aa13b0c0c26886d8a13716f42f750998b7a302a1dec599077940760ec85269d8b0ffc80e88b4973316e47624951973212944a85095892e127c4b25093892e127c4b4508f8c660b8a790cf211a660e3c2d04ead8c523ab2620c5350b963102846c28b05b13d067a08f1ea117012c7b4508983fe33e21efcbf707be12fa12ac2fb04a9420e15c8614a0eb0ae4161501b8b8a33927d4c5c50aa53d5e271837308e93c9e7d4803499e7108c80d40c1818233cc11182211e7533ce79382251ead1fb63298cf28e1b13ac3f6435b86720f1c386835aa0cb33641a08096a0c71fdc24d8d92a0bb311426e9057809611d22d6c5cd0b5941562e1855888f7139423d434f879e0d3a542cad9061e2a12824c19f019e1aa2338c2850485110e27587a50e72110c33850418a46036c2934ebb8c36134c36c47ab8f5617ca75bc03b00c932de65b8141026a3aea6a9cd53028204d475b4d53a0823562453cd530282229a820c1371b8d354e6cd81371aa540fe01b80411b3d40ee6438242a07315ac30a5033906e0392519c5bf0b7a28ca4f1c1b702c123b64f188ed038e26f2815c6730a59409e29c858f0aa537de0f88283042906466fb81b10321408614091c90a413e5620784030a21119e2f684671e1d3e4e2ea84ed0ce13d86143821a9ebf127c2698c0a886f0ff421b4f5b8ce640d203ec4d100f9193e316864e9d7314fc1c985889d4f044c8394c198e56124a39bc73708dd28e63098607091924060898c6491fb28e4480849711f930465218a570932241a51cc4a5093e28e23afcb0b061e2ad22b1c6ff0f5912b622d848e880f0b9483943c585fa1b62179c2e50f4107b62e6861f0c2e14d48ab8c471bc632ec3c3878d035a0a64147829b21221bfc60887410b5a158c2b2840700ae0cec10486a903da027460c84ad078907b617981ed0ebe45b216cc70905b1392e2e683310516378a6edc65320c9340e68185aa9b9740dc725409b83820bf404d4cfb835e058265fc5c7054d30e683c8218916f15dc3ce48b5880a0cec1c048ab8356049a453c1351d4d21e6348806490bf18b443745618ac23d6a40dc4cf092e17f23d5cc390c750b7e02d80590c22180c16f42d99d9608bc130410b82160b622f8c28b06590b662f888b5103622dc003887910be22ac2e9805b05b232fc1758f5e85b3016c02c82e905b11ea629885bd0f521eac3d687570e421a2467d485f80ba016c2c98586903717c445a885f1156188431d87850f4a1e3434486ff0f0e424402d805919fa174c0d68cbb114e0c3c40d88b185ca0b62453c04f1162174c31085b70e8214d42d68ddb1bc6101c2b281eb114d32ee14985bf1bc5217e45a805d00b6217c69948a781a200fa42fc61f000e21e402d805d0b0e164445385bd0a5e3ffc45885cd1bc6089410f8db48be322d442f82990be2016c02e8587000e21e42c888a70b7a164c45b8de30b9a22c22f8c8b510be0a6405080b1055622ac7c99027040e32ec45b859f0c420e6431d878d0f0a1a243d2902100ba016467e85d31f2a3ae46e585f10352102c09c8f60a04f22ac45a885f0532028405882ab00b6174c7ac5021853201747c7855f1f3d3e4e02e805b1f423e4c2af8f5691e70c044794c5189be3142136c62504d9057e26d815e9e9b02347a64ee389be3b8a787c5b91e1d3b2e2dc8eca985f171c61745f98b7217e261ec5c318793ef626a8fbc9e67136c7994ce98b8a4002399c4d70e65225682880968237014c08d47438c3233a238ac053218d0fce029871487e30fcc33483f0846b0ea401e8064800704d444a83a320861d0c00880030469200e30c88028a2f1334224810508d6418c28b501b8502317280cc26704ca0a841214e2380e601c4711501580e201dc1fb501380e601dc262501190ca37ea806c12919c5401e0949003891e3f4c2464fa9928e3ea243ec6050c0e03fa3eac53b06ce15423e6c7d5094212943e647d58faa129c43e4bf383b22fca484c307121138be3198588983f38bc60f4f3d86f23cf2800c53d0aa532960528ca49cf318d473c4ffd9e9237ec1108f709feb0adc4654255846609527dec4f70b5d3de61cb816e99b718c466d4e23813e02a47114f2fa0fe064a723c0771f7938fe3298ff49c6f38dc7bc8e47049a3ce271bce37048e094c71f4e379c6e092c7974ff786160c1c4fa4ff5928e20527f7ca21099e28927f6c4cf0a293fa604f80ab05493f9606c81e282bf04340af81949e67057c799481588ae20527efc66b22d6064a7eccceb0326065c0398fc901de012c04b8fbd868200d274dce9b15ca126c5794e9b892e3ef2460ce9b1cde23046a54fd7892e248274dc12f1ac604ec74d412f825e04c46c44fd5861e2b827e4c033005e194c83f80b719b138be71784a11f913f4e20f83969fa30adc40a415d82ba13027e4ca8d1522125c54c4f518c66) (ReplayFast.packedGroup 6 0xa4092811f01ba0c248789024800b00c404a83970ab603d43948eb71c36347c170812318660eb470786b72086179c84b86911c160194002820a85c303d4091904318661a443568c2c812b03d417090430d22347c04a8e0b0bce383c86b8e1918661ab606482351c2622dc70f45e7805e049408f827f0bcd025668f82e120861a4411186ad1c1e025408f46ad81ea387c1da83b31866434470c412381ea380c0708c3302450b8607a8e0301c220c208fc0f51c06014c39480e10062047c13f827d1c1638340d4806d05c2439c75b8e1921ae0e5c2ad8831033b1ab435c411f81ea380c39480e10062008c0148125182602ec05e80d91a3e381c09a819d023e1c54821806b00021a44702806501f603f41cc87591c3d179e87c8e210afe085a2bac27f005e438a2b3c68304770b2c10c40f9850e382c14090ee81eb03d407c8e0f04fe004207ccfc51c1600bc07b80f91826387c70882d3043215d481c40f581ea3814070802f0476226c36385670846107470e8e17107e0bd42074567847603e407b8c130bce159c70f45e78bce08ea44dc23b0dd603d470281a516f6382c02a806b01f203dc394803106fa226c70e904507fe121470a5045806203dc07c823b01ea38140d2806b0e522dec70580550dd60df40148023024a226c70e8e19046243ba44dcc130802102c70a857921b2226a375c0230052049405e8eb70176105c70c423b804600a40928e21047602f475b80bb1c3210542b6440f8486383211dce2101ea38140d28b7b1c160154035872901c200c401782431c1a07ac17a86eb0476169c70b840f06fa1b1c0ad84a9206e15b2207c0f701ea103c2068e1d20a63852375c06b0e52038437590f30d8e46040ad840d081212a470a90511c2d2dee8668b7a8b0315ec2c0861496f700bc10a47298e5209ec7104b77824e411445a47478746347a394c72904d200bc86f82168e53382c1388e0d04d200bc12146858bb6347c28384011d6e387c1d98e13046a1a4c3798746890f014428384011d6e1c6439387468873304c2418e1d1c36141c71081f11c1a09d403684031d6e00cc21c8397116e0e647098d1f00a21a14828845720f2121c7018c33035642ec11a46858806385c87a85a706721ca221cce211c1a09d40368eb708320e3470b85a71a3e141c2018051075a2dec581831f16ee10e42798684a1f7166470f4d97857a365c6d350f9880610342048e191c2a385c03b8308a17b06a409a90f921ba1a3485e91a2a1bb3adc86e8064a1f300ec70450f7835a067c70e8e0701b243da445c0551c1a01b4346868f0e32222c70e8e1121ef06a470181a51c0a03d40cf8e07024a0c8c0f184f720fd43d675b8e1707fa10d2878c281224543be7e28e0e915b031c0a080648023302468f400f835a0e8c75b840d00ae09d4036837d0d52410c8c688ad21de157c70586df0596003c7018011115543be0368275081a015c75b86a9231a309a456c0571d6e1aa48c683a30ab60e12174c55b115a382c13f86df05560aa486185c50b320ba470848ad8ab6157c4568e2087e70fcc1c050ed9c1643ae2bb8e1ea1d3425c35c50dd875a386a868c2351c253ade0658d1e8007000c68f41259a3e0494604ce0b0373088470440c98192347a0ccc577042d04960928d1f1d6e43a47104125833202d468f81b9042e322410d8e0921d23834165822521a2388403682751c1e380c875879f024a386470390dd019606bc60487148373387c2b88e210372347c05180b51c12089470782ab21d7347c70882251c1e0c8c0928e06a1d346cc70f4eb79d6e04d40dcce03037215b275bce07036615b2092ce1f1a3e031c0cc80b500a204941658df70436382470685770ae23854710840d21a61a3c75b83a51c35049670f8d1f018e02d460991b31c4209ec8748e150aee085c6448e0d090601b470e840f024943a60cc827b081a0fcc092806d001a38341c3855b1911438e16582149963386406e82251c1d003e13f821b21a23822005c1a900a60b3400490e70d064464007820a801300240058cb0a1c309a413f8e0b03d60b3410586ad0ec9409671080a50806103420784091c32385470e8e17071e414427b9024a1bf15c470f50db81ba38641ff840121b6385286ecc1307fe100470a84831c39436e2428e1ca1b3386486bc3b51c3d43560b08e04a1a701b413990e6a1a3088470882d31c15433e1918e10a19b0b4c7084fc58446347a25dc4bb20a1393668f8957844a38220cdc19b1c0e048407a81a51c09066e0cd872b1c0915b63378e1c8acf15b42b34461876611824a7c94f1bbe0e8c7e2494f87360e7c6f9494392ae250c72684a70942253a63dc2251e912d7663d8b5c94e329c4541830f15ad29c6185830714e12a16542830b14e70c1c53950c99fee27dc1878a0a890711fc24190789d2f3c2c6c081391d2d395e540830f15a9304609c813f0282395a1ecc3d9104923f647e8c10a18f04ac31a848c82bb136c0ae4f2b84e609bc79550c5886e169c394c72901260f1a861cc8904c93d7660283f3002300441c04f3f9e7e3d741108dd49213242448550b9860e42de1858a6ea16b085c1714fc186163f02859c01d00660dea6c2c44f1b0939ce2e18e72a1631124082846a9ce7138c1b990149b6f0db44224d2b849a092c7394d298ca61354335482b8c3220aa536c5c72011)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14470890f7059a434c88c86b8809302e402482ab002244dc33490c301fa054e6fb826481fb19a4108901880cb03f4703404981720aa41fd80b91a3e01440008125048a012412e8e0d1c1201b40f48e112046381c0cb80c7033e09cc35386ed0e9e4352024c0b918260122007cc13001d0126155800f904a3842002c0051c16156c00780491c42157c70a80650bb6054c70c83b108260a9c0488bea82a7003c5f78e1f001e012471080051c16157c70a855b00ca176c70b8d1f1c1a054c709879d01720aaa0a9c5a7081200f41d4835b0a8a166a032c399000a382c70f800f0092388413c812500ba0ed41d98e191c26054c61280651c1a3874036820a80cb049402e8c251a3e00f470c8eb7000a382c20184851866222c0324153883e106470e8e1700de082a007c0051c16156c70f8d1f001e1e5c1548e21017209a413e855f1c1a38543ce8e13007a054c2cd83970bb60cd470b81991c3202442e183f68333102468f8eb707520c7c86241539c3e347c1cc83b51c32386c75b8403111602064568080801f00147058e1f1a3e014409282a10332386475b800f033a385402e83b31c2600f40dc8e0d00da09c40f5820b1c3a107c05d807300ee381470b848507fa0ce40a98e0284170ecc7098e1b1a3e06b424341b980ba04941c68c24833b0014705855b0339003e0028e0b0542156c0078e15033b157c19e8e20801f156c092800f083e15b42108e20801f017400780ba8333156c70f8125019238842af8e1508260c241da800f805a0e5a002c55b04fe322436f80051c321e7c15482650b8a41bc87d40058ab6387c6448e0d024a0cf4710827f104e001470a8d1f001e0ba470e400584fe347c0a4800482cb41e410b41498292108470f84390331052608f8125104d047e08f86de82471e6470e411f81b2381c06e8e1901fb384416582d3217a380a07cc03b115a381c11280d91c1d032607c8d1f0192383c70f8417185a02948d840f98192383c70f8417024a05d407ac2870ae2209a064ce1f0192178a070ce1101ba1e7c41285c7055103262b88010812b06e468f409189be1112040d0cf1c0d002e0d08c728013347c004805b18110026004812500060a041184009800200ac00c802d00ee385c70f84051c2a15bc1da88a8800739347074001824a00a401180011c2a02547028003081a102c20283ff1c42387470b8e1907ae03e47704003812a381407a8e030e5203840118029024a002470e8091001638840a484230176000c70c8c2902ca381c7078d1f026a0202001c00b1c4203f470580091c3a008c01480031c0e33cc87740038122002470e81230002385407a80031c05002e04880091c3a03d470180fd1c16048c394800100163852048c0fd1c16000470a80f51c061ca4048819d1c42002e2af800a812302e407e8e0b0002385407a8e0301c2024475b80c91c32383c08f828104fa049c7108e0d0d6e157c874419d81fa382c07a8e030e5203841428e0d03520b3434d40fd833a025470280fd01f6304c318820a833b06741418e0d00da1ca413f8e0f019203d470181a901c200bc2b3419d812a381407e80310036008c014802f1826085410b819d1ea1082e30a819d8ad6387a091c0230052049405e8eb70176105470c40098012382c017819d04160324707827f0246156c10b420b81c203d4701819d1156432c0048e0b0356014c394868321a638341418148833b002470582cb01ea000427480951c0a03f40178d130431002607a8e03059a3f1470780011c2a082c710855f033a03d470181ab0e52038409180090d05067607a8e0301c209f470682cd033a22aa105cfc51c1e03d470181ab0e52038414086eb0cfe0526017806d081d02560a480951c1d05260a48e2101ea380c03580011c2a1ca40118029024a0a04375820b0176036406e8d1f1c0e386409a83ff19ed082e0a48e2101ea380c0d1806b00023854029872907f6107420b86a91c2e38648c6833b0e8e0e0204ac09502eb3f147054149812a382c87781490002385404a8e0b0abe03d4701827d21c238320a4c0011c2a0254705855f01ea380c0a482cd0245052607a8e03012a382c166800104163852091c0011c2a03d470180e1004600a409280bd1d6e02ec70c8415082238743a28e16812b00bc04a8123019205d470741238292025410e802f0476048a10ec0011c2a03d4017840d1c420a1c10e82bf08b603fa04ac0f5029221f401780951d6e032470c8e0f0d8a09fc3cf82bf05ba347c19180c71c0d02562ad8e1f0ae202540008e151c42082e206812381ea380c03581a301c21ca4341409580023854710840d01ea380c0d1806b00a61ca40708031005e0b2c2ba8e0f019208546fb91810d5202e470690af231a0bd40ad84a9210e385c19d8386800b104c70c400181ea380c002809521d6000208fc0f51c0600a40928122800300c408f839700024362091c0dd203e0252000c0f51c0606a401880f51a3e30cc75b8e0301c24424000904308061a4471082351c26118470f40018062047c1cb839901ea380c39480e1024644246029043000221e2091c0f51865047e00282cb01ea380c01780b9043a02561668e0a800b03d4701872901c200141fd841f0832104c70e8e171c3206ac0378eb70d05001668f80051c1e00c404a8397044643b2002c0051c3200c404a83970046) (ReplayFast.packedGroup 6 0x142a2cbc5971f6525be695800081f72fa407d80af09b20f3c7c8496381ba111220dc6070c26017424741b7836e106c84080312235255e30386110b09145e0e084990a2d254630c85bd0789253e30c8b989213128c6d148ab91561e1a477c4971955239629a8eac916f13ec86348b5826e34da07fc12901fd22b67e98ce28363149c0d888ac82ab0554183830f131d0ff622786cc81070ff404148ada082076c293479d8ad21e72455c72f19551ec63d88c4491530aac12f489b91260c1c4d1440988ae1022449d0a709a6133c4dc488b92c616e44b3487d972e16e45cd487b838e06fc4d34409881212fa43ccac10b722b22425cb5b0b722d92421c84312e216e44ba48438b7a16dc4b7468f8d1e2d444f281bf12cd20fe47288319366071c4e4440988ae10242d748158c0e123a3d9cbed0b5d1ec67de84f71a611ea667d852481f703ec0b347978b7e398a3cac4cb2161108e3128422831f0bac0c743cf879e278a2d6c5b70b5909562dd82548e9f170c610474781ba105a290c6770a4103f626f80fc8e8b171c6ed472989c63b6a38bc07122751c563188eb88def19cc62846ed89ae3052375c44f20b91b562dc8b708d8f185c6e846b98b7e39da097c133025d1ade32988148d5b137c44946a78a063b32352c4cb19311a6e15e8da68d27181436a4125824a253c1d283a1073a3772092c1250d260eac1d38de68d273ee41d68dd8824b04947dd469189be170c21f836b07dd1a3e34781c1038e26fa347c8ef12791a362528c8d20ed17ce14584270be50f861f088248d0b041439b43c38b260f0a33fc5c9188d179e26c85008bc7071c24c8cec8b1708440fd4575855e1dfa2b8c6250ba61ea467e456d8c361bda2b3cc3b0c75066e30d819a8aab0414621452189c2407228fc5d309ff14c4756448b860616fc3684405880a1b32092c1251f9d121e2db8ef688c311845f285d917cd11862e685d317c5105e20b8444887316e42e08a2a884714d43d9415d89fe0572105c2930415107630c861b16dd10562de85cd19fe17e2207c45109ee3ef4581834108132fb424544058a4638cc29343f7891e03b478f43c985ce1e821e3c2991f090ede17587e8828b0ac43bf405380a601440a2438d8b723c8a1c2c5711ec10e0e1b5905487030e044be82f912f50e0617f82fb133d06a620d81a886eb01747df416182c2059c0db84be86b700740178116866f02943ca431f805e00cc618837a8613044408684b885d3012c3c042e187f2136484383f0854317347654287846603d2142c0f31a4509c615b8ff51db909a660d80e084bb03bc0b1423b98f20b1a11acf9119b2185207ec60101f908c624b8c0a843b08741188d7f04423bf2118c225043e35ea10ecef51af2088c778420b8b7e174c28f87b4840f3dcc7a582211c01081664f8f6c83d73e44163411d86ea04720f2c5390b2215520e6c38f192106e60318dd483530d0484341a186020be44d2419b89a6066a0cec4d3138d066e08286f6833342544a840038006392471c82471c81065e21f81e482eb181430982dc829337e43378dfc824b253c1d48de8824732dc74b411f889e3d5a07cc2bb021a0b1a07ac5b71c5103862e2855681930d441df8f4c812b0bfc4014093822a0b1a040d0a509a613445cf4065977238ac5cf404987ee035c047403b8b8e3d92008c6110c060b6a007cd711db2088476a400b880206b438c400992120c2c002c30f1239000e0018f7b049a3cea001c25304963cc2000c0030002002470a8005014e029409290f91c42387c2b7852080130ffc206840b1c3238840048e1c8003347c6048e4d1c1e002c68f8e09007600140008e0301b2381c09a80dd1c3206a405e80511bee3834869868f21b9002e0028d1f012a382c7048cb11a3e002c4ab8e0e8017001468f80d900c900060028d1f001e036470380010282386a000c011219a003c0028d1f0002382c08f863101010006002800f01b2381c0008e15090a38740d080dd1c32100470d850f1a3e0eb42c58049017a014400580c9071e2a4443d809281932adc0bb8093840a1c62005c005001e036470380dd1c32000470a8e1b090a387402480bd1a3e01442ad86851c2e081c0054001809242b4002800f01b2381c06e8e19017a347c00083a307fe210c45a83851c42385c2ad86a51c1a09c43d881a10245020602490ad000a003c06e8e19014a347c609811f0ab621442408e1521b6309a024ce1b000a347c007868d01ba38641d680f91c11003e707817500020494866812c800b393468f8e0f1c3e00140078e19012a382c13f85770291003e70781251c3e0014209801104fe15dc4134005800a387c6098e150092024c0648e2101ea0204048819701c2103468f827d1c1a003c1ea83e31c2e384c2d3839f078e0f241c1419786760cdc70b83d31c2502061db8e13066e347c1db8e13007a386c1cc840d07064634349808082a3024422280fd8b8e2ffa07ac0950331024e0248e15000a049470c81971c2e024c7068075184a407c70580591c06347c0d4827700bd024e70a80051a3e38640cb8e1723a61c5c84b80931c1609c435c80fd00be0b2c0cd8e02812738540028d1f1c32065c70b91d30e22024c0248e1f024a03d480f8e2100e609d42d381cd1c0a017c0a8884a8333454c70541978092049403b901f002103f61ff8d1f1d6e)) (q (ReplayFast.packedGroup 6 0xb7e0038bf883a3001c0e840bb800e02ea01ac00700690b360038454852f42443b040b18bf20d440584255860206fc190421d811609920f1c5b90b7a2e220d1c5c10b7a28d20cec5c70ddd06260468f4d032a0efc25b415789960672093c2af058502be0578cf8821727e4536899081cf171c046826481c71a242de908d0bdd02ce2658d2c816310bc7a68c3301ba34f2057c2550eb9028617d82f9143d023e7e68fc3095e3ba203fc59f0aa5016e1b1907a80b3001c0888f9a804b03645f74007804a001c175841a804f171426140218b7a3aea00bc5c302d1003627480e2800f0034443800d004a33ac010800702ae204400b8875093e3fcc3c387890e5e009c0858677110a01643f284e1024d01660128677093e185c675879509a621dc26a848b0cd6171c3ff40278042003400b8875093e001c0ab8811099e3fcc3c7871300b230ac2748513037a01fc65b4017801a008400381890216016c78980e7094a02cc05880a1002e221422282a9015e0a4c271837307f2023c089802680b70084003800d02ae20440c4810b103a1e3c38984a50166028402d844506e610bc3f2907709d2343461e405b801a171c2d0802519d6016c79f80c1064a1e4a0c4c02519d619dc26e81278cd6171c073c5b5000e00340ab88110c463c4c44282930ace173444140af81620284154800d00b601762d080c080431f2c006c00d004202cc05784d90a0230aa006c00d00ba36dc611859880bb003402e836907750036012805b00b2003441a830f1162204a006c0210216039c00681bd00ba01640c4861f103613a427581a3024e205a0d1c4e9004a0b9423d41898042042c073800d037a188c40d802102160034274805d00b213ac187883b024f115c2d7849315d2181c16340e7804a215407382e5061e20b2073cceb00b6016407381271059039e187885480ff01fc073400d82ae003201cc6310bca1632006c02100b230ac2748cb90c62003409187dd0f9e1f5c01c8560801b00846158cb90c621874274810b0732017402d81890fba1f3c3de87d7195a133c01c8469062a177418b885b1ece36bc0069058831300840858189094a126444b4189804230ac65c863109d2039c03f882d103e343c4144157804a0b9479b41278d260b7c7e84023822e0b1a010c0250cee1ab401281d90042017402c8023002e045c16386131029039e02d8059043a354c43188a680ff009402c8323199a334c1668d62804313740128677016202bc02e8021087a36dc611851b0779013e14c909a804f01646e38ecf1cfd009601280271b36218c6548dc6804f009c1118ca918f1009e01287c30162016c6668f2522c2218c7aa40258f8602c428e9161004a31e4111822519910096058851d22c2016c02c80251ab206246aa4025816214740578c7322c202840ed818b030605ac0f187c30cfe017402d804f004a36946d58d6b1a4e332414b828d00d6068c03f86950e320ffc620851b19ad0096058851d015e31cc8b080a103b6060c0b58025043e35bc16680e7034601746e08007024e2ddc35887db215e055c2548026804b02c428e80af18e6458420d80a103b6060c0f1802518a219fc02e8d951b2235a414c8297051a01ac0d180e711920bb4165868308160ffc6ce851b1b31232602e8d950b26232468b855f1b4131ce3e180b100b2332c646916118e6087c6684c8d827e04e41108e5898e70164667451d99521f0c02d8059043a354c0a08137114e087c6aa41e38f8619fc05780a100b6042c0f181c719520872012c7c3000e02bc050802503c632bc28e8d89199a088477c451d82161f0c66284a50c5a221a012cca9004a33ac05780a118e6076c615851d14d931ce63987c3000e19fc02c88850532354c6bf4c73800e19fc63c8299110900963e1867f0162028402c82a51e260a446a9802510ff35fc74a81391e11009643f867f1e260a4405080b1054a02bc01281db18e6062c63c823d1a4931e63e1805b18f204e479c82211ea931e602d80591d460884755487f8cfe3c4c14880a101620a943e1800700b221fc0ff8d911d4604e479c4c73815e02840ed8ceb1ed2170c7a74c579df6362c1108f0298a302c4050805b05560302621c2e30c26123a3e1c67f060e1f0a620c05d00b636c42058daa90b7017402d805910b63ac2431c05b10c530ee31085b70b96159a619c08d185b171c133486f84123c022b0c05d00b615847d5447b80ba016c02c869318ad106e02c841b05850ace08982b308f5032e21387aa801b032c006486b8b6e172c2f6485f899a0f1242dc55f1d8519fe435885b00ba01646158ce309d232e433f885e90b7216c4354863843e21861128dae90b7216c02e80591856338c274867f10de3d6c33986c10b2a218c2b888608cff19fc68788628cff017402d867f1a6530a62688c0a984f27d4181898c9843173c21585ec84bf45ec12f4c159e223ba40b68e8684ab1bc412a4c139e36143c7f143f386f6170c672400d9eba00341f94c098c6a123c671860b0c262f92532c29105322992602c6190c362e925f5c0c5019e38c25f4c30f15b92f9673c8f26881b015c20690e497c7117c22e80349773171c0cb41b1836212320d9c52d0366148a5ccc62118812dee57684a712592dc65e98bd493c7112c16d49c7814602dc22248ad915a40ba284c5091e2e141c28545098a12) (ReplayFast.packedGroup 6 0x355a489c913092e12944874ae195c2274c2688b9c95c3133c26989e695bb0c2c49c49578dce3da2441c6130c0e21444ab402785da009a3eec7dd05fe0be450b47e591061f9256ccb4d099e2cda54ec88511260c144d149139226127c54e498795b2261c17e8a1695b30c0c17d89aa804700c400f8022959f13945464a9985f62b5254bc11305660b14547c36f06be10f2546c631071e113c1fb8820800b00144854a459572133c5514a3582ba115c7998dac94670bec47c49cd88b23c7a4e5c6131e81271616182c9022210f24d9c059058d268648784d311bd26464c784d314f922164428a9d09a2264a4bfc30f15a110e621c8d5f16b1177615c85dc839b18c40e649558a7218c42278c450dd60ff41fb8367072a08d2228c45118c9251e2e38792923f0d9c15c86e6919313ec20248b191620be417f8a1a916328b417d8adc914f170c6ed4897940e0bec53b488796a62aec1828b10910b134c6ae488385f20bfc50a487789721612353c6a71b06132c522455186ca154241acc89106921d6078811690b700d425b8e789053216c414481d88b62072431c5c517fd216e2db85bf14b921564ba85bb120920fe8498b9d094a255241dc5c504cd204e29d8812906b085c13f8260905b0364154457d84fe15f2414cbe10b76297a205c6e70815207e22788b6903b18d4803481791da06fc0e18964902b20fc4d986e112fd204e29e86e68fff14ec45647e5944e0bec56b47dd94520bec56c47d7a0be3dba1c0c3810fae0bf41818a0a82bb115c0ae445188a2135c1ef47db85fe284a23bc60f0a7e11dc373c1150dcd1f5e18083808b07183c23f85828f63132c2678afe8f2b183c2bd84928ebb415c23b46ed85ca3a9a373c10f00691b9626984cb13b11ab61088e2e8cdf116428d461d9bf63ff463d86c51f39155624f8554880b113c26e84048a430d441fe4405880a311220ec65309aa2ffa204c3031005068e26f852c81670bec40140b1811a139c0c940218ffe008418781a2804302cc0d180b100422a5c54985bd0f9e243420484a51522137433b87b10dca320a204ca970b7a187c3ee863f1816194c26b87870eba2ffc84885c713f22a5411982a0853f187423b41e38cf240220d1c0b100422b9c57685bd0166068c3e7891f094a320c57284c70d5a19dc3d841a394d2188c5738aed0b7a1f9431f84c70d5a1b9c3c3865321221f3c33b9029141a2bac37e8ef7048e0a82058c0b1061e0084058862315ce247c0d184a515ca0ff41a88c4d15d5068e05980b10042247c8ab878f0e261e1c84889a115ce068c572907709d613a43378ae30dda0efc7878aea8347188c1fe83511b262baa085c677227102ce83580208163008483581a280431ffc059829f016200840f1830f0216307a0f1ce9b021713547de84f7160610245f683470921008620e863f0f0e078c085863f0f0e0c3c01041e396de2e044e581e31d75008654b8021132110765738ae115da26842de84d319650a7e059829f0a421f3a14fc29f01621f3c3eb841d061e2a5a20ec10b0b7a32cc267830f1522076433b8e4b15290a7e0588ae715c22bb420e8a690c4e16f460584cf15ca0a7c3e740b181621e5457782fd13991e5605881a3061e2b9c57689a10f2a0c0c31f8a0d0f1a171c57580e38b9a038a058c0b10ffd14864a184f70a4102c605987db01620c3c40840b181621f5a085c30f151902c631f87870eae0bec17c830f02d6194c53d89f9021619dc0588a948fb72b9c570841d15da196c31f87870eae1f3c3ed8aeb049202c450647db8cb20a7e0ec86771c962baa059c7ff053e02cc0ab8813061e02cc14f88110fb5204e5738aed0b7a320a3edc1570fb6188c18787e595ce4264576429f81660a7c3ca82fd138a127c340479595c2107624f891e853f02cc0d1830f0166068c31186390f0e1cbc57089a115c61e5448f41a394d20bf44c840b3883a1f940598b7317062e3454c8aef16f2189c2de82b10892132c36b867d0a662e2a059c7e5053e10743ed86230c72068c1878ae115da02cc57141a38f0e1cec3978b6f16ea132c2248cab021232cc08083510312068a3edc41d152e2a4c3ed8d2c8fcb1f943ffca99061e2bba3f2d1570f0e1f943ff829f90220a7c24f8fd490232a3424f890c8fff1ffc187873b0e5e196c32c8ae115da2b8c62f844919560d440808189141a0924575418989ce06223ffc73b0e5e196c32c8a8d14d22a3c62f82fb089232ac273835113f204040c447e595ce1f5e1878a9282af055c3eb89c48fbb2a5c3728ef28fb72a342658a8e8347068c5198b808faf134c2668b6a8f9f3f0453d8fc1061e2b3a3e5cc8704811f0e2688c7e8f7b113c28d475d9322134454846e79342134457246e59322133454746ad9342133457141e383c616dc5bf4693814e02dc0ed45f38be610ba341cf8d039119fe130879b04c902860508acf05fe28320c8c72b0321187608986130dcd17761ad82c68b5f07fc3da82910dc9001e0038c088ac3001c5f1451d800e2f920f5c00703d509a60038268863f001c18f4285800e0a1225cc0070971146e0038ede8613001c1844235800e08d2138c00704e1130e0038f50896f001c60d448b800e3e8a23dc0071c8d11560038e3e887b001c7c8441b800e3cf2205c0071efd0ef600389468777001c6184317800e309218ac00718b9))) (q (q (ReplayFast.packedGroup 6 0xd944e240a1828a032c31b82ed01420d3c15383670b9f0a647c143679162221a050c1450196188c31c878d0dfe18dc176834f06ce3afc050909f098e388c4e2900f00622a14290c63107263c7a050c2ed0fba073405081f380c6374a0e6c591039a0dfc0f986ca86cf2cf44588cb6869f18dc17682b398b2328c4e282c3067e32ba012cc33004a039a0a2c0cb0c6e0bb408d41278b3e3eca08dc2b311220d9c4e240cb828a032c08d830b0c4626ec59b8b5b09a616dc1c58c7e8237032c08d830b0c4618e43c686ff069e2d6c75f8b568197148431186390b72051408d87910e0a18dc17680cb024e1ad42f941278b723fc465a81270b9d032e29086230c721e1c3ab8cf90b72051408d863705da19f40ff86b5213e131c0658cc709a62882065c63701963da235ac63707023da426f80cb81961e2a33ec5210b72051459e89c109a63fc464145f385322e32290c11b0c4618e43c387570a4217e22e8c30f162d051618581448b9f188c31c87850cfa28d20a2c14514e10d3e31b82ed16d63c720a2c6230c721e1c3ab85f906a233e429985b921221e1431b82ed0c2e3df416182af03fe051436c867d0b6228820a2c6230c721e1c3ab863705da3df42fc83510a6616e484885b1028a1d6c628411b8c460d3c08d88430b9e30f465a830511c2134449245cf91c630f4614411b8c6e0bb41a781df0be6232431b86230c721e44382878f0d7a1e34344878721221d5c2dc8cf90bf231840fe820111d6263414c873504aa17bc2e885cf02362a7465a411b85f21ad47b4887b134e0d4c08084330236050a4c6cff115c232d2475c63705da188c31c85b90f221c143c686ff11d60a6475f8255131a0c1443d8320931b0be44d5898d15fe2e62475cff1196a0c1460f89ae8be718dc176834f03be17cc464c8eb1e1517ce31b82ed069e188c2dc81b9112631fc1c08f690bba171c3c5804718e506e631b82ed0f0606e21a7c30b0c4618e43c686890f0e1d5c1a78939127e210c2fc8d4106a217cc47c434f8c6e0bb41a781b9973216840dc434f8c6e0bb431188c9178629840a28ad91951051646486230c721e3437f87870eae185c2998cf91a8228b43fe8a211416271475f8145145211241a78ea0978718dc17688c90c4618e45e18b37169a18dc04685c7182e11245fc8b429787188c31c878721222f0a667c209084533365128a1f0382332e0318d80999310bc23d803a998f07fc4be4cc589a232ca2f9c5f3186532e62dd85b714592fe633c8744910f188c4438bf9046216ec1828a1a996f28b444385bb046132c65108b3d16720a1c5684caf8c0e272a656c33d1f6932a63f28c7e985330a449b4c9f8c0e272c1c4843c978716e45e1448b98b217142a986110915326619b82de978714cc6c987d586a216c2245ce67091515663998910881716ec84e40938fc609a4070861101250de662c85c50faa33a42ac8379081523ae4758d3917862d3208ec61302391ffe29c87fe973318dc01047958c061e522c1c6310b050c7e015831e952f16dc5cc41ed8b6e07b21ddc5510775106e20d8e269193224454b481f903e23220e6c591039932462de8cc6879f13641e74c8d8cc63f622a8c53b0aa1301630b8c0498f31984639c2670d431a8413244678b7a119a60bc4cf182d026e268809a8463133c11849e18b6e340a18fc01d063d0f7e26c83de84d33164134487990f216f42db8abe8b63039c2d88f4c91d726ec47581c713c13196025878a8eb718dc2a2875b0041317e17e89788eb7196c83185f70eb5317617f82f911ed2c9e593849f093624c2593c933094e2c9a628cc5114420bec5684c5185fe0be4507498d987a129c32d830105f221ec4d3898d0c7e188c3c78d930d7a1c4c1a88515075211e40808146987b30f418082f911c1310653382fd131d30f647182fd1239106e448841a986330c451582fb15b530c617f82f9143130ae6158adb05fa26fa615c30105f226b2065c5c70116012c13383f90516032a394c61305821ca2098c131001130968ab80e30f19308e2278f1e8a37113c62286eb021e146a5c6c321171a002260fc4d1110d19f630b8533189a118c33e4aa5946a2a9260dc69f1511302e55d830f162125a655d84cf1549257e4af84c912d1302649f8b3d1ebe27025fccb3d154a0c1457d4bf396922fbe5588305160d2a3e4488e27151e303a5f2c1311d9116361c9858c97c7194c64a84570a352ed65cd84d113a12e360df815497130dd428d41a9812e41440d4849297072e0c26984cb13292e0e54d84cd13251ca6394811c97032a7c2678ab496ff293c2678a3a86df2ed41b749cd80620e4c4e6411d85721b9c08e843c96f30c2c4bf4b778d4e2ddc5da82330f612dde1b7823316e72bc42648af28bc31d4c5cb436f9b662e6a1afc99909a62a8a166c36f06be1b9c16685e088fb11d45b9847c96eb0e3c318844f07ee11e25b9c4530dcd13860ec84e117e603bc0c9418986a206224d4cb7313520c0c50a4b7385f60bf44c2438b871626a41808ad696df2dbc4d782fb13112dbe17e830314350e2e17c82fd1375060e0c18524869f14fc1c5835d08ba0d3a1bfc1cd1cb60dfa51ac30f15f5234e27b8a349187234c63088c296d713745464aff889e18c41c789cb07ee0b1208cc14309d2111c08c8aeb8c62453a574caa5093e2462571c45709ee) (ReplayFast.packedGroup 6 0x2e2c36a82e500c637ec5c5897717ce16843748baf075e2f5c372854f07f90ebe03184d1085a070428a874d0d761c7448483af02020d4423c46e98b860c545eb86770dd11b9626e86770fda1b945ff46e982d2376c372cb231a7e208a36ac7a10d7f2b2c1878b228d73412c68446b5994631941644315885a070403181051fda1afc0a341078e16324204dcb67020e026c49e831516a212643c18b3a862b041c3458b5f0ce62d944408b590ae213a437b410781362cb4434893d094612745a88b3b1eb6113c31683fd0dd63114339810f20e23c7c202833f083e1e7411a409b81361e0c08381df0d1e24f404d89bf167604147858e6f05ce0d6c543831516b219f62ca8382862b3be40ff8f191456164c2e3883510de2d7a083c673013641c4543868b16be2d9443486f709be3b8c19b8693062a19b4814821b1d3e28aa04dc09b137e1ad426984cd16762d1c083867c8d6b2cb449e89bf01361ad40318f5b0b1e0cf46778dfc8d6b137c49e8b2d16ca2d642de867d16761fcc1aa81050e36018c39b83af037a109c815467d90d2137c3f48f5b10421bac394810f0b3619b43de409b965a2d945a8842d01362d644df8b5109a21a3c49e85150e9a1aec4848101020a2fdc59d409b965a2d945a8842d0b7a18644df8b51127a026c56d41578bbe129c0ab467b972613344e946238df618ea207c801030731141fe8b031f7a13dc20783d3030517ce4da84cd166517863ab90910bf239ac78745cf8dca2e3c26689ce8987232c25c84c2878f0f1c252849f166915d62e685d9158915664fd84cf13fd13964cb84cd155112ae5da84cf09a627921bfc4971fd906266558109020206221b8c5c7058e0dc430891ca86e3316416381eb0c2230ba11dccab021204041a8823a828b134c0a243678c2e18e43c385330aea1f621b0c783081e0ff2157c59106fd028605082f90fb509d630882bb0572155c1b28377006907ce2f0875309962eca0dccc611e1e300413a86e8828b132c4db40cd98b2328c161836106e210f2065c5c319c24152050ca991449001605080050196245c253849f152a1e0c55140cb800a06e40a2400581420014066890b019607cc48a82af11be268418084aa855f243c24d890d122618dc1578367095717cc6414367899624447de84f7087e1d3c0c28524855f242c17f82af11e907ce06680050142032c487890b03e6237c18086d483e7033400280a10196243c485861f0a6616e4626863b0daa0d443c382ff212216c447a40cb823e0014066890b122a032c46f83010c3e16e46268c7f06a213342ac40cd800a0284253849f03e6033453e8913102217cc4c9830119062e0c27b84571aae12ac55040cd823e07cc05084a5094e00141b380cd07fa0d443c18c491525033655a8997152203342dc8301098e253c63f83510c422dd455b43678f0629ea0f9c0a1093e129c002863703e6032c489881106ce13942e785f38b6e2ba22e7cc830956371455044aba2ae1e143d28787212235346b683bf09562c0c6a144e585fe0abc4fd4367800a455c3c390910c3e2a7c2dc8533189a1f546a089fa819b2ad454885b9151a21140668ab683e729ec53e8e270c3e0d441b68c4d1505001618580050616028424f897f023e0d9c311863b0f0e1d5c22781f320f5032e31b80ca86cf047c18580a1094a129c311863b0f0e1d5c1b383fd06a217e43c18b2a878f24cc24b893683e70d442fc8adc83730c2c0dc81f3014106e608f81b886cf1e0c594434f86da024a157cc591ed21b2c0888c9e853f16e412ac5330faa31320f9c49f1ea5032e2728113053d028605080cb2281051649e83051255032e18580a1061e2b6a050c0a10196242c0f989188197032c050863705da05141538255055e0a447c142af940e0a641e38c3b1406164408189f884ab095446a8a7084ab0a9c2e78a06828b032c05089f721562a22065c1450196028431f87910e0a0abc12a829918350abe0f9899a828b032c050863705da185c407898f151218fc2db8787058631045338cb310be29fc1e7811d1321032e31b82ed0be605140508879019607cc56040cb8c7e1e1c84887570a66032a0f9c299090d0516050863705da203c0a283671505051629985b90c7e1e1c3ab909101971f542fc40a181420abc1858145127d028618581f30b6e028406586230c721e1c157834f07021ad475d8b78869f188c31c878d0dfe18dc176867b069e3afc33e90ab0ffa255235ad0ab12f919ee15385b70c4618e43c887050f1a1bfc3c3861703be3afc33d86b52156333235ac81512fa26e421686b88cf719ec35a85911f0a3c3414981c114491ad65a7909d145119ee4be89bd052616447c241f3861607ca29bc5391b0907ce05082af0e4a032c31189c1197233145a98c090c6e0bb41a781f3165d0d3e26e8db6855f0284065863705da0d3c31b82ae869f3da46328ca2855f31647b48ca3039b247c1614145a15623e2050c0a10011041e1b987328207018c6de40a1861602840a280cb0c4618e43c686890dfe1e1c31b82ed069e0a9c65c8be91d7e073433e90ab0c6218dc17686170ff228843fd87fd143e271461080630062007c19a839311a6073c6e78a230cde0e1c224863d055e1c4408381030efe14dc33d467d854e167c51482931f0907360e68f83052628a21a7c34f019517ce62c83679946)) (q (ReplayFast.packedGroup 6 0x1684041411d872a003408e8d090655054e00682c901aa024436a815702a6031a0abc01900e201dc03383f118b20d12063c00d0586184c30380c682a702441ca8963023b003416180370196168427c409181aa024400682ae81ab0034271815301f6055c2ed84e301f60b241618115006e04741c880d50d72258c19540d587de0fc433285c701aa0cca0abc39302ad03ee07d806682af0b1408e8d8482a7003465782c281f7171c64d40c78f16007c7e9839703ba1232048c00d0b3e020e4a18fb280af043c61140378b4e0dd2006c2e5006e0032026c60b001d0036006805702d20134041405f85820ba2026c67703b2139c2968527009a13ec02f4083801a042c02b405f89ee138483f8c6e80af0a74175808301960d941bb843d058e0a7404182e505d6003427381e1064e032c1b28377087a0dcc4a183250b8604341dd859f17c60244063818707ba1f6c2cf855b00ae1c746fb838501f608947a28f471e863cac77c819f00bd03ee7848f971f323e7c7c7819f04f6017a02bcdc71b1235d46f48def1be609bc035805707fe0cec6c78386818f139c36d819307ae1cac3ed84908123139c1f289c71e5d020e00684e705d60b942d0808306460c944128a6d004247dc4b183a707da072c08981110dee0dea041c2eb001a168483589430eb63e7203fce9117ca37ea02ec66506610036172800d006f182c3008653001f003c04b40238b420c4a007d0511e3e00c46e5400d85ca01fc00685c30761003602e800d0122003c03f832506460bac17281a3004609142e390290f260fac4a181531fc23c646fd8e551ee23f745f5819f00a200dc13b8082804701741918325001a003c0d1807f053a0b9401182c705ca0bac15c8c6900fe1012048c3db07b1008e160804b00461f8c1b187bd23ee1b7c1cb816f0e6e00f619e8206801f0f8c1f0400d80fe415403f805d064a0c8c17582e5001a3fe42e3879312863f2c78c8dfb018e014401e84f906463c640cf82a3048a0544026874707f6395465e8fe6801b01fc02e832506460a7417582e5001a11e416385dd00421c941d3800f009b0fa41f38824801f11e402680fb07563ff2006c07f05d60b9427c805d00fe0eb420980dd064a0bac172831b012219ac2da83d512c615f41548b0307fa02d413e828104ba00847fe8157001a003c29f41578936055c1ef40918826017406e8090875b0bac17283ac8a6f09fc4284405928618721d8c55319ca0ec21d5c3ab08090eb61d1802080ff0a7417583ad0a6e0b1c15c807e8a6f0eb414e82eb058214dc2ee807e8a6f14dc2cf46818c62413c1fb466f895e37c227cc3a700410e8e1d19010880b1a0424e84a713a90eae60a83ab19e10eb617585a08353336c337803480bb017433b83ad002e170c08f88a70c161804304860d0aae0b1c1bb811701da06a21d6c05d05d6168418986771ff205a417283ad188a177401084f907da0fa41d343ad80ba0bac2d083130cee3fe417283ad0bba101485f84f98042090400184750c3910162d086770ea50eb616081690cee0a7417582e50fc6101437583fd0f7a13e41b183e3072e1cd21d3c743075a0eac1d38df4875b37841d68fc688eb23ec521849d120d003e1d58063001e1a044b0814f125d0f7e47d849b094e320c17d892080bb0a74175805d023e250c2ee866d00ff170c065836506ee10f401a82c701da1ffc66d807e8763183c30886030a761ffc163868307ed077605b81c880bb0a7417582e500ba0b1c15c87291286168430e405d85d60b942d0805d1286177430e405d85d601742d0865f05820a74172844f0fc604543de81dd06c6030410d80b900423de41e989c707620f7c09690170921077602e844f0cce11d202ec2eb05ca1dfc160829d05d60b943f1811506620774825805c8fb715dc38e405d80ba085410d803319b21ef23ecc4750cd2155a3bfc9430bba1dfc38e47d5844a37ca3bfc72503ba08523adcc7b1bf51d4e39280c08e9f09c42ce47439f9637ec1d48fe08e6f2e1c63642bb887a0aea0c1cd0b03051cd60b780208e673c646fd81351d911c9636283308e3b1c7466a8d9b04463ce238ecf5510c23c9238dc04b10e9008e160804b00460dea388c04b06f5194617586508e1725d42df89028def0cfc0b746e98062007c08b46e58cae11bc35541dd814a02d40ee42b5856a0eea36ac41312c5169e02582c88a7f37c46dd85a71c010e8e4328d00853b0b9414e40d581aa0fc21cfcfb11baa0ea47d3438d9baa3ec41d18fac858b184429f854105771b9c162418383063e920e9c4d3020a0d5438587f6839b134c26589de82c701c403b83f0813718641c6400d8136058c60381cd0f061e840068677073e0b0c15d812d03a60cba1cfcc07073e25dc36a8461067a3af409c8dd6873f301c1cf86d5871e0abe31889cb058500361798c0712ee27c45d7810517ae1264740835b03823c2c2698be703ce0e7c1c78631055e2f74466800c875f08947ac41cd96460b941878aca801b25dc4f881c1175e041459182fd039a00343a1439f88c232b20e6c4d305fa15b20c1cdd3073e3eaa0b1c09b075e301c46c897713e22e2c24e84a3175e2f5c0c18677188a207c0878163039a0b9416086e500c6198428d859f067a118470041cd83062f1c46c81cd1dca053c59141cd988a0ff40e685a0875f026c603897713e2) (q (ReplayFast.packedGroup 6 0x106e1878ac087f3329c4b840fb81f631fa1f3c2031e410f661a8884487ab1ed41a7c9fb061e283a134c26910690cee2ec868e865b084417142bd8b6e39d213cc2bd0b1507de319844b04821abc3e581f71b2e0666240908e830f14142f640e184f21462049c14518b2024c19580e1030e0514049863703320012134cc89041a19fa0f2c0970c29066615b8e6718b20cac07080f909ce023461984e101ce0094646819304fa1e7c15582710076028c2144093828a0794070853d0c2218dc29c86030c1214bc049832d05e6187c00b863b0f1a1bfc1348913107e06642e98eac84d318dc0a281e501261714070860f0c0614e430882c70a7a18241969019008e09a400b82f30c3e18ec3c7871301da44f462383e707d20c3c2ba8ac8865b171441a82c707aa0b8c0768117008e1a8441d41e5830e18dc0a28f69009617140f286110c0614e419d853d01da001441a82e283cb18dc0a281e5023e3da41ea85dd0c6614b463c832587ba025a0f2c1451f5218dc7b4804b18b2167c1a783b307aa177408b80ed000d05160f285390f5e051420d83d905e60c941b58953164e23ec855830716f50c961a8814507b20adc163810d0202079417982a71cce106c192846d088e231c04b83c108f6443c1088424864b0cb41928b3c865b0cb41fc830714410fe618390ab16750f660f280051b8a0032196ca0f21562be20f2c63703ca051427385c309c24054195c6110a7614f44d942c585f6297a11dc30f0afa2c720f2c36b03ca0bcc1538145056e0b1c08686370b3e14fc1dd41e5800a061e1b5800c828b051429c83d90c66047c15b818703ca17ea0c3c3d905e618dc0a28539023e0adc0c3823b0195061e1c08617164e23ec35b91570f0e0c1c0c38b7a84770f6408f814506a20bcc1c086330c2e18fc3c3872f07f2040429686e50ca60cac659414587b20bcc1c0811f0c6e185c0a285530c6a1384307861f190618ec263878711360cac27b82c4828b165c08f83d905e618dc2e184e10c1e1824301863f0f0e1cbc0a286ab0476292426c82c50cd613dc33c42c58f6612320a2c63f0f1a1a243c390910702320c2638145058a134c4e0832d1379165e1b586370196047c1ec82f3056e18dc2cf8597063e0c4c10b80ab017218d41a1839709c240341dd45538aa6127c3554597854e16462cf80c087f30f6417986371ed10f9e2e685d312e62f4483b89ee87b318dc08f8005001a3714270852f0c12184400b82c702020f641f38913110a32cc6f28a050b7e2b221ecc61f0c761e3437f83f907b21644187857c8b23261c4148c1c8afb333c8f78eac87b3302c18783d887f30c3c1fc41e583ca198443a82c68aa721542db870a897b1e7c25e803a8a9329542678a408a7f02a404f80ab015a209c06045378ad2338a296c5c30a721c6c2ab452180ea01c404f80ab115113862e184e10aa513e647389ea836b1a8c0da848c86f329945b48a6506f1138661a859e894b0ae436543d987b22c32234c9f5211229d2202ca3d11aa2e9a1ecc3d9161d0ffe2528fd687f7286c58b8ca116390fe657b8af915f60f6453543eb893e24921f4cb11135e1a3449643e7984e0bec62f4379852628ba1a7c34f0b3e0de21f0c59120350f7e58882fd13cd0f6e2ee823c852f1d0414b8ebe87b31fbc37d8ebe87ab0bb435a43b1a0ea08621d6cefb1d5204d46cf43ab85320a4c50543918526159a1c3c2990e050cce19989c305fa2b7a1bac8cd0b722f7a1a4c28b1a890cee62c84b686670c0417c89b0850b00d414280ed09190cbe1ae8e84864f25bc73842af808e045a07dc5f501f50516193878d0d1205142698307055d0cb64df886b1d121d52159c5310ac90abe15782b31356174c3cb432b8702047413b818705390c9e19284d3060e26ba192c30715f50b166588b3a828b05143cb8307141d0ace56884d3133d0abe4bd84d3141d0a8e2f684270bc10a7633d84d30996277213bc27709a6133451b427b84f616f42e08a1a84f728542df8b1684ef2604265898284bb133c585424f9622133c57d41dd95aa133c56841d59d822edc2658b9c839b071c0df89e883973e542768468833f42e472b41878b7e1b6418390a282d30c1c1858a7682af037418b41538dd21c420a8cbaf0bb22eaa03dc145099e2dc45e9807a828b2ea466e4127839a2e5426689d4823b05142f9411b9ea60c1c1858a6a81f718642a44091926a13ac49b4083902e24ea03dc5d317a1019e2ef84d3099623a201bc79503510086592830f159900661a4848e801b0bcc01b800d0b6600340e78037001a019c159800d00f6019c01b8083003200b404f80ad112205442d0802106f60e9a041c00d006e27140418091006e075403380330062007c3df8cc902a202e41214091801a0caa041c037001a27142d080330d8a1c5401b800d1efa03ea033c00d00f6019c01b800d010627148078037001a046c4a1812700621482041c091001a01ec04140fb9286165a048c037001a3df201bc00d039e0bcc04886771ff200340488677065a003416482c30c0e184c29b91f700ce184404886770fd20cbc0f380d9091e0aa401b828107fa21d400f8397002e3c82048c00d039e024206ac6630cc241941fc40c78c5a093a048c00d00f60bcc04880d5001a03ec06382c881f7054c08e807500e2019c3e380fa823b02440a9811c8107) (ReplayFast.packedGroup 6 0x392140c6530cbe00c401984250b1a19c48bf852b012e0184840877b0f9e0394140833105ea04841888a688b1b182430082390b1a1cda2efc00d000915462a889c48bb716fc73d45c9801a19e22d6c5ad060e2bb22d6c00d165d165e24c83ea85670884159457d8eea399220bc4170af9162e3098605065915f65ad8293144d15d61488a4a8abb2cc41838aee8aab11540964553861e24ba21bc00d05d90ce621b83390db914d631a8c42891f123c248845720991416476850503822d3a1a6c665054e466418b826482b30d340ac43f580e201dc1fa4137826e04e46c5452f88fe1d6228fcaa7099e2af2284c3e10019138e2e18c34839b113c08f84e30eba31a43c18b7d117625ac031800d20d6043c0ef8b55039a36046c5855d0e9e0bb21fbc38f0c620fda279c4f30a1223e2097c8c11822147c097813d1aa1147e60888b51a75142614c8291120913fe27f82990526288227fca4105222cf2279c293052224fa278c0b9239104ce7f280b522c101fe03f8133027e3592250c6731ff1124e418846d838206fc5944469857e4182233c873060e216220bc29120d910563cf87be88130cf411c4405811631ca1dec3bd006a147441b80fe87ff13ac8348caa87f7194c26c819c87d7319c8338caa81eb08bc07a40ff857e03fa1f4c62f0ce6192a1efc535114109361268f7687ab16fc2e983d487af16fc1eacc8b1cf50e4627385c31fbd0dde1b2837707790e262cc8379054e0cf42308fa086cf2f642678bb086bb2ebc2678bd68193105406489e0869f039c619835104fa1e7c217432996a6133c59e4001800225bc1298e7c858b038c3d642a3967e133c5aa4263884e428211dc4a109921e0c4a2405d9c5a0172113cb3b099e2d4207fc45b01fd06e603a807104c500462b58010836f45ec16d417986f61c44768411980a6001202ecb3309922cd2029c01500a6017408c8329186504662e384e714da402c3a288cf001d0176059808d09ce00340c980730e56017432f81b9138a0d741c48f4d07ae124202ec5c709ce29b43a288cf112a0172059c08d0b8e003433b8ff903b232340cb405d94da402c04b81b70925014e00a800d1dfe00540068053151e244c187809c80a700343c1854514c2455c3c3875700a6187c5528c0b099e08c444b805d211202cc590405d861e286a029c1190a8a298431b91570f1a1b8c30f823b00a607fc1c88293044d014e006839922ae00543c387850f1a1a243c786bd0f4a424427382a3227e05e41ab83530c3e0d9c73a805d0b9a1bf46308deb089a0a6c14781bd035a17b40fe840100a642a2151c4cf09961554529423b869e42ac551830f15f104662a28a6122ae1e3437f87870eae187c08c82a3181608c444b823b058a0fea11dc53104750a8e8ab87870eae046430f854514c21e3434486ff001a0e641ef8ef307aa159c151829308d2281450182ef152d0a8e18784ff0546235450b43df899e01ec2658c470ace17b42aa8401035a09bc06888af116613d21eac5d30b9a0a8e58d82fb14b901762e6805c808b18fc02285cd0f0e1e3433286890545017602e863e86bf17a420b41cb8e561232029c0530f7106e62e384e7104a30ca02ec7870eae17e41a8878d0d12424478785ed0bde0efc213828b00ba0fba08cc3d5080902761ff83eb15e501162f88486802b00140068783013a04648ab878d0b8e038c12281b922ae1e1c3ab8cf90c3e3134022909118c216e43c787130c320d7c57086d9078a0f7c4268afb07d2125c0fe83530952072c00a836686bf107414e83c508d906e604e811922ae1e342e380e313360c3c4d74015889a005439181b88233027423384f106be00343c1800d22ae1e1c25584f30232154c2044119861e125c8ab878f0d7a1e3437f861f164224ac28f868d038214240828119163513ce587895117a90d7e2a284f106be0bf453a44f1801a171c8ab87870c3e19dc7fc8ffb083a208c83e84f1029e24ac6538af889e32f145828b9109a62542233c999061e26b2204c61909561db45d6435f957221e42688c82813b455c3c287a50f0e18642a28a610afa00341cc835f081213c427985cd013a217c3868a12813b359c8ab878d0d1217342f684010c3e06b473a826f01a21e1c8488c61189a18642aa846709a202741e287f50d5113ce8ab87870aea0f1450d44f1a2ae1e1c3ab840919f214cc1af800d0afa151453087850f4a1e3434490910c3e1864297885f09e2286c2e68d671cea16b42f684f301a21fd40f4803e8a5f140c8ab87870732151453085551496200429745558c3e31348ab878d0d121e1c84885cd1ace39d42f6846701a2100438387668a5f2dbc75d8aa488130d7c89f43e78f0600321afc61f1a8215f48ab8787081213342a28a6106063aec00683e7001a0c3c1af8801155d0f9e2aa880115f1089e7ff82270b9214bc1f3457d8c3e15f42c58a31061e26622c5c30f12f115f64d68d4112f515568ab87870c3e15542668803190616e450c45559422350458244e589ca13442aa457594aa13444c44555899226520b6c8ef0d4a05b4633455385fa2be229fc8ab0c7d14f600e81ea8a770adc65744538062207213cc54104f1016e229805a8a5b194c44a45198b6e392a284c4d30aa9141618d881688ef150423b44e189d214221f4cb0709d60fa2236c61f160e2bec4d78ca71259))))) (q (q (q (ReplayFast.packedGroup 6 0x67a121c5d31bc508e61838b68846f061464c41e98c3e18e43c287a51f261e34344878721221d5c67c80e5054237ac24381870492427c21981e905de13bc01f42339c76088469a42278b76320a100c37306d216720f9ca1d060e28ba0c4c3bb06f505766b68563084501762e684e70b8e01720abc00d09ba42145ff40e58b6e345203cca610b6e16f45d0807903e6195c31f87870e5e1cec07285b70b7a2eec3c3872f0cae0624080846f06a210bc7a6841102ba30cc0ab80e6831322f40de87910e0a16dc2de8659162a337c1878b59080e21e2072c449031101e603c80e5108616f42db861f13d6329c5dd41f3893e210a072c5bd0b6e2e8203cc5bd0b6e210c5d08657093e039431f87870e5e11ac2fb807881cb16f40724079893e18e43c3872f0b7a195c03c835101ca11ba03cc49f0b7a01e4072c10509f101e631c84d90ca616dc2de85b50cb227ac27e807917fe2d640df838680f316dc2de89eb0f1e1c4c3c386c90cae16d432c8bcb01ca07042138181079e01e417041e18c42188c2b241dd89be31c20eac1d5180e077459a4111822219420eac1e1172e2e7c0ea811883c3024c5cf41d595e6075459a8b9f008a0be4049887d190507565cf81d51736196418d82cb111222345ce9157057a17343c3878d188e424434481ad04de17b420080d106fa467418c82ef054207820eacb9d173e07542de81e181262e5a0eec30715e507560228c82834f3e8470082251e9506760498461007903e62708c130a15032630d83d6818f2f142758bd4816b046c057c49900110206254908680f712ec246406588260ed43ac405d8a660234850842701910116022807b04d5011602280c7060e011403d827c808b01ec0228245054e0204022807b00ba0a440ea824506de2ddc15e822700c902060578045048a01ec153808103ba093c0f98291057a17341928ee701f2163c19e82e71f0d020603d80b5065202040d340b5808a091403d82a705260c1c0ce8233057a089c15140af808a091403d82a7015e07cc022807b03ba0a4412784c7192a0af42e683251dce03e405a833d1f4102be10080af010301141488081048a194c03d82a70466089c33c81e1046e0d9c5188242846f011405682bd0655089e31782b705ce278c7ba4201898e325403d804501020ca4149819d057a02b41518ad905ce15420cec07b044d02be03d81f3015e133c0a2c307167502be03d81f3060e2d4203dc07b028a131c0578c9501020b9415b907306121ada0a2c20100a605140ce407b80f6051402282010cae090c0ff8d5b107e23545f0414584020114122814480f701ec1008cbb008908066038367001a080402282370622371419580ad06b908de02285d30bb61dd4848828706b90806603832483e72be42678b0e834f2eb42678bd4818f29ac2678a6e815f011412284c705e602bc063806500a605140f940c785d6073c37740af808a170c1b781d503e608e4056c29303fe02ba022c04505e60942022c0c704a20114029851f061e0c92022c25101020114056819d97020c3c07cc25d15e9011607c8045061e1562022c25105ca031c17a8251098e195c2a4800d11fa069c02281ed16fe371411b41878cae17340c38dea818f0674131823704a219d404086a70ca607845bf8549095203e40d38349018e0e6410090710ab108062e585330cae195415882970c52082475f85ff0ec21c843ab877719f2151c2f6820108c60d62131c25104c60d261758250833b09440ce830585d6098e1e1800c833b09441fd8081098e067405681f3011a171c04b83bf06de14cc26381d500f6098c4f0425184a20c141a7834900b90d3e1288305060e08e41a4c6530b8e078c04043358b8e078a195cba5099e2f3a192cafd099e2c4a182c0f9060e3fba17aca43099e295a128c2511fde0f242ac830501f109461358081079202c44b48b8104a209f653e84cf150109461e48299148a020432b853304fa1d5c3ba825084fb0d3c2a3426b861e0c2c0ee425b8b0a16242108c3684872e8c2678bcc84731ec45b9423794a2133c51e41a794a6133c51f40f9941e133c50940e1851603aa040c081110a0c3c4d1408185e6224c1e4808115c2195c14c8e75095502d62e1862f0ca6341429c837704d5020e1039021018101062828082802702d48bd80b10ca6183430486010c16091417a836520660f2c212805501f208dc04b804107a6347400985a90472069c07040f9a2f6109412d821f078102d630485c504ca0c943d740b1811a02b419580b101f229b41c88fc9016a02dc06a8243082903e6073832b117a02c407780ad18660cd4619827d065602c407c865f015a12f481d40f9865622f405880ef00e60eec32080f8866b466483f432b804a02b624580ad01f204462ca800c815b01dc04f80ad100a00ec7a6836b088903e604685c506e203e441d80e70656155c088827d06d60d9400680350f3e0aac25286db08aa3442180c1c306021c1436783210692341a198cb1f06220c1c5b143278382165a188c2f3158e0c3c58f41b7856e0b9431a81b685eb155c330861485031224248845b024103960e084d10a290006000832680c3018404b801f006200cc1df847b0d2e168c1ce866c80c30cd4018803306260a048bd8219070a1b1410a857700c246ac2ad82390782025c05a85a500da4304840840d034a) (ReplayFast.packedGroup 6 0x14c45f817f812601a20bec2f3022505de034806f00da2e148ab411390da01bc03681770f0e42440894177a2ae01a20b9d157180631820abc619181901ae183884880d301ac0348871060e215a035c0690792055c1e4830700d5055e419830f1019044e61f886681ff0c1c42740fb84820ae4163406b90660c2c404406981f60edc037806d11ae01a446e806b1132044c3b78c3e80d703ec03588c500d2055a035c8d718c21dc437c806b10ad01a633486610b6a235c07f87f101f601bc034806d02e62314431880711ba0c0c61f829304ad05ce2da88d701fe1fc463087710de205cc2e3880682e701a4036830304b101ae07f87f100d601b417e82f705620bcc417411381f619dc035806f0e1e2fec69488a281ff03ec2d982e5022503ee60387df180e003407d8783113103ee07d80ff180e228c035806f0fc21cf439884c9089212642358101080e044e417830f10ad03fe60388b881f7301c07d87f100de01b48358899008a237430d88d7059a30fc38486d301fe2314058880705f6215a07fc24900ba201a07dc8b909a203ec40388d701fe2314037806d11a20bf442b40ff91ba003403780cd07c20b940bb882f052e235a07dc0fb0b7e237207dc30309a201ac03480fb1132186c32e86cf02fe04143ef40fb801a1344035806909ae1f7c0e0817d0d9e197430c8db7118903e607c83e701f503e607d863701f2044c7b440f98c3e03e407f8d41137d03fe30f80f9060e35044d640fb82320bcc07d82ff078e23541228c3081f701142e08c8281f307fc18185c101f62fc402284c70bea18ec3c3875707b2152a014c0051d2500663c182b7058e171c00c8c7d0dce03e415b8029103200642a088ac80330adc01480f90c6a0062014c0290792008a07ccc7d00520f2415b8635089e04a409580ff0096059440c8343098600d464381f501ce09940b983e507ba00341008bed08a20a147e9852501f209440e68f89057e0b2c61e895912ca222c3638966857f0c544e4846d18ad0a160b7831518ae3ff40a08df51be237b428780cf1d89059632980970682372a07fc0ff06260ff41e485c9128d03fe1e48ce080530adc16382b7002620642e28c7d1025006e094845b0d86059407f88370fae059400d802f005200c418083bc82cb0a140948635095a0ecc22d86c3057e0e0c18982e302ca00c405c821319b211a2165c4a3094e0732142c031050a043c38841378e6604dc16542858036116c09482bf006200a40178635095a0a14229841f19b2231a180c54d07050b361ba80b114c5081e31889cc834f081c36f81a684c337dc36f8260859735940a08e9c84e7115c351426f824203dc66d42558c164194366406180c2336211dc5ad05263a3211bc53b058d08c65008053141108b631682c105ce0ba422786810b3507b61488063038e08b434386e0830b08dc0c2869283d33ecc0f48ec905a63ff20f4c0711caa01d47c080731dde0b2c3b286b121e63e241398bfd1e9106b6072844b1f11042630c876c81cb010c60383c9001102761e08013054d024626e82cd08f9010e0488927125e24ac0218251125a16dc04e8dc50d2224a41df87d2813b24ac0488927125e010c128892d0b6e137c04e89210b86185c3e287c1062a126c31f80e5190a121c3c38427086210ac0d6826f0e5e13d426581090db20d441cd831d07de24741df8697002d0276048811f124d0246497809122ae1e1c848861f013a23dc14f892a813b24bc8ab87870eae42244954091925e005404882f318790246470892f22ae1e1c04e892101223aea04ec92f11c2187c0488c7f0f8613341288361124502462de892c8087024c4218c630086424430f86370a06455c0488791120a25c408c82f31ed219e449f81010e8a171c12a895f060223c2048c0930b9a07b442191570622311c3c684e909d61a242f68d210a0e0c5404882f3023225b44ad8631071e31d422b8c18812324e43e481e88087185c2dd809105f61b6420591570f1a1e1434487a5030e23c430b85bb01220bec36c8503008a09144808042812342ac49640438b76024430f86170eae1cbc39d82311246132436c82ff123a00341cc908920d602744908d7d0a7e32142fe810905ea033c0218338846316ec30b82fb0db2011411d8c8512bd024630f84eb11fe248c2dd82fb046225341878911060e1bb4048431592920034498831507920c2c48643159296003449885ad06230a6415e424f8ce6093a11bc1af046d09d62e1827485f3041419342f589961e9a175c5410d590b86015853c855f0d1c20c911b0ea1006622c80188547128c18a41d3893a074a150c39908e90a1e4108667206909ae135830715cd09ae0068b2a84c7171c61982af04cd09461318ad504d62c4c1288b0b04fb0bcc029426b84c6301c56a426384c642da128c251012619f4589426387922c4c13180931615098e58883c91626455c3c68689009e1734587425d8b1e406a128c00d15aa094458983c9216d0946049800d04c60974128426395ca2494031800d15aa2c2c58984a70c7e1e1c3c782630d7a09ac1a884790202044c43d814684d72c4c30f8c4d161d098e49284a71616075402287f300f22c4212ec00d15aa2b94173825d1d4e24940ef887b199509761738ae5161607541aa892500c63734173862f056e073c2d3878084a342dc56a424f8cea)) (q (ReplayFast.packedGroup 6 0x1c002409d806e132c5114075911e14a2032c4eb04a100de02c8b3f22ae1e3401b8b3d0b8e024c59b80e3167501661e4811a80a7001c08d403780a6288401b8b3902362cf4153829305ce001c2c98f8480a7288459d8b3f21562cf201bc11b00a600dc59e811b0096014e1e48b3e8097174c29885bd03c2090c10f8d5a808f163c7ad403781262cda005c053001500b602990488047014c854401f80a61de2008c0530e31001e3d082e7000e16843d082e700060034049855c800f000c0088007001a007c2e38268803f1cdc041401186260adc00382c7001a14840088e6706121474319821104b609e2008c0070792000c18a800d002200640ef849312863c62008c00d000e0adc18985210c66146c2e382b7058e17746398047022e03b4079801101d60304141903a802331cc27891990e2e0b8a003c3c900060034153823b0aba024c79d826b03fe287c1838a0c8007000c00f83a3000e0b9c06585a0800f000c00f81828007000c00f82b7001a001c31980110a721e8417382d3006e231c1a1809302e211c438d80b108ce01640fb82788023001c31982b7004600b40e7907305d211c40088614805b00b401140378c1241946a38096805b0b9c2d04023800e012c00f82eb0c66000c15b8023005a0b4c2c3816f225602ac01b817080970b9c8164007800e166c74182b7058e001c2cd8003003e012c169802c80970adc3b18003000e166c189801f056e003416b82e902de0f8c3c983e50cf210ec220834d0181001e001800700960194169819c80cb007c003802d9f5a00b46ea404b803e0b9c1f4838d056a03b473440078792167a001c06505ce000c2cf800300ca0b9c15b800d0c66001c7b4908f042215ac0254037868600da025c04b056e00342d08521002603c442d40378dce0ba2003c171003e01940018037021a0adc607804b0c660b9c006800706860ba4049846700b2365c3578278800f0adc3058007211d00de025863305ce003401b8153022e024c29c80f106f2027201bc04b0c660adc087847105c6001e31982b7042215ac23d81e480070194173801f056e001c31982eb06260d0c01b82c7001a012c1f98c0f0dce01d4038809f01523fa40ed8003026e1eea01bc343001a406c7b482e90fce1b9a003c01f0a6a05c400f816f00ca0adc16a8007042e00ac01981f5006e11c430a80b987a6025a003c1710096007c055820d000d019615b8c52805b0e947d9401f803e0cfc15b863501ca00b405c83970a5a0b8c16e80650af60b9c6c2833f072e003484583f2817302e41ca90b4805b007c0168635090205947e8402d803e0394094802d0f3a0cfc1cb8539056e183c3048581001a048c741801912ae3fa406041239d0600343888f68805b0cfc006802d2079039600f833f0c6a0adc006801d005600bc07286090a8207d425b83970f0202e40538019054a1d8c173859081cb18d415b80e50902059430a40e580560cfc15b80e5024641ac006869303be0e5c12a851a824700bc00e833f0c6a0dec1e481230256098c170412b867e00ac00e837b0b8600dc0068f690bba42fc0c68d19072a0192091c2b701b20b8c2ee820d01620aa2072c12b003a0cfc31a82b7001a325c097861508e217741bd80e501620a9a072c12b024604bc00e833f0c6a0adc64b861508e20dec04982e7005e0034072826306f104ae19f8635056e04ac19683968257007419f8635056e106404b812a81cb007419f8635056e0f04072812b8c2a05d417380551032024c1bd40e59aa621fa01bc02f003a0622016c04b07923da200fc03700660adc016801f068e025c1a5851c806f00dc07282e7074e01941ca859e80cb0e5c66c8064806f18d415b8413108e33640d68065006e02ac109908f090204a434d8579006a0a243e5808b1859019615b85730aee066201bc065082611140b383fd01ca211c032841319b206b40da82e7056e199433481a9017604ac27d88b7211e149c2c5857f006e07441ed800d16da3da4023817e83530ff403a807102fe07a20b3c0e500ca003420982e702ce02ec0f484670936129c3e683fd0fa1059e423841319b20adc054812b211e08442bd85811ede1adc0d4847f056e0034733889d02ce06ea0dac41305ce0adc00685c7037202ec095908f042215ec0d48c2d008e3da20d6c00d035a02ac3cf41ad801a0a9c0068413108e336403282b7035a3f44240908f04260aaa0d6c00d197e211c20982b70a8215ec8478129025600d418b821c80cb104c66c81ad108e037415b908f0902019406041ad81ba036c06b80a3014a027c42380e505ce18d415b82110aee15ec2bf858105a606a46c286b70b06399c0da825f07b605fc09b81ac82ff000c15040e582fe18d442381cf056e314c07282da82ff0f241cf81cf056e167c2d088c70aee3d8a0bec30f163105de0bb81c1037e2d020bbc935038625620b9c5751691044e1498299144501a62df81c3213a01a207fc24b04a63cb207bc2d101ee0482072c4810b0101be7398c4f089e043c08a84b706da1f62035c9f30b9a27c2034c70110790156072805505e6154c48d4055860e2502028c05500a208aa029c06f00d205cc035805280df01a40378093117d01be0bb80ff00a501b62db86d880a701a4029863b0c3e01a2029c7872122014c0bf88c280a7044c0be8787212201bc0368c3f00d2) (q (ReplayFast.packedGroup 6 0x27c0618545005a10e45168a2519061e0c025809d15c628a2016c307013e0e640618545143609ec3fa8a0b0532187c8ab87ab0ace320c3c885d50bae1c1466f850d019e00b4379843480231c9c02880108197298436c40c5887200dc2658c828187030c3ee804b1161030e0618c510c6e031424f83810232455c3c382b709ce187c397865b058e399c080810d0c7a11ac00a84470ca6404c13840c58086317451940c3813e2a3c1c040bf892e144a04dc2fb21562c5a04cc6630cc231cc7e4819280fb2d74179817d158501be8ab87870c2e140c037807d00da0134022407d85e61f92037c5030032011430b91570f0e01b403382f30715019e619828b0579016e00c8ba280b3003400382ec80070e640014053824a0ee4055404d8f06001a013c4d9002b0054029804d1939005600680270792016c00a8027180e014c02c8b43169201745a3405b804e301c029805916862d2400a8a2300b6019c1058b4480cf1a2c567804480b7009c6038053144601640338b4280b319f40134053861646a4026c3c9004d011e25180aa804f009c0498047004e01345a18bbd06222eea026c0270c3e011c02691570f0e424400a829f00b101360268027008e014c15e8059968e0c1c582404d808e2d241838b06808f011c13e8026808f011c0498026808f2c045de8047004e00545dd82bd051604ac0db87be808f009c5238bbd21562eea013cb09004e2c2417983071695009e1878ab2803f0d540554015802a301c00a802700de016400f86c10cce2a3200fc0f1009a01f40378015004e0164345801f008e011402d830b1446019e5a48249168d016e4fe8a7f15520a4440181c31b71011e0238aaa80b3007c037805900b62ab41858b4480b701bc026805b14962ac42d78b4880b7013401380f10416174c51181110131013600a804d060a01bc5f980270f06019c00a804d060a009c345806f048a03c404d8177008a16f4060811b1682016c49a409b802a0134182807d80de26dc1858994809b0054603806f193a01bc5f7801500de019c2e380f100fa174c04c84c7013619cc25088cf0099026e18584e4813316f4084857c80fb01bc1858aac80df0f2400a4067802a007c6038b43060e2c02023c305008d016e30c865d0d9e1b4435d81c1093204140bd807d0336051c0a181810356113405f86990d2a432c04c8765061e056a00ac015004e019c02d8783024d019e00a801f177e16f45e4405b802a016c0338a4d05262f22033c0f1002a007c5df861917921b4c2e380e3178d016e00a801f177e03c45e481090eea17bc2e68bc6804f005400680cb001a001c00f802700b32aac023c30b1685009e01380ab01e2011c033894d01362572023c027001a02ac02389b7006e074c5a340478156009c0318007061626545c18a9b037e0d5424e8684804f009c006800701560a9c02380530206016400f859b0c56003401380530156001c02382a7009a01a40ef805b02ee018c6bf406987fa08b4622405b801a02ac00f89d9130626dc4eb88e903fe07b202cc027001a001c153804700a602ac0318dc880a7044c0b94027801a001c0138047926a0c2c4884027804e007c023800d00a63d6c0ef40538626001c09b90350cce193c3218287089e21143d18057022a07241b18b891f19011e0068007008d009e0068007004e011e405885c804f009c16482c3022a0ae402d82ba804f001c3228647009a251a00fc11f004e0034003801f17e5009e33e801f002a2f2200fc01f002a03c401383e1070616540938b95066211845e3861b00da16dc1ef8775045e03842f74027803e316413a82c3000e009c12e8436804f007c023800d000e02ac029800d000e167c0134053803e004c2e281dd00a626dc5a082a31269014e1858ed3132a0a8c4884047801a014a00fc01501e2007c0238a4d179201bc0938b950c360f546e28330808f19f400fc00d008e007c08f811c808f0034055801501e2007c5118b491696044c2df811f00b2186c1ea8c81168a10b40238b40803f007c003811f1a85007e2e1800d000e005430d8da9230e0c2c558899513fa01a40ee8aa8802b007c07880151492320a00ac0150126173c048c783013d005632b801f0c3e00548ab80070f0e04446a087830185007e094801f018a16f458383070245007e09480f11906031400f809100320a72048c5c7009630945e0401f825203c464184c7018a455c3c3801f0b8e024414e8c25018703c44ed8ebb17210246003843f0b8e0fd431982b7012211dc83e83690422182c0ac80c2818b024c58080c50253024c094412b861e2aaa00fc093003e04a600a8aab061e2c0200fc093003e2c04062c30705e62d0a00fc0190252455c3c3863701e2011408480c5060e09440218af1020a007a062c3071349007e8ab87910e0a1e3c38987870d92001c1cc861f060e070c4798d0710722bc4190881b06fe0694062828d003d04a600380f10246320c3c18044824716f41798b4882231e0c13b40f18342048c17e8ad301e2301c58440f182460bf40788b01034204445694123834203c44db89d9180e277c088c2f3002903c60d0809301e20bf44db811113bd03c656981111611039617d822681672c942e68b22807702cc04685c7087e00ec5fa84f11865032e0038e928183337c3828156803f13b400f40ab801a001c3e7409f801a) (ReplayFast.packedGroup 6 0x236306888280b30bc4221404b8a12040a002c005013e0d8400a84cd00860164183804a80b30f9c002402d811a00b471e82471c8900b607f824c800b027c0168003000a3714073865300b2134c00b8007006e0c2c04d4059813e00b400180051b8a039c3298017000e012c185803e805b006c02c81ff005a02f42698098805b00b404f80e70ca603a408885c70036131c32b85cd01e2399421f85e10ee9044602584d3006d03c600d802d0b9a027c073865301d214cc32b80ab01e20efc2d587eb21220d543ba8e65006d03c604f8b0301cd016601680e70ca6027c2e68cf91dae1d5c3ba85db00b2134c02580e90179016604c80e9006d00b601684d3017d001604f811f01ce170c02c836b087e001202cc59f01c20cf402c8fb6813f01143c1800d000e03c4185809109a200fa046cf2d1c6a092c79a407d85f2015200dc08d00360c1c04f4003800601f2059c003016501ae001806a80ab000c02a410d80060b32085c0030471042600181f28207000c19840fd80060e2207cc003066503c60018d8c81cf000c09340e580060542010c0030041038e001837881c3000c23040d580063eba067c00314c5031e0018374818b000c56f40c3800627a205fc00313e502f6001898a813f000c5b3409d80062a2a04dc003154d02660018a428127000c5ec409180062af2046c003164502160018a1c8107000c5924079800629e2037c00315f9019e001885280b7000c504405180062b32025c0031385010e00189b0807f000c4ce403b80062752016c0031761006e17980030d7d00661048cc08023004452f829914510046148829316c1003e503829913ed002e05380d48007024c0014005832e135427b8fbd0a4a31540c240038122004401680031352003c001800b190600b4001801109a60012005c0110015003e0018a60801728ec5d090ab174500164f58985215627b2001c02d0022185c8ab8787000627ac5ed80051742134c03c83c51629001600c87830bbd000e0168003013e455c3c287a50f0e137c3c1843f000a002c3298ae309ee18d47de845708d21ea2005c61f002200542e7800b0022185c6f5806d09d231541c5400b802227b41fc8ba2800b171c0028677083a03f40748ffb001d000e01680110006002c037802d0006002c008863713da00ec00d8085002900ee001802d0022016c005d1570f0a1e94008800b002a1c3427585cd13da1a344b8400b8022002c2e88ac0801700442ef91570f0a1e943c686890f0e424430f86171f2637ac15e85b71c9e061c27484ef0536109c03687830b9a16dc122800b077e30fc2d582ef03de210401f400b8b8e13641fa877d097e022c2ee8560800700445e688db0ebe455c3c287a51bd60af41478011114a1e343448e4f0536002c3938401000610d2016c02d002200ec58b82f30022106a01dc01100862c5401680670075010e016803b00ce0bcc008830f157d00ee00886370076010c02580510526293c52c830f00de08c2028c01117b6296c187805080970c3c008804b17b6296c028cac101ca1bb4022404b80220af41798abe8087004401d804305e60c3c55f82bd1581010e145810a807741ac0088a1522ae1e2453080110c2e00ec0228b1501361b4201dc011162e19dc0ec80110a322c52016c0110076105c0088043057a00b45ac40438022010a01dc0110076010e0168b5a8077004401d802d860e00b201dc06716b100b60088b15162e0c4456b401b892e18fc3c787130f0e1cec397816c8023046400d809f002200cc3c182b70b8e0b1c374808d18e5006e08c804b013e1e0c15b801122ae1e1c84887570b8e151400d85b90a6617e41a885b1058e1774639808b006a03b401d804322f600b2021c2b7058e03b42e38c7305e603ac3cd827f005b025c016403b856e0b1c07685c70b7214cc2d887830bba31cc1798545077e300411780eb0f3613c413f8cd9005b423c3eb401b8c6e004408c91570f0e1d5c04f804b00761e0c2e38617005a006c20e8c2b0086195c0418ebb00a1020e4d68307137d010e61587890f0e151436881090086212a00dc09f005a10fc26f80110f0618dc08c91570f0e1d5c025803b0bba020c04580350b8e006c1f79051206e330a00dc01b013d00b631b8011013e04648ab87870eae012c01d8011013e1e0c31b802d010b1d141798678805b01148ab878f0e2600b43c340838022027c3c186370232455c3c38757009600ec2ee85c718e500b61798c2b0d1e04240168bd5018e02fa028c14515f100ee1cc82b70b8e09142a2816b09ce02344e28e6705ca0144281843f20622ee41a8803b0ca61d140af83cd006a099c0738025069a46648bd81f9032602f421485550d361664041854b075a210a041c205046640fc042869d0de610d4201808280a30b9404680e718660cd43298099012e34bc7f2404b8fce0042016caf913a225445d6401b8036045c0f5401184fa00b402591570f0e1e343ab868900221e5c8448043860e2c82008d1570f221c143c686890dc61e1c3ab802d01f2140c04f83990096030c31b8307008600448448b2080233fac14a85d70baa071421a830d0021012e01680f900960054207803722ae1e1c31b80c3100613dc3ab8545013e12cc5718465067a16645b6404b8186151404880c4805b030c2a28617013e00b428191570f0e1e0c02280ca805b)))) (q (q (ReplayFast.packedGroup 6 0x5c44740919dc6000a047c6c10005022e81a8002810b192400140838c8e000a03ec673000501e6322800280eb18b400140738c56000a038c01716bd01be00b8a86806f005c01b406d802e2d32035c01703bd01a600b8b5080cf005c5b24065802e2d8202ec58f0005016e2c9800280ab005c544404b802e0a9a020c017144900c600b8b528013005c0204007802e001c009804b001201546f980170a060114009805500b6071c09a8101006e02640e0803102aa1cbc07f874b0a2213a407380691d8d016e02a81010a06011428a874b0e9a1cbc35d81470063005c00185a90202004c08d806308d6111c31683f7187200c2025c007009601546f98f99044a3d1a025c04b00ab005c00980b48097005c00985030096323c02a811b1e2a005c00980090a0607040aa819101fe026409d8df280ab005c06c80748097004c00b8e8f1be604c47634007800e012c00b8003002600c40cf868b1e8e1b7c3ea8f9880633d1c7b582211be5001e00b8013000e002409c8003002e36642d4804b0026067c127867d14e207fc7fc90c8800f012c02a805b0026001c0018017001a03dc31685a90242116c30a8031005e19f40cf868b0a85001e00b80131cbe001c6b0405b802e000c00981e71d4a35840cf822504421a2c75a86df1d5d015600b801300aa016c07687990a4a067a02dc01700263a646b081410011015600b801300aa35246c3813d0011015602a80578026014202ac141027e39b2028c0170011012e00b80130012005c0318df3026e046a023c799090a1e8c0294043826e011c0ea4041866e458201fc0631a9500ee00b811a806b000c00b862d0ce603c40738119036100a64018e8a8047018c6a74021803e041a00dc003043621443078cf480330544047814300ad00360018c070019005e6038002801b0034009c3c90005003600980170026013408d800d033e049c6e9401780c60022009c00d033e004c026811b015e000c2c983b11c85004e3278002801b1fa400140018012046c0aa90c9020a0002003c13f001100160ef8c57034e0cec0204003809a001c1798021003617340018021000a005c187805b01360bec0644003802e021401080050036092400185cd00261ddc3908007001a371408188e50075004e00b808500420a4c00985ee800b001c022800d1dfe001200bc0070b8e005c30d8c050a120bcc08180e504c20cf400c809a802f005c1df80290bba008c013803f008601c401a80310226027a01ac03503d604440394043800e00a42ee85c7203100fe2e384048047005c1df80070046025c07440238036005c1df8007005217742e3800d18fa31cc04580230c220cbc21e4023800e0bcc01080290b8e0b1c02a811701e603b4011803f00060b1418780651cb900fe003800d0a12138c0818603227a08240ae4023807e01e404885170135005e0108029000a001c00980230036173400b82fd0da620ac38480030e82012a00bc0210036001c00b802700520034073804309d200545f68aeb02060a5c01d40438042173400380131ae6040c28480030a661da4313803b85e601e2011c0290086001c18782f3007d005e0148005000e004c011803b0086014400b8003003601ac299882b05e21cfa028c02101860ab400d4023804200a400280070026014400b8003003614cc2e6882b1e1e0bf43b5876f212201bc033871f0e1e1dd43f58cf913c217bc39f82f506a60d5c0fe840101a20a3c0a5814d00450146002801300a2075403784eb05fa40140ab405180a20bf403e405180261b5c0858739029e054a014c02100ba006a00bc00d002e371407084088043001c1798020800f020c00d80510052035430d80130b9a001407c80c500da1b4c1878775013a001c2f787090516038c2e382d900060f8408180f501d5014606a801b0c361734014800501f201b43ba80131cc900a604980830052004c003801b0152040c070833d00ba038c15380fd19ce01441df87b680bb02c402e80028153006c0038dc50006017400d80ad0211024e04180290026001c0628299003602cc2f787752122024c6e280031dd6017404240938036040c6a683bf012e0144001805d01f901462e1869103c5004e06380a9010602a4086800d1b8a040c067801301d20bcc2ee80cd01260cf4070821900a20152054c5b70035027e0b0811c80ef19b42c985a5015602e42d4407381de0472034c72b0029014617980bf00a207041048f051e5236d419183ae80af3bb47f184af1fb501361f38057009a00a2016ce371a4a051401640578f0601a4026862d18d2015c2278073067e02dc3b9407380d2047c42286670b3640d2034c04d0c5a31a402b844f07ee081c1ca8069108a199c331864d206a0b043ac4069809a18b46348057072a113c1fb810f022a047c2399065171201cc03b80a9191e123404f905b00d21fa205bc0b70392400a0abc2f5096a053c01d407d80fa09420a9c251096201ba085c4cb1a35020e085808282a337fc3378d7681570e840554145874a02aa0a1c3a90155018e03180aa826f1274055412b885a02aa094c39d0155049e24a80aa824b12a42804123895241fa00ac4c1002904762628014823313dc00a411388ba0052088c45f002903fe26d801481e3135400a40e788ae005205ecc4b0a5d01d6652807480ff040403f409f9926140204cc4cb07fd) (ReplayFast.packedGroup 6 0x54047400f826e003a00ac0d3000900462cd8004801f018c6e380a91bf9001e018802a800b015c0028007020a004c08080b5013a003c05b807f0009003e333808a8007000400182c6800f0134009803a800b0044009800f00ea0014077804d00c6008c189800b002e3782002c04d001e01d404e8045003a004c01780110076030c0578021025602c4003835f0009003e04e804d003e00dc0148499002600bc008800f016200540578013071e18747fe8e53041e006200ac57109d213ac01380e70029003e009901b0b8a0984057800f007900a600980c2803f004c061804d002600ec24c81c7002600bc045866707d600d4073801509d2178c3a487a5061633f4539401d809a010c03e80848023004c015809d009a012c0168033003a00dc00f80f30932013407980c5006e01140098e910022111c073856d08d6026439685eb00b203a2008c3f700220cf400d8fe6803f013401b801f005201b200fc04d006e007c020802989323e7200fc1ff1e7500760268045002600cc014801f007202541858775003a013a01cc0131fed007e30d80d9003e0c2c500401f809a01142df82ff0616007c6e14029809a0114009803303aa071c01c8029147500e602681d5038e011405f80c0806b00041f58e6f01ce0fda016c04b002600b2019c02f0026012c070802d809a0274021802d00630a4c056402f802600ae0b4802a805b018c6e3401580ea072c00a401f838e2ad200ec01d0b9a01bc1838a74803b1a7c02a401b8ba6006c2ec80131591006e185800f8bb2174c0334005813a33a4245821900090036028803b0932030a005c05f0019000e167800c8003003c02d80010c16183400182af012d0006006804d0036003c02d805d01060074009806b017200240598207006a137c37a85230366033c05d82df008e002c29b823d00e602041f8871b00010076006804d001e016c02e801d0026020c536804b00e6017c11b80ab01f615dc2b7839505120744016401d8026003c02d801b00a60e4c1ca856902c609bc00e801f031602240f5401f801a139c0ca83f1058202f463b401d8036014c03981af01ca0fc4214807a80370134007805b0036104c684801d00260184067401d801e016c02e801f003a0034007805b18d60f0400d86b30ad20174039801304de28e4017834500be42cc1f28e6704820002017cdbf1d663e2c09c8050803b006c066800d001e016c6358577019204dc38e401b801e016c359807300260a02001c05b0cda000c2d181290b49003e0078073010a01f4332806b01aa006c0c582668037004c039808500fa03ac04985e5011a0b1a007c04d001e00dc039808500fa006c075882d002602b400e802b81da015200ec2931f3a1264028400f80e6021403e801d002601140de800f00520c2c4fd402985fe00a41858a9e801f01cc042807d002601140de800f05fe02b2007c073010a00740158a610c36370c185800e8057186c148832101961c0200ec665013d006e039808500fa004c02281bd03aa186c00e80a10616006a00ec073010a01f4022801d03aa01040508073010a01f401885bf0c361b4438f80e100da07fc67c806880372aec4ff85bf1ca1006600c8073010a197c895801a803b004c0398085009601f433280eb003a036c7ce401d809603240218f0700c608548008d9b01b207fc0564019a256161a005c0390032029410d80a700660e5c00580a3005e00ac00e800d087a01e4041812d1c4a123c0d180a501ba035c41d823e807300642cd402d818600ec093871c80330ae401c85c7014a08fc00c809b005600bc00e84b9001609e40fd8577005a037c1f68052805b035c01680ac8073004c024803900320134240860b00160034041802f003a402408b812f00a100e600c805d01ea014c06e80d704ce014c06b80dd005600bc00e84b9014e02940568039005b37dc0164049805600bc00e84b900e6029c0198234803300ac017801d097201cc042865f210601cc015802f003a12e400c81f104b5006605380a300e6021403e80e7024a0134332808701c6199c0528033003a400485980770102012400c40e3814609ca043c00b00e600bc04380a30246039a043c0850cce021a005c0a7014a179400540db81c6049c01d400b809a002c0eb85dc8017002c01980a701ee036c1cb857700ba0134859802b005e007425c80a5087a01ac0fd842f047d034e041800c801700cc05380f7009a411c1cb80d301b6002c051802f0056007404588770cca400483c84832166039c0918c77003103de06d80f7009a0c7c02940f781ee00bc03a848f0026048207bc0a701b6014c02690b30a9e034c01981d72062020401a40f5809a42ca00fc013002f00ec00f80b0800f01340034001802e0002079c0171cc1001600b800480ef005c33f400380ee000a007c017001d004600b801081e3005c8a440ef84ba000a076c01717d103ae00b8ca481d3005c1d540e5802e0612071c24f0005038633e800281b3005c20b40d5802e04ca068c01709e1033e2508002819b005c27f40c9802e13ca063c0172331009600b8024818b005c21c40c3802e067a050c017014102fe00b8c508173005c34940b7802e064205ac01702a902ce00b83368163005c53840af802e2a12056c017219102ae0c780028153005c810409fa04e000a04ecf5b0005026e00b8cbe8127)) (q (ReplayFast.packedGroup 3 0x37a400580191bfa157c03285cd00e1003e000801300323d8400740118002004c3368019002208647b084830291004600080190cda1c7402580d1018e02a400a80cf0bce0522007cdfd003602ba005c0130002006401580af0532371c054801b1bf900160708001802600bc002801d00a2000402e800b015e0a6400d800e80030004008400b800a017400980af005e0144031801d026e0cf407885cb1bf90006002801300a2007409b866d00c601d4000805d040e005c6ef800b004200fc08280b48047004c057400d809a0032005c04d0015005e0268016804301340bc4015802a40a200fc04d06b50076026803a8033) (q (ReplayFast.packedGroup 2 0x1d5c39082b318b5001e111822504d9001600280130161000e001850300260034005400380520004001809100960094004400380020064007800307a2001400980b1019e001c05681ff1b21000e00280130406086400180af0162007c114818b04be02b2007c0910001002e0008019067a00040078daf0022) (ReplayFast.packedGroup 0 0x200640118003000a00bc312801b0b7a001c44f87750eee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33494 : (runProg 6 (evenMask 217) (s33494,get4 s33494 0) p33494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h68 h76 h82 h84 h90 h93 h94 h102 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4235,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z880 20),Z5216,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u7 Z1986 7),(R (R Z5992 u28 28) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),(R (R Z6883 u52 52) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4495,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1165 71),Z5436,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2230 107),Z6284,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3325,(R (R Z7133 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z440,(R Z4777 u76 76),Z440,Z440⟩,⟨(R u62 Z1516 62),(R Z5560 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2451 u127 127),Z6652,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3615,(R Z7419 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z678,Z4927,Z678,Z678⟩,⟨(R Z1787 u43 43),(R Z5695 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2659,(R (R Z6783 u28 28) u68 68),Z2659,Z2659⟩,⟨Z3839,(R (R Z7683 u52 52) u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z973 20),Z5237,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2022 71),Z6060,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4636 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5468,Z1210,Z1210⟩,⟨Z2259,(R Z6360 u82 82),Z2259,Z2259⟩,⟨Z3384,(R Z7203 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4816 u76 76) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5581 u93 93) u117 117) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2500,(R Z6715 u68 68),Z2500,Z2500⟩,⟨Z3663,(R Z7494 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R Z4967 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,(R Z5775 u117 117),Z1823,Z1823⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6805 u68 68) u82 82),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3878,(R Z7732 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4397 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5274 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z2071 102),Z6140,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3102,(R Z6980 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z336 7),(R Z4682 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1317 90),(R Z5496 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,Z6445,Z2344,Z2344⟩,⟨Z3441,Z7273,Z3441,Z3441⟩⟩,⟨⟨Z564,(R Z4836 u76 76),Z564,Z564⟩,⟨(R u65 Z1692 65),Z5625,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6737 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3739,(R Z7547 u82 82),Z3739,Z3739⟩⟩,⟨⟨Z771,(R Z4988 u120 120),Z771,Z771⟩,⟨Z1885,(R Z5828 u117 117),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R Z6832 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z3993 u76 76) u93 93),(R Z7804 u108 108),(R (R Z3993 u76 76) u93 93),(R (R Z3993 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4446,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5307 u117 117) u120 120),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z7049 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R (R Z4737 u76 76) u93 93),Z387,Z387⟩,⟨(R Z1392 u95 95),(R Z5522 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2390 126),(R Z6520 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3510,Z7346,Z3510,Z3510⟩⟩,⟨⟨(R Z646 u93 93),(R Z4881 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1741,(R Z5644 u120 120),Z1741,Z1741⟩,⟨Z2633,(R Z6759 u68 68),Z2633,Z2633⟩,⟨Z3786,Z7605,Z3786,Z3786⟩⟩,⟨⟨Z808,Z5036,Z808,Z808⟩,⟨(R u102 Z1961 102),(R (R Z5863 u117 117) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6861 u52 52) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4064,(R (R Z7844 u52 52) u108 108),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4315 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),Z5220,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),(R Z6012 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z6887 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4561,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1177 u95 95),(R Z5440 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6300,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3335,Z7153,Z3335,Z3335⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4799 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u31 Z1558 31),(R Z5564 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2461,(R Z6668 u52 52),Z2461,Z2461⟩,⟨Z3632,(R Z7440 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z687,(R Z4934 u120 120),Z687,Z687⟩,⟨(R u107 Z1793 107),(R (R Z5702 u117 117) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2663,(R (R Z6789 u68 68) u108 108),Z2663,Z2663⟩,⟨Z3860,Z7705,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4358 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5242,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2035,Z6084,Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4652,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5481,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,(R Z6384 u82 82),Z2295,Z2295⟩,⟨Z3390,(R (R Z7213 u52 52) u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4821 u76 76) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1652,Z5591,Z1652,Z1652⟩,⟨Z2504,(R Z6719 u68 68),Z2504,Z2504⟩,⟨Z3690,(R Z7500 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4973 u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1831,(R Z5780 u120 120),Z1831,Z1831⟩,⟨Z2738,(R Z6810 u68 68),Z2738,Z2738⟩,⟨Z3882,(R Z7749 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4407 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R Z5288 u117 117),Z1078,Z1078⟩,⟨(R u57 Z2089 57),Z6160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6990 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4698 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5503 u117 117) u120 120),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z6464,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,(R (R Z7288 u52 52) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R Z4845 u76 76) u117 117),Z599,Z599⟩,⟨(R u65 Z1700 65),(R Z5629 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u52 52),(R Z6743 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3758,(R (R (R Z7562 u52 52) u82 82) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z779,Z4995,Z779,Z779⟩,⟨(R Z1895 u38 38),(R Z5835 u120 120),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2825,(R (R Z6837 u52 52) u68 68),Z2825,Z2825⟩,⟨(R Z3997 u76 76),(R Z7812 u108 108),(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5419 u93 93),Z1129,Z1129⟩,⟨Z2157,Z6236,Z2157,Z2157⟩,⟨(R u126 Z3207 126),Z7070,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4743 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1427,(R Z5527 u93 93),Z1427,Z1427⟩,⟨Z2401,(R Z6560 u28 28),Z2401,Z2401⟩,⟨Z3521,(R Z7375 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4886 u76 76) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u102 Z1749 102),(R Z5650 u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2642,(R (R Z6765 u68 68) u82 82),Z2642,Z2642⟩,⟨Z3803,Z7615,Z3803,Z3803⟩⟩,⟨⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1966 102),(R Z5874 u68 68),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6865 u68 68) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R Z5227 u93 93),Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z6028 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4568,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1193 20),Z5447,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6324,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3355,(R (R Z7168 u52 52) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z483 90),(R Z4805 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5569 u93 93) u120 120),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2475 u64 64),(R Z6684 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3644,(R Z7466 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R Z701 u94 94),Z4954,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u107 Z1802 107),(R Z5764 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2695,(R (R Z6795 u68 68) u82 82),Z2695,Z2695⟩,⟨Z3864,Z7715,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z5248,Z1027,Z1027⟩,⟨Z2049,Z6104,Z2049,Z2049⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6942 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4658 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5485 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2316 u61 61),Z6408,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,(R Z7223 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z548,(R Z4826 u76 76),Z548,Z548⟩,⟨(R (R Z1656 u94 94) u95 95),Z5596,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u57 Z2509 57),(R Z6724 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R (R Z7510 u52 52) u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z736 71),(R Z4977 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1845,(R Z5786 u120 120),Z1845,Z1845⟩,⟨(R Z2744 u61 61),(R Z6815 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨(R Z3895 u76 76),(R (R Z7761 u28 28) u52 52),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4412 u93 93) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1087,Z5293,Z1087,Z1087⟩,⟨(R u121 Z2115 121),(R Z6180 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7023 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4710 u117 117) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R Z5511 u93 93),Z1370,Z1370⟩,⟨(R u62 Z2364 62),(R Z6480 u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3469,(R Z7308 u82 82),Z3469,Z3469⟩⟩,⟨⟨Z615,(R Z4863 u76 76),Z615,Z615⟩,⟨Z1712,(R Z5634 u117 117),Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R Z6749 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3763,Z7581,Z3763,Z3763⟩⟩,⟨⟨Z788,(R Z5017 u117 117),Z788,Z788⟩,⟨(R Z1923 u117 117),(R Z5843 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2829,(R (R Z6843 u28 28) u68 68),Z2829,Z2829⟩,⟨(R Z4012 u76 76),Z7824,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4463,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5425 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6248,Z2171,Z2171⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7083 u82 82),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4748 u76 76) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 Z1450 31),(R Z5543 u93 93),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u63 Z2415 63),(R Z6616 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3534,(R Z7398 u82 82),Z3534,Z3534⟩⟩,⟨⟨Z657,(R (R Z4891 u76 76) u120 120),Z657,Z657⟩,⟨Z1754,(R Z5668 u117 117),Z1754,Z1754⟩,⟨Z2646,(R Z6771 u68 68),Z2646,Z2646⟩,⟨Z3809,(R (R Z7628 u52 52) u108 108),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z849 65),(R Z5052 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1972 102),(R Z5960 u68 68),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z6872 u52 52) u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5231 u93 93) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z6044,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6896,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4583,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1200 20),Z5452,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2255,Z6340,Z2255,Z2255⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩,⟨⟨Z493,(R (R Z4810 u76 76) u120 120),Z493,Z493⟩,⟨(R u31 Z1574 31),(R Z5575 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2488,(R Z6704 u52 52),Z2488,Z2488⟩,⟨Z3651,(R (R Z7484 u52 52) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z4962 u117 117),Z705,Z705⟩,⟨Z1818,Z5769,Z1818,Z1818⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6801 u68 68) u82 82),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3874,(R Z7723 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4389 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,Z5270,Z1047,Z1047⟩,⟨Z2055,Z6120,Z2055,Z2055⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6957 u52 52) u82 82),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4667,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5490 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2334,Z6432,Z2334,Z2334⟩,⟨Z3430,Z7247,Z3430,Z3430⟩⟩,⟨⟨Z555,(R Z4832 u76 76),Z555,Z555⟩,⟨(R u1 Z1666 1),Z5612,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6732 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,(R (R Z7518 u82 82) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),Z4984,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5821,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u62 Z2777 62),(R (R Z6825 u68 68) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨(R Z3981 u76 76),Z7798,(R Z3981 u76 76),(R Z3981 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1101,(R Z5299 u117 117),Z1101,Z1101⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6196 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3192 62),(R Z7039 u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4716 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1388 u95 95),(R Z5516 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6504,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3501,Z7324,Z3501,Z3501⟩⟩,⟨⟨Z623,(R Z4876 u76 76),Z623,Z623⟩,⟨(R Z1734 u38 38),(R Z5639 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z6753 u68 68),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3778,Z7587,Z3778,Z3778⟩⟩,⟨⟨Z800,Z5030,Z800,Z800⟩,⟨(R u102 Z1955 102),(R Z5850 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2836 63),(R Z6856 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4031 u76 76),(R Z7833 u108 108),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨Z247,Z4486,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5429 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6268,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7102,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4771 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),(R (R Z5547 u93 93) u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2432 107),Z6636,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3596,(R (R Z7407 u82 82) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z674,Z4922,Z674,Z674⟩,⟨Z1758,Z5685,Z1758,Z1758⟩,⟨Z2651,(R (R Z6779 u68 68) u82 82),Z2651,Z2651⟩,⟨Z3829,(R Z7639 u108 108),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),Z5210,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1976 102),(R (R Z5976 u68 68) u82 82),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u57 Z2945 57),(R (R Z6878 u68 68) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5217,Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z6000 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4498 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1167 71),Z5437,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2232 107),(R Z6288 u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,Z7145,Z3326,Z3326⟩⟩,⟨⟨Z444,(R (R Z4780 u76 76) u117 117),Z444,Z444⟩,⟨(R u62 Z1520 62),(R Z5561 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6656,Z2454,Z2454⟩,⟨Z3616,(R Z7421 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z679,Z4929,Z679,Z679⟩,⟨Z1788,Z5696,Z1788,Z1788⟩,⟨Z2660,(R Z6785 u68 68),Z2660,Z2660⟩,⟨Z3854,(R (R Z7693 u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4354 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),Z5239,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2023 71),Z6072,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6913 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4643,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5469 u117 117),Z1222,Z1222⟩,⟨Z2260,(R (R Z6364 u28 28) u82 82),Z2260,Z2260⟩,⟨Z3385,(R Z7204 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4818 u76 76) u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1649,(R (R Z5582 u93 93) u117 117),Z1649,Z1649⟩,⟨(R Z2501 u108 108),(R Z6716 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3665,(R Z7496 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R Z4969 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,(R Z5776 u120 120),Z1825,Z1825⟩,⟨Z2723,(R Z6806 u68 68),Z2723,Z2723⟩,⟨Z3879,(R Z7741 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4403 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5275,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2074,Z6144,Z2074,Z2074⟩,⟨Z3104,(R Z6982 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z337 7),(R Z4683 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5497,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨Z3443,(R Z7274 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z569 u28 28),(R Z4839 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1694 65),Z5626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R Z6740 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3752,(R (R Z7548 u82 82) u108 108),Z3752,Z3752⟩⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨Z1888,(R Z5829 u120 120),Z1888,Z1888⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6833 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7806 u52 52),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4450,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1126 u94 94),(R Z5308 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2141,(R Z6220 u108 108),Z2141,Z2141⟩,⟨(R u126 Z3198 126),Z7056,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4738 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u95 95),(R Z5524 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6524,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3512,(R Z7355 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z647,(R Z4883 u76 76),Z647,Z647⟩,⟨(R u102 Z1743 102),Z5645,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2634 u52 52),(R (R Z6760 u68 68) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3787,(R Z7608 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R Z809 u76 76),Z5037,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1962 102),(R Z5864 u117 117),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6862 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4068 u93 93),(R Z7846 u52 52),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4316 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z5222 u93 93),Z943,Z943⟩,⟨(R u7 Z1995 7),(R (R Z6016 u68 68) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),Z6888,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4562,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨(R (R u107 Z2237 107) u108 108),Z6304,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3337,(R Z7154 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z462,(R Z4800 u76 76),Z462,Z462⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5566 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2463,Z6672,Z2463,Z2463⟩,⟨Z3633,(R (R Z7449 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z689,Z4935,Z689,Z689⟩,⟨Z1794,(R Z5703 u117 117),Z1794,Z1794⟩,⟨Z2664,(R (R Z6791 u52 52) u68 68),Z2664,Z2664⟩,⟨Z3861,(R Z7708 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4360 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5243 u117 117),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z2036,(R Z6088 u108 108),Z2036,Z2036⟩,⟨(R u121 Z3046 121),Z6925,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4654,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5482,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2297,(R Z6392 u82 82),Z2297,Z2297⟩,⟨Z3412,Z7216,Z3412,Z3412⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5592,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2505 u108 108),(R Z6720 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3696,(R Z7501 u82 82),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z723 7),(R Z4974 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,⟨(R Z2740 u61 61),(R Z6811 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3883,(R (R Z7750 u28 28) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4408 u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5289 u120 120),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z6168,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3119 u122 122),Z7009,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4699 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5504 u117 117),Z1341,Z1341⟩,⟨(R u62 Z2354 62),Z6468,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩,⟨⟨Z603,(R Z4847 u76 76),Z603,Z603⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u52 52),(R (R Z6744 u68 68) u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3759,(R (R Z7566 u52 52) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z780,Z4996,Z780,Z780⟩,⟨Z1897,(R Z5839 u117 117),Z1897,Z1897⟩,⟨Z2826,(R Z6838 u68 68),Z2826,Z2826⟩,⟨(R Z4002 u76 76),(R (R Z7813 u52 52) u108 108),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4458 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5421 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,(R Z6240 u82 82),Z2159,Z2159⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7075,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4745 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1433 90),(R (R Z5528 u93 93) u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 Z2404 63),(R Z6568 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R Z7379 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z652,(R Z4887 u76 76),Z652,Z652⟩,⟨(R u102 Z1750 102),Z5664,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2643,(R Z6766 u68 68),Z2643,Z2643⟩,⟨Z3805,(R Z7623 u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1968 102),Z5930,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2888,(R Z6866 u68 68),Z2888,Z2888⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4330,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z961,(R Z5228 u93 93),Z961,Z961⟩,⟨(R u71 Z2010 71),Z6032,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4571,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1195 20),Z5448,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 Z2241 107),Z6328,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3359,Z7176,Z3359,Z3359⟩⟩,⟨⟨(R u90 Z485 90),(R Z4806 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5570 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2477 u64 64),Z6688,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3645,(R Z7470 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z702 u94 94),Z4956,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u107 Z1805 107),(R Z5765 u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2700,(R (R Z6798 u68 68) u82 82),Z2700,Z2700⟩,⟨Z3866,(R Z7716 u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4371 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5252,Z1032,Z1032⟩,⟨Z2050,Z6108,Z2050,Z2050⟩,⟨(R u121 Z3059 121),(R Z6947 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4659 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),Z5486,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2318 u61 61),Z6420,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,Z7240,Z3425,Z3425⟩⟩,⟨⟨Z550,(R Z4828 u76 76),Z550,Z550⟩,⟨(R Z1658 u94 94),Z5609,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2512 57),(R (R Z6727 u68 68) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,(R (R Z7512 u28 28) u82 82),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z740 71),Z4979,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1847,Z5817,Z1847,Z1847⟩,⟨(R Z2745 u61 61),(R (R Z6816 u52 52) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3914,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5294 u117 117),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7027 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4711 u117 117) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,(R Z5513 u93 93),Z1375,Z1375⟩,⟨(R u62 Z2367 62),Z6484,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,(R Z7309 u82 82),Z3470,Z3470⟩⟩,⟨⟨Z618,(R (R Z4864 u76 76) u117 117),Z618,Z618⟩,⟨Z1720,(R Z5635 u120 120),Z1720,Z1720⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z6750 u68 68) u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3764,Z7583,Z3764,Z3764⟩⟩,⟨⟨Z794,(R Z5018 u120 120),Z794,Z794⟩,⟨(R u102 Z1951 102),(R Z5844 u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2830 63),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4022 u76 76),(R Z7825 u52 52),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4464,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5426 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2180,Z6252,Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z7084 u82 82),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4749 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 Z1458 31),(R Z5544 u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u63 Z2417 63),Z6620,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3550,(R Z7399 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z661,(R (R Z4894 u76 76) u117 117),Z661,Z661⟩,⟨(R u102 Z1755 102),Z5670,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2647,(R Z6772 u68 68),Z2647,Z2647⟩,⟨Z3823,(R Z7632 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z851 65),(R Z5054 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1973 102),(R Z5964 u68 68),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6874 u68 68) u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5232 u93 93) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6048 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4624,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1201 20),Z5465,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2256,Z6348,Z2256,Z2256⟩,⟨Z3376,(R Z7198 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z496,(R Z4811 u76 76),Z496,Z496⟩,⟨Z1606,(R (R Z5577 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2489,Z6708,Z2489,Z2489⟩,⟨Z3653,(R Z7486 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z707 7),(R Z4963 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,(R Z5770 u117 117),Z1819,Z1819⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z6802 u68 68) u82 82) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3875,(R Z7727 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4390 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨(R u102 Z2058 102),Z6124,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6969 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4668,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5491 u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,(R Z6436 u108 108),Z2336,Z2336⟩,⟨Z3434,(R (R Z7253 u28 28) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z557,(R Z4833 u76 76),Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5613 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z6733 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z7520 u52 52) u82 82),Z3735,Z3735⟩⟩,⟨⟨(R Z754 u95 95),Z4985,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5824 u117 117),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u62 Z2781 62),(R (R Z6827 u52 52) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3984 u76 76),(R Z7799 u108 108),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5300 u120 120),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6204,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3193 62),Z7040,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4722 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1389 u95 95),(R (R Z5517 u93 93) u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2384 126),Z6508,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,Z7325,Z3503,Z3503⟩⟩,⟨⟨Z625,(R Z4877 u76 76),Z625,Z625⟩,⟨(R Z1735 u38 38),(R Z5640 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2613,(R (R Z6754 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3782,(R (R Z7593 u28 28) u108 108),Z3782,Z3782⟩⟩,⟨⟨(R Z805 u76 76),(R Z5032 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u102 Z1956 102),(R (R Z5857 u117 117) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2839 63),(R Z6857 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R (R Z4038 u76 76) u120 120),(R Z7835 u52 52),(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨Z261,Z4487,Z261,Z261⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5431,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R Z2187 u122 122),Z6272,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,Z7104,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R Z4772 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R (R Z5548 u93 93) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2434 107),(R Z6640 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3609,(R (R Z7409 u52 52) u82 82),Z3609,Z3609⟩⟩,⟨⟨Z675,(R Z4923 u93 93),Z675,Z675⟩,⟨Z1762,(R Z5689 u117 117),Z1762,Z1762⟩,⟨Z2655,(R Z6780 u68 68),Z2655,Z2655⟩,⟨Z3830,(R Z7641 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R Z859 u82 82),Z5212,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1977,(R Z5980 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R (R (R Z6879 u52 52) u68 68) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4244 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z922 20),(R Z5218 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1990 7),(R Z6004 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4502 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1171 71),Z5438,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2233 107),Z6292,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,(R Z7148 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z453,(R (R Z4781 u76 76) u120 120),Z453,Z453⟩,⟨(R u31 Z1554 31),(R (R Z5562 u93 93) u117 117),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2456,(R Z6660 u108 108),Z2456,Z2456⟩,⟨Z3619,Z7422,Z3619,Z3619⟩⟩,⟨⟨Z680,Z4931,Z680,Z680⟩,⟨(R Z1790 u43 43),(R Z5698 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2661,(R Z6786 u68 68),Z2661,Z2661⟩,⟨Z3858,(R (R Z7695 u28 28) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4355 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z982 20),Z5240,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6918 u82 82),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4649,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z5470 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,(R Z6376 u82 82),Z2261,Z2261⟩,⟨Z3386,(R Z7210 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4819 u76 76) u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1650,(R (R Z5584 u93 93) u120 120),Z1650,Z1650⟩,⟨(R Z2502 u108 108),(R (R Z6717 u68 68) u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3670,(R (R Z7497 u82 82) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4971 u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨Z2729,(R Z6807 u68 68),Z2729,Z2729⟩,⟨Z3880,(R (R Z7744 u28 28) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4405 u93 93) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5285,Z1076,Z1076⟩,⟨(R Z2081 u120 120),Z6148,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3106,Z6985,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z338 7),Z4687,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5500 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,⟨Z3445,Z7275,Z3445,Z3445⟩⟩,⟨⟨(R Z571 u28 28),(R Z4841 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1695 65),Z5627,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6741 u68 68),Z2560,Z2560⟩,⟨Z3754,(R (R Z7553 u82 82) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z775,Z4992,Z775,Z775⟩,⟨(R Z1893 u38 38),(R (R Z5832 u117 117) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2816 126),(R Z6834 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3995 u76 76) u93 93),(R Z7808 u108 108),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z163,Z4451,Z163,Z163⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5310 u120 120),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2147,Z6224,Z2147,Z2147⟩,⟨(R u126 Z3201 126),Z7061,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4739 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1421 90),(R Z5525 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2393 126),(R Z6528 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,(R (R Z7360 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨(R Z649 u93 93),(R Z4884 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1744 102),(R (R Z5647 u117 117) u120 120),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2635 u52 52),(R (R Z6762 u52 52) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,Z7613,Z3789,Z3789⟩⟩,⟨⟨(R Z810 u76 76),(R Z5038 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1963 102),(R Z5866 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6863 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4074,(R (R Z7849 u52 52) u108 108),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4319,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z954,(R Z5223 u93 93),Z954,Z954⟩,⟨(R u7 Z1996 7),(R Z6020 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z6889,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4563,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u20 Z1187 20),Z5444,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6308,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z472 90),(R Z4801 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5567 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2469,(R Z6676 u108 108),Z2469,Z2469⟩,⟨Z3635,(R (R Z7451 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z691,(R Z4952 u93 93),Z691,Z691⟩,⟨(R u107 Z1796 107),(R Z5705 u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2665,(R (R Z6793 u68 68) u82 82),Z2665,Z2665⟩,⟨Z3862,Z7713,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5244 u120 120),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2047,Z6092,Z2047,Z2047⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6934,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4655,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5483,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2306,(R Z6400 u82 82),Z2306,Z2306⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4823 u76 76) u93 93) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5594 u117 117),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R Z2506 u108 108),(R (R Z6721 u28 28) u68 68),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3707,(R Z7505 u82 82),Z3707,Z3707⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4975 u93 93) u117 117),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1836,(R (R Z5783 u117 117) u120 120),Z1836,Z1836⟩,⟨(R Z2741 u61 61),(R Z6813 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3884,(R (R Z7752 u28 28) u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4409 u93 93) u120 120),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6172,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7012 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4702,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u31 Z1358 31),(R Z5506 u120 120),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2358 62),Z6472,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R Z7297 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z606,(R Z4860 u76 76),Z606,Z606⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R Z6745 u68 68),Z2589,Z2589⟩,⟨Z3760,Z7567,Z3760,Z3760⟩⟩,⟨⟨Z783,Z5000,Z783,Z783⟩,⟨(R u102 Z1899 102),(R Z5840 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2827 63),(R (R Z6840 u28 28) u68 68),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4004 u76 76),(R Z7815 u52 52),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4459 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5423 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,Z6244,Z2160,Z2160⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7077,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4746 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5529 u93 93) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 Z2409 63),Z6604,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3524,(R Z7390 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z4889 u76 76),Z653,Z653⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨Z2644,(R Z6767 u68 68),Z2644,Z2644⟩,⟨Z3806,(R Z7625 u52 52),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z828 1),(R Z5044 u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1969 102),Z5950,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6867 u52 52) u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4332,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5229 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z6036,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6894,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4578 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R Z5450 u117 117),Z1197,Z1197⟩,⟨Z2253,Z6332,Z2253,Z2253⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩,⟨⟨(R u90 Z486 90),(R Z4807 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5573 u93 93) u117 117),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2480 u64 64),(R Z6692 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3647,(R Z7479 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z703 u94 94),Z4958,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u107 Z1808 107),Z5766,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2706,(R (R Z6799 u68 68) u82 82),Z2706,Z2706⟩,⟨Z3868,Z7717,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4382 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5255 u120 120),Z1044,Z1044⟩,⟨(R Z2052 u38 38),Z6112,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6952 u82 82),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4662 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),Z5488,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2319 u61 61),Z6424,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩,⟨⟨Z551,(R Z4830 u76 76),Z551,Z551⟩,⟨Z1659,Z5610,Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R (R Z6729 u52 52) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R Z7515 u82 82),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),Z4981,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1850,(R Z5819 u117 117),Z1850,Z1850⟩,⟨Z2772,(R Z6817 u68 68),Z2772,Z2772⟩,⟨(R Z3963 u120 120),(R (R Z7765 u28 28) u108 108),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,(R Z5295 u120 120),Z1098,Z1098⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3189 62),(R (R Z7032 u52 52) u108 108),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4712 u117 117) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R Z5514 u93 93),Z1376,Z1376⟩,⟨(R u126 Z2377 126),(R Z6488 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,(R Z7312 u82 82),Z3471,Z3471⟩⟩,⟨⟨Z620,(R (R Z4865 u76 76) u120 120),Z620,Z620⟩,⟨Z1726,Z5636,Z1726,Z1726⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6751 u68 68),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3775,(R Z7584 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z798,Z5019,Z798,Z798⟩,⟨(R u102 Z1953 102),(R (R Z5847 u117 117) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2833 63),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4024 u76 76),(R Z7827 u108 108),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6256 u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3303 126),(R Z7090 u82 82),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4769 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 Z1461 31),(R Z5545 u93 93),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2423 u43 43),Z6628,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3589,(R Z7400 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R (R Z4898 u76 76) u117 117) u120 120),Z663,Z663⟩,⟨(R u102 Z1756 102),Z5681,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2648,(R (R Z6775 u68 68) u108 108),Z2648,Z2648⟩,⟨Z3827,(R Z7633 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R Z5208 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1974 102),(R Z5968 u68 68),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u57 Z2939 57),(R (R Z6876 u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4197 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5233 u93 93),Z969,Z969⟩,⟨(R u71 Z2019 71),Z6052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),Z4630,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,Z5466,Z1202,Z1202⟩,⟨Z2257,(R Z6352 u82 82),Z2257,Z2257⟩,⟨Z3380,(R Z7200 u52 52),Z3380,Z3380⟩⟩,⟨⟨Z499,(R (R Z4813 u76 76) u93 93),Z499,Z499⟩,⟨(R u31 Z1608 31),(R (R Z5578 u93 93) u120 120),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2490,(R Z6712 u52 52),Z2490,Z2490⟩,⟨Z3654,(R Z7489 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z5771 u120 120),Z1820,Z1820⟩,⟨(R Z2716 u84 84),(R (R Z6803 u68 68) u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3876,(R (R Z7728 u52 52) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4392 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),Z5272,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,Z6128,Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),Z6975,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4675,Z334,Z334⟩,⟨(R u121 Z1276 121),Z5492,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3437,(R Z7256 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z559,(R (R Z4834 u76 76) u117 117),Z559,Z559⟩,⟨(R u1 Z1674 1),(R Z5614 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),(R (R Z6734 u68 68) u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R (R (R Z7527 u28 28) u82 82) u108 108),Z3737,Z3737⟩⟩,⟨⟨Z758,Z4986,Z758,Z758⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5825 u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u62 Z2783 62),(R (R Z6829 u28 28) u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨(R Z3990 u76 76),Z7800,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4440,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5303 u117 117),Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z6208,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7046,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4723 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1390 u95 95),(R (R Z5518 u93 93) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z7332,Z3505,Z3505⟩⟩,⟨⟨Z629,(R (R Z4879 u76 76) u117 117),Z629,Z629⟩,⟨(R u102 Z1739 102),Z5641,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2629,(R Z6756 u68 68),Z2629,Z2629⟩,⟨Z3783,(R (R Z7595 u28 28) u52 52),Z3783,Z3783⟩⟩,⟨⟨(R Z806 u76 76),(R Z5033 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1957 102),(R Z5858 u117 117),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2842 63),(R Z6858 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4042 u76 76),(R (R Z7838 u52 52) u108 108),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨Z264,Z4488,Z264,Z264⟩,⟨(R u71 Z1158 71),Z5433,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6276,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3321,Z7107,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4774 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R Z5549 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2438 107),Z6644,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3610,Z7412,Z3610,Z3610⟩⟩,⟨⟨Z676,Z4924,Z676,Z676⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨Z2656,(R Z6781 u68 68),Z2656,Z2656⟩,⟨Z3833,(R Z7663 u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u20 Z868 20),Z5214,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1981 7),(R Z5984 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R (R Z6880 u68 68) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z924 20),(R Z5219 u120 120),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1992 7),(R Z6008 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6886,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4506,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1174 71),(R Z5439 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2235 107),(R Z6296 u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3333,(R Z7150 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z455,(R Z4782 u76 76),Z455,Z455⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5563 u93 93) u120 120),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2459,Z6664,Z2459,Z2459⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩,⟨⟨Z683,Z4932,Z683,Z683⟩,⟨(R Z1791 u43 43),(R Z5699 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2662,(R Z6788 u68 68),Z2662,Z2662⟩,⟨Z3859,(R Z7696 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4356 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5241,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6920,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4650,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5471,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2262,(R Z6380 u82 82),Z2262,Z2262⟩,⟨Z3388,(R (R Z7211 u82 82) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4820 u76 76) u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1651,Z5588,Z1651,Z1651⟩,⟨(R Z2503 u108 108),(R Z6718 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,(R (R Z7499 u52 52) u82 82),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),(R Z4972 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z5779 u117 117),Z1829,Z1829⟩,⟨Z2735,(R (R Z6808 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3881,(R (R Z7746 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4406 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5286,Z1077,Z1077⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨Z3115,(R Z6988 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z339 7),(R Z4695 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5501,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2348,(R Z6456 u28 28),Z2348,Z2348⟩,⟨Z3446,(R Z7283 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z572 u28 28),(R Z4842 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1698 65),(R Z5628 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u52 52),(R Z6742 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3756,(R (R Z7557 u82 82) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z777,Z4994,Z777,Z777⟩,⟨(R Z1894 u38 38),(R Z5833 u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6835 u68 68) u108 108),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7810 u52 52),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z194,(R Z4455 u117 117),Z194,Z194⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5418 u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨(R u126 Z3202 126),(R Z7064 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4741 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R Z5526 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6532,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3519,Z7370,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4885 u76 76) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1746,(R Z5648 u117 117),Z1746,Z1746⟩,⟨Z2640,(R Z6764 u68 68),Z2640,Z2640⟩,⟨Z3801,(R Z7614 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z811,(R Z5039 u120 120),Z811,Z811⟩,⟨(R u102 Z1965 102),(R (R Z5869 u117 117) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6864 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4096,(R (R Z7851 u52 52) u108 108),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R Z5225 u93 93),Z956,Z956⟩,⟨(R u7 Z1997 7),(R (R Z6024 u52 52) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,Z4564,Z294,Z294⟩,⟨(R u20 Z1189 20),Z5446,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6320,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3353,(R Z7163 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z476 90),(R Z4803 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5568 u93 93) u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2472,Z6680,Z2472,Z2472⟩,⟨Z3642,(R Z7464 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z699 u94 94),Z4953,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u107 Z1799 107),Z5762,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2694,(R (R Z6794 u68 68) u82 82),Z2694,Z2694⟩,⟨Z3863,(R Z7714 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4363,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5245,Z1023,Z1023⟩,⟨Z2048,Z6100,Z2048,Z2048⟩,⟨(R u121 Z3048 121),Z6939,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4657 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R Z5484 u117 117),Z1235,Z1235⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,⟨Z3422,Z7222,Z3422,Z3422⟩⟩,⟨⟨Z547,(R (R Z4824 u76 76) u93 93),Z547,Z547⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5595 u120 120),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2507,(R Z6723 u68 68),Z2507,Z2507⟩,⟨Z3708,(R (R Z7508 u82 82) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4976 u93 93) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1844 u52 52),(R Z5784 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2743 u61 61),(R (R Z6814 u68 68) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3885,(R (R Z7759 u28 28) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4411 u93 93) u120 120),Z88,Z88⟩,⟨Z1084,Z5292,Z1084,Z1084⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6176,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7018 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4703,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R Z5509 u93 93),Z1369,Z1369⟩,⟨(R u62 Z2360 62),Z6476,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,Z7300,Z3458,Z3458⟩⟩,⟨⟨Z609,(R Z4861 u76 76),Z609,Z609⟩,⟨Z1706,Z5633,Z1706,Z1706⟩,⟨Z2598,(R (R Z6746 u52 52) u68 68),Z2598,Z2598⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z787,Z5015,Z787,Z787⟩,⟨(R u102 Z1902 102),Z5841,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2828,(R (R Z6841 u28 28) u68 68),Z2828,Z2828⟩,⟨(R Z4010 u76 76),(R Z7823 u108 108),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5424 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2162,Z6245,Z2162,Z2162⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7078 u108 108),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4747 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1449 31),(R Z5530 u93 93),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2411 63),Z6608,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3527,(R (R Z7393 u52 52) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z654,(R (R Z4890 u76 76) u117 117),Z654,Z654⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨Z2645,(R Z6768 u68 68),Z2645,Z2645⟩,⟨Z3808,(R Z7627 u108 108),Z3808,Z3808⟩⟩,⟨⟨(R u1 Z830 1),(R Z5047 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u102 Z1971 102),(R Z5956 u68 68),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6870 u68 68) u108 108),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4338,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5230 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),Z6040,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6895,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4582,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z1199 20),(R Z5451 u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2254,(R Z6336 u108 108),Z2254,Z2254⟩,⟨Z3373,(R Z7192 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4809 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z5574 u93 93) u120 120),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2482,(R Z6700 u108 108),Z2482,Z2482⟩,⟨Z3649,(R Z7481 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z704 u94 94),Z4959,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1814,Z5768,Z1814,Z1814⟩,⟨(R Z2713 u120 120),(R (R Z6800 u68 68) u82 82),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3873,(R Z7719 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4384 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5269,Z1046,Z1046⟩,⟨(R Z2053 u38 38),(R Z6116 u82 82),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3071,(R (R Z6955 u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5489,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2320 u61 61),Z6428,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R Z7244 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z553,(R Z4831 u76 76),Z553,Z553⟩,⟨(R u1 Z1663 1),Z5611,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),(R Z6731 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3715,(R Z7516 u82 82),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),Z4983,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1856,(R Z5820 u120 120),Z1856,Z1856⟩,⟨(R u62 Z2774 62),(R Z6818 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨(R Z3974 u76 76),(R (R Z7768 u28 28) u52 52),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,Z5296,Z1100,Z1100⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6192,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3191 62),Z7038,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4715 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1377,(R Z5515 u93 93),Z1377,Z1377⟩,⟨(R u126 Z2380 126),Z6492,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z7320,Z3472,Z3472⟩⟩,⟨⟨Z621,(R Z4866 u76 76),Z621,Z621⟩,⟨Z1732,Z5638,Z1732,Z1732⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6752 u68 68),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3776,(R Z7586 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z799,Z5029,Z799,Z799⟩,⟨(R u102 Z1954 102),(R Z5848 u117 117),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2834 63),(R (R Z6847 u28 28) u68 68),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R Z4030 u76 76),(R (R Z7828 u52 52) u108 108),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4482,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5428 u93 93) u120 120),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6264,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3306 126),(R Z7092 u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4770 u76 76) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u61 61),(R Z5546 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2428 107),Z6632,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3591,(R Z7404 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z673,(R (R Z4899 u76 76) u117 117),Z673,Z673⟩,⟨(R u102 Z1757 102),(R Z5683 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2649,(R (R Z6777 u52 52) u68 68),Z2649,Z2649⟩,⟨Z3828,Z7636,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z854 65),Z5209,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1975 102),(R Z5972 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z2940 57),(R Z6877 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),Z5235,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2021 71),Z6056,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6899 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4631,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,Z5467,Z1206,Z1206⟩,⟨Z2258,(R Z6356 u82 82),Z2258,Z2258⟩,⟨Z3382,(R Z7202 u82 82),Z3382,Z3382⟩⟩,⟨⟨Z514,(R (R Z4814 u76 76) u93 93),Z514,Z514⟩,⟨(R u31 Z1614 31),(R Z5579 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2495,(R Z6713 u68 68),Z2495,Z2495⟩,⟨Z3661,(R (R Z7491 u28 28) u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4966 u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R (R Z6804 u52 52) u68 68) u82 82),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3877,(R Z7729 u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4396 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5273 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u102 Z2067 102),(R Z6132 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6978 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4679 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z5495 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,(R Z6444 u52 52),Z2342,Z2342⟩,⟨Z3439,(R Z7268 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z561,(R (R Z4835 u76 76) u120 120),Z561,Z561⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6735 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3738,(R (R (R Z7529 u28 28) u52 52) u82 82),Z3738,Z3738⟩⟩,⟨⟨Z770,(R Z4987 u117 117),Z770,Z770⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u62 Z2787 62),(R Z6831 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨(R Z3992 u76 76),(R Z7801 u52 52),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4442,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5304 u120 120),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),Z7048,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4736 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1391,(R Z5519 u93 93),Z1391,Z1391⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6516,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3509,(R Z7333 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z632,(R (R Z4880 u76 76) u120 120),Z632,Z632⟩,⟨Z1740,(R Z5643 u117 117),Z1740,Z1740⟩,⟨Z2632,(R Z6757 u68 68),Z2632,Z2632⟩,⟨Z3784,(R Z7596 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R Z807 u76 76),Z5034,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1960 102),(R Z5860 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6859 u68 68) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4043 u76 76),(R Z7843 u108 108),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨Z268,Z4490,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5435,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2226 107),(R Z6280 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3322,(R Z7124 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z436,(R Z4776 u76 76),Z436,Z436⟩,⟨(R u62 Z1515 62),(R Z5559 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2440 107),(R Z6648 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3613,Z7416,Z3613,Z3613⟩⟩,⟨⟨Z677,Z4925,Z677,Z677⟩,⟨Z1771,(R Z5694 u117 117),Z1771,Z1771⟩,⟨Z2658,(R Z6782 u68 68),Z2658,Z2658⟩,⟨Z3835,(R Z7674 u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u20 Z877 20),Z5215,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1984 7),(R Z5988 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6881 u52 52) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4206⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33494 ok33494)
