import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s43912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 6494001601647080685604) (lf 90117)) (node (lf 3422904355) (lf 136353804124246) (lf 3422904355) (lf 3422904355)) (node (lf 1581216) (lf 9150539922645040398388) (lf 1581216) (lf 1581216)) (node (lf 16577847495) (lf 1130514567211335702) (lf 16577847495) (lf 16577847495))) (node (node (lf 92368641532036) (lf 14362402902) (lf 8560262136579375169606) (lf 92368641532036)) (node (lf 7046766629) (lf 963875883843239964) (lf 7046766629) (lf 7046766629)) (node (lf 99740291179273090748661770) (lf 1008911882130292794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 138000520953904) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 102263641817146) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 105564391292968) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 8781397851398063046664) (lf 3195139) (lf 3195139))) (node (node (lf 837755303000948874) (lf 123156845821996) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4094074917) (lf 9150503889449974857772) (lf 4094074917) (lf 4094074917)) (node (lf 1558297154224275482) (lf 1130488177992351752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 6125012668180596998164) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 3482023) (lf 8560054953404329705510) (lf 1138823)) (node (lf 55528088969221) (lf 6346436651858344083484) (lf 55528088969221) (lf 55528088969221)) (node (lf 14161633475) (lf 1080962874132430900) (lf 14161633475) (lf 14161633475)) (node (lf 7047258153) (lf 1130525562596212762) (lf 7047258153) (lf 7047258153))) (node (node (lf 112711552966797) (lf 105563585478663) (lf 112711552966797) (lf 112711552966797)) (node (lf 792726454291169416) (lf 9150548916650155622428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738507) (lf 102261695742010) (lf 14832738507) (lf 14832738507)) (node (lf 1859763) (lf 138003608223806) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 1008923973604081750) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 92365688356904) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 1080980466318524500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 8560199052099731406856) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 136351522422836) (lf 121506840682645) (lf 121506840682645)) (node (lf 34638307581975) (lf 1008900881242652716) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087639) (lf 1130534357481406472) (lf 6376087639) (lf 6376087639)) (node (lf 3522875) (lf 6051225692985136201750) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 7453277332776530870314) (lf 1409392645)) (node (lf 810742502000967812) (lf 774704904525938716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 112163408068740) (lf 1116998272918945846) (lf 112163408068740) (lf 112163408068740)) (node (lf 1630361895557480490) (lf 1130494776941264932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 837764092583575559) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 6641602578033813061672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 116561118314580) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1130525565817438282) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 106114751733905) (lf 810742497637990444) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976533143) (lf 123152416637018) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 7969660049559096819724) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 12483067962) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 819754095341912116) (lf 34638710399019) (lf 34638710399019)) (node (lf 193520556769312) (lf 1130514566540247052) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424585) (lf 7453250300183650320406) (lf 3424585) (lf 3424585)))) (node (node (node (lf 188423) (lf 11275395112) (lf 972885277557686334) (lf 188423)) (node (lf 6715398561535624495238) (lf 819740900128636956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047012361) (lf 100062672404534) (lf 7047012361) (lf 7047012361)) (node (lf 1657386792662138928) (lf 1130514568285077542) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731789) (lf 98963160465419) (lf 2214731789) (lf 2214731789)) (node (lf 11068316684945203691532) (lf 810740297943646248) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16175079629) (lf 12885770340) (lf 16175079629) (lf 16175079629)) (node (lf 2056379) (lf 6124994647185017716744) (lf 2056379) (lf 2056379))) (node (node (lf 32437673631771) (lf 116559507521576) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 837764095804915756) (lf 3959840803) (lf 3959840803)) (node (lf 8120901717) (lf 136347495776356) (lf 8120901717) (lf 8120901717)) (node (lf 3309861) (lf 8560027917512914272268) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454623) (lf 13691027532) (lf 123708011454623) (lf 123708011454623)) (node (lf 1126002723126591642) (lf 105565196681268) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 1130512368053829652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408215) (lf 8191102050933888303130) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 8560036937906308562980) (lf 155659)) (node (lf 12013838499) (lf 16107044954) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 8855401024664405458996) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787955398) (lf 1130491477735243802) (lf 1108016365787955398) (lf 1108016365787955398))) (node (node (lf 614411) (lf 15033491552) (lf 614411) (lf 614411)) (node (lf 57727649128457) (lf 105563586117660) (lf 57727649128457) (lf 57727649128457)) (node (lf 927853687049044106) (lf 1116998273187381306) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 1103500667773452336) (lf 2056437) (lf 2056437))) (node (node (lf 5570256915) (lf 102263910383674) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 1080969474960392232) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1008922871206723668) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 8560081958509419560968) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 136350985551916) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025196665124454420) (lf 954857686116761644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 6272613642368306118676) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3424627) (lf 909818389160509478) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 7822176177757792567324) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778560579) (lf 9150666023434607001652) (lf 6778560579) (lf 6778560579)) (node (lf 13282196226605860028456) (lf 1130494776672829472) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7527046286980976582794) (lf 1008892087766876188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881915957384) (lf 1080949679992815644) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886871693) (lf 9150666026733141884986) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 1103500669115629636) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 9329000538) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 1008898682622050344) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 117654455795798) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 8781695088973470040072) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084564) (lf 116560447045686) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 135252212596902) (lf 94565114347564) (lf 135252212596902) (lf 135252212596902)) (node (lf 123160269340878) (lf 1130485979237498892) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244351) (lf 7453205264187376533526) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 1044928579018145834) (lf 4630814725)) (node (lf 30239724216359) (lf 6862999529118679597084) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834057990211) (lf 954863182601158710) (lf 47834057990211) (lf 47834057990211)) (node (lf 131957301805228) (lf 137999715647524) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1302667) (lf 94567328858156) (lf 1302667) (lf 1302667)) (node (lf 837765199679471754) (lf 7895981175048344272936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695943) (lf 1008923977160851542) (lf 1695943) (lf 1695943)) (node (lf 2023639) (lf 1130531064315183192) (lf 2023639) (lf 2023639))) (node (node (lf 10256777044238822162438) (lf 10469720092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8855301943827497320616) (lf 864791195556429868) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076770979996205891734) (lf 131948912345178) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195163) (lf 5682272791614206427148) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 13691781196) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115755) (lf 7822257255745224917044) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321377) (lf 1130531059214909452) (lf 15101321377) (lf 15101321377)) (node (lf 3244363) (lf 999881586957074454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 12080701492) (lf 972888576092618814) (lf 1237127)) (node (lf 22542605918217) (lf 864793393505976348) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159817) (lf 1008906379203444790) (lf 7047159817) (lf 7047159817)) (node (lf 132507192107185) (lf 1130534359494672422) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288604689) (lf 1116991672695062580) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 6863008542915004121128) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159128408208) (lf 136352327729258) (lf 123159128408208) (lf 123159128408208)) (node (lf 2056413) (lf 7453178234893030866952) (lf 2056413) (lf 2056413))) (node (node (lf 32437673615379) (lf 11275108392) (lf 32437673615379) (lf 32437673615379)) (node (lf 12148170915) (lf 954868685662224428) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 137998105485324) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 7969759128750899150860) (lf 3260711) (lf 3260711))) (node (node (lf 864779649745649808) (lf 117661971955796) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4094124061) (lf 7822338320538517733428) (lf 4094124061) (lf 4094124061)) (node (lf 13134604255219358924836) (lf 1130525562193559572) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3391835) (lf 909811792090742810) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7969786163542802956324) (lf 548883)) (node (lf 15235080355) (lf 131956428636256) (lf 15235080355) (lf 15235080355)) (node (lf 6644392003) (lf 98963160776756) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365787725990) (lf 1130496975293464602) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 1663115) (lf 819211) (lf 1663115) (lf 1663115)) (node (lf 128104447402149) (lf 8855355975473992138780) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263322349706) (lf 954865382698156090) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056439) (lf 1130534360165761072) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 12885770251) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 918826689671823400) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 1117009263874228308) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 112162266251316) (lf 18143888187405) (lf 18143888187405)) (node (lf 1098977826827436180) (lf 8265105209906579554348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832803997) (lf 1130511267736879112) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 7453232284685629177876) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1071947978161766438) (lf 1597587)) (node (lf 99517413531813) (lf 8855193845887406506012) (lf 99517413531813) (lf 99517413531813)) (node (lf 6778626117) (lf 8855274924974350483510) (lf 6778626117) (lf 6778626117)) (node (lf 136905372803241) (lf 1130511269347491872) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 385041) (lf 810740295393411083) (lf 385041) (lf 385041)) (node (lf 58827026571307) (lf 8855446047466539712540) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832738445) (lf 112163071754316) (lf 14832738445) (lf 14832738445)) (node (lf 2040053) (lf 1130531062973005892) (lf 2040053) (lf 2040053))) (node (node (lf 117110136348821) (lf 7114358795) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 1116985074618548264) (lf 106114751783081) (lf 106114751783081)) (node (lf 103367511432038939215151126) (lf 8855446079352376918102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 12214632502) (lf 1302559) (lf 1302559)) (node (lf 1107986125593821334) (lf 9150666019036560490540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926440472734) (lf 1130493675819008012) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 7969903260431649685546) (lf 13221568645)) (node (lf 10846928735012546469894) (lf 8264952078723155656732) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14430036163) (lf 9150539923744552026166) (lf 14430036163) (lf 14430036163)) (node (lf 62129856929839) (lf 1130531060825522212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433735) (lf 1080958476085461003) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 774711501998358568) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1117010368217940054) (lf 14966972619) (lf 14966972619)) (node (lf 8121147481) (lf 1130534363252768862) (lf 8121147481) (lf 8121147481))) (node (node (lf 118209782145171) (lf 131951865233436) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827363070096) (lf 8264961094718503436332) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53332287348821) (lf 1117024657037197402) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 693631312589963276) (lf 3490077) (lf 3490077))) (node (node (lf 14966579351) (lf 15033958496) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051498) (lf 837768493851426868) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272225) (lf 1130488178797658132) (lf 15101272225) (lf 15101272225)) (node (lf 3457357) (lf 8191327228716233981974) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2751537157) (lf 12483354682) (lf 1044953867785797694) (lf 2751537157)) (node (lf 57727649128487) (lf 837755298638151708) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033081294923) (lf 1116992771199893558) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177961) (lf 1130512369530224682) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 105565331185718) (lf 1187981) (lf 1187981)) (node (lf 792728653582860428) (lf 819747498272145448) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429389968) (lf 963882476483821644) (lf 131956429389968) (lf 131956429389968)) (node (lf 7986864191) (lf 7453223270889304653832) (lf 7986864191) (lf 7986864191))) (node (node (lf 85232590831888008332066826) (lf 98967589650476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388627) (lf 105564659810348) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 138000118751274) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195179) (lf 7305793435686459179020) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079184) (lf 14227947604) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11658617006051033448476) (lf 918833287144243252) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16577847529) (lf 1130493676490096662) (lf 16577847529) (lf 16577847529)) (node (lf 3318163) (lf 8191327230915257237530) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 8191264186018032074788) (lf 1138821)) (node (lf 55528088969251) (lf 16643981412) (lf 55528088969251) (lf 55528088969251)) (node (lf 15235326147) (lf 1008905279691817012) (lf 15235326147) (lf 15235326147)) (node (lf 7584161893) (lf 1130512368456482842) (lf 7584161893) (lf 7584161893))) (node (node (lf 80999653353768227677749252) (lf 16107233392) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121808009) (lf 954848890023739420) (lf 97318121808009) (lf 97318121808009)) (node (lf 182524098199564) (lf 102261695660090) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056419) (lf 138002265882686) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1080976068271767563) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 954855486019764264) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 9150593983432754987092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 123157382692916) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228309015) (lf 94564711612460) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034767) (lf 1130522262853320712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359035) (lf 8191237155624174780436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3473785) (lf 8560199068592405823526) (lf 872488965)) (node (lf 6641602578041397330052) (lf 864785696924467228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 105565330817078) (lf 117111747289283) (lf 117111747289283)) (node (lf 58830516477995) (lf 1130522264463933472) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 92368305684520) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 1116978477548732444) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695823) (lf 963886881375436884) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1130525565549002822) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519248530) (lf 1117024658312331376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318390276241) (lf 864790096044785708) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881943) (lf 1080981565830152278) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277077) (lf 666609714825691148) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 12886425658) (lf 6375612447) (lf 6375612447)) (node (lf 8120606761) (lf 7896026217641687826484) (lf 8120606761) (lf 8120606761)) (node (lf 193520556818520) (lf 1130500272888872972) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 972874282441359408) (lf 11074183301)) (node (lf 11745435815) (lf 9150395794262824747036) (lf 11745435815) (lf 11745435815)) (node (lf 7047012421) (lf 8855401025763917086774) (lf 7047012421) (lf 7047012421)) (node (lf 131957436039342) (lf 137999849865254) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695919) (lf 954862086109429812) (lf 1695919) (lf 1695919)) (node (lf 33538393350181) (lf 864790095776350248) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 136352327729242) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437736) (lf 7453115184498247565320) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 963870385950048390) (lf 100066832859176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187603) (lf 9150404810258172526636) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 1080987063388291168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 7453205258689818394636) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164884652048) (lf 16644571256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 102816351084699) (lf 954868686199095348) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859779) (lf 1130494775867523092) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 720660606935629850) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79174032212100) (lf 1573003) (lf 8560181070686570725444) (lf 79174032212100)) (node (lf 3288670245) (lf 8855274910680699322396) (lf 3288670245) (lf 3288670245)) (node (lf 58829979623499) (lf 918839889582719034) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919587504) (lf 1130522265135022122) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 1080963975187660854) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 8264979106917989695528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 112157300392012) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652350) (lf 6494001586253917896712) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 102814874558611) (lf 112161729380396) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 138004682154094) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375405) (lf 8191327223218675843084) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (node (lf 4228341791) (lf 8265096207105371308084) (lf 4228341791) (lf 4228341791)) (node (lf 15637995687) (lf 1130500273559961622) (lf 15637995687) (lf 15637995687)) (node (lf 3490145) (lf 7453250305681208459296) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 747687702258040868) (lf 155653)) (node (lf 6644129827) (lf 15033172058) (lf 6644129827) (lf 6644129827)) (node (lf 12953452704) (lf 963869282344288308) (lf 12953452704) (lf 12953452704)) (node (lf 16577847463) (lf 1130525562327777302) (lf 16577847463) (lf 16577847463))) (node (node (lf 106507) (lf 14362435670) (lf 8560289168072744091736) (lf 106507)) (node (lf 57727112224777) (lf 105563585986588) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 105565599334458) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1130511270421233712) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 102263910252602) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1008911880922333224) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 963886875604074580) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 7453250292487068925960) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 11543543852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074901) (lf 7896161321232462676012) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224209946) (lf 1130491476527284232) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 6272586620770541846548) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3506545) (lf 792724798043455526) (lf 1204359)) (node (lf 55528894341157) (lf 6641584557038233780252) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 1116991671688265780) (lf 15235375299) (lf 15235375299)) (node (lf 8121098345) (lf 1130531060154433562) (lf 8121098345) (lf 8121098345))) (node (node (lf 6346382602072256233604) (lf 954848892238331932) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044931881915957412) (lf 1008892084881145884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15906480331) (lf 1080966172667314234) (lf 15906480331) (lf 15906480331)) (node (lf 1728691) (lf 138004279394366) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 6711623691) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215841098488869093392) (lf 92366091010088) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 1117009263874359380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 8781559980984648679432) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 102266795671606) (lf 121506840682637) (lf 121506840682637)) (node (lf 100617327796375) (lf 1008900881645305900) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087631) (lf 666609718516678668) (lf 6376087631) (lf 6376087631)) (node (lf 3309885) (lf 6125012669280108625942) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 810742502202318980) (lf 774704904928591900) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 116561454579844) (lf 918834385582129206) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175177933) (lf 1130496975964553252) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302673) (lf 837764098019508268) (lf 1302673) (lf 1302673)) (node (lf 783720904639398026) (lf 6862963506918730334248) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1080980471687282772) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 1130531063375659082) (lf 2040055) (lf 2040055))) (node (node (lf 47832446984211) (lf 102265050841116) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607913) (lf 810742498040643628) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002144061571270) (lf 1080987063388209242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293463) (lf 8191020978444014092300) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 12483117114) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 8855256909476329340980) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321437) (lf 1103500665357533196) (lf 15101321437) (lf 15101321437)) (node (lf 3457353) (lf 7453277321781414592534) (lf 3457353) (lf 3457353)))) (node (node (node (lf 319495) (lf 11275427880) (lf 1044942872669356094) (lf 319495)) (node (lf 1384489) (lf 8264961085922410414108) (lf 1384489) (lf 1384489)) (node (lf 7047159877) (lf 1080963973643976758) (lf 7047159877) (lf 7047159877)) (node (lf 202317723664432) (lf 1103503965637296166) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 3288473613) (lf 1080962874132037643) (lf 3288473613) (lf 3288473613)) (node (lf 11068316686594672459788) (lf 8264952085320225423400) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15101173905) (lf 131954281152612) (lf 15101173905) (lf 15101173905)) (node (lf 958525) (lf 6493929528659879837704) (lf 958525) (lf 958525))) (node (node (lf 32437539397651) (lf 117659019165736) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 8855274919476792344620) (lf 3959840787) (lf 3959840787)) (node (lf 8120967257) (lf 1117024657037197412) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 7453232280287582666764) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 13691076684) (lf 106113677893777) (lf 106113677893777)) (node (lf 1126002723126591642) (lf 105565196730420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604255219359170628) (lf 1103492969312894996) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3424599) (lf 8560036932408750424090) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 7453250307880231714852) (lf 286731)) (node (lf 15235063971) (lf 16643981402) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 9150548929844295155764) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365787955366) (lf 1130493676758532122) (lf 1108016365787955366) (lf 1108016365787955366))) (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 7046766601) (lf 1080969474155085852) (lf 7046766601) (lf 7046766601)) (node (lf 927853687049044106) (lf 918836584605384762) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 1130522265537675312) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 7822338313941447966760) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 116554944168020) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 909801896486092808) (lf 3318163) (lf 3318163))) (node (node (lf 33537319477275) (lf 100067638165556) (lf 33537319477275) (lf 33537319477275)) (node (lf 99517816152213) (lf 8855392013067104190508) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 1130496974085505032) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 720657308400746516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3473779) (lf 972868784883220518) (lf 1335435)) (node (lf 95119098552483) (lf 756690505345335324) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412128323) (lf 864793395250806838) (lf 46734412128323) (lf 46734412128323)) (node (lf 16712081641) (lf 1130496975696117792) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046286980775231620) (lf 85771235917852) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044931881915941000) (lf 1116978477548650524) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14832738501) (lf 954875284074168396) (lf 14832738501) (lf 14832738501)) (node (lf 958565) (lf 1130522266879852612) (lf 958565) (lf 958565))) (node (node (lf 117110136283283) (lf 136348502523994) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795094032) (lf 8855446054063609479208) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 117654858448982) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 5534689831825006821388) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 117659958689846) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 135252212596886) (lf 1116987273641754668) (lf 135252212596886) (lf 135252212596886)) (node (lf 1008928926440472734) (lf 1130488178260787212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277119) (lf 6125057705276382412822) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 1071950177185021994) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 864790094971043868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664488512300269574) (lf 954863183272247350) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 1130512369127571492) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 94564711235595) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 774711500924616744) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 117660629893206) (lf 1827023) (lf 1827023)) (node (lf 2023607) (lf 1130534362850115672) (lf 2023607) (lf 2023607))) (node (node (lf 10256777044239291965446) (lf 123155772080156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8855234388183685070992) (lf 7822239236948668891180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061472918) (lf 136347495727194) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244315) (lf 7453160222693544607756) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 14228652116) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115739) (lf 837768492777685044) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305049) (lf 1130534357749841932) (lf 15101305049) (lf 15101305049)) (node (lf 3293515) (lf 1044917583901868054) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 12080734260) (lf 999910174259494974) (lf 1368199)) (node (lf 57727112241189) (lf 7527109337371195686940) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237858288320580) (lf 8855446061760190873654) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16175194345) (lf 1130500274902138922) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 1116991671687872523) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 864791195287994408) (lf 97318390243469) (lf 97318390243469)) (node (lf 131955221430416) (lf 1117024661869101168) (lf 131955221430416) (lf 131955221430416)) (node (lf 1941725) (lf 7453205256490795139080) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 11275157544) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 963875884916981804) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 137999045009434) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 7969786150348663422988) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821505680) (lf 14227816532) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4094074925) (lf 918833286070501428) (lf 4094074925) (lf 4094074925)) (node (lf 16040927459) (lf 1130534358286712852) (lf 16040927459) (lf 16040927459)) (node (lf 3440987) (lf 972862187813453850) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 8560081973902582349860) (lf 548899)) (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 1080962874132348980) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365385072806) (lf 1130500273828397082) (lf 1108016365385072806) (lf 1108016365385072806))) (node (node (lf 1155085) (lf 1138788) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 954848888949997596) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 9150539925943575281722) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 138001863180350) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 131954281152519) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 8855355982071061905448) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486509076) (lf 1008922871475208276) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3383707) (lf 7969876220142187741192) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962132) (lf 116560312827956) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 134152566636692) (lf 963864885371519020) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832738461) (lf 1130512367248523272) (lf 14832738461) (lf 14832738461)) (node (lf 3178809) (lf 8560036929110215540756) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 3408249) (lf 7453367402570055188518) (lf 1597603)) (node (lf 95119098552453) (lf 6641602571436743295004) (lf 95119098552453) (lf 95119098552453)) (node (lf 6778691653) (lf 918839889314283574) (lf 6778691653) (lf 6778691653)) (node (lf 136355549880488) (lf 1130512368859136032) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 647185) (lf 810740301231980584) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 9150593952646429409308) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480269) (lf 112163071803468) (lf 15906480269) (lf 15906480269)) (node (lf 2007253) (lf 1130534361507938372) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283269) (lf 131948912345099) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030849705) (lf 9150666016837537234984) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 9150593984532266614870) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178773) (lf 6124985642184786214924) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 12214681654) (lf 2214846491) (lf 2214846491)) (node (lf 3691421737) (lf 6863008549512073887796) (lf 3691421737) (lf 3691421737)) (node (lf 122609909481630) (lf 1130494775330652172) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 6272640665065582018582) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 8191264189316566958122) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 810733701544968220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430101703) (lf 963870381855916086) (lf 14430101703) (lf 14430101703)) (node (lf 7584211023) (lf 1130534359360454692) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695879) (lf 1116987274916986924) (lf 1695879) (lf 1695879)) (node (lf 33538124898341) (lf 9150359772062875484200) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 12885721178) (lf 16040714443) (lf 16040714443)) (node (lf 8121032793) (lf 1130534363923857512) (lf 8121032793) (lf 8121032793))) (node (node (lf 118209782210711) (lf 136349911810076) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 819749696892747820) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 123152416669792) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 7453178237092054122508) (lf 3522845) (lf 3522845))) (node (node (lf 999887088878043286) (lf 1572964) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11584834534455804051482) (lf 8855274923874838855732) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1013431976714764448) (lf 1130491477332590612) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490125) (lf 8560262110191096102934) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2751602697) (lf 12483387450) (lf 1071975465952673854) (lf 2751602697)) (node (lf 2751782921) (lf 8264979100320919928860) (lf 2751782921) (lf 2751782921)) (node (lf 58829174317131) (lf 1080963973644107830) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057856689) (lf 909820591069544490) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715081) (lf 105565330522123) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 864793394311282728) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 7986733119) (lf 8191093033839028895752) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590957989897477251082) (lf 100067101294636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550824099) (lf 105564659859500) (lf 12550824099) (lf 12550824099)) (node (lf 136354006221012) (lf 138000521404464) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244331) (lf 8560172032700990390284) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453062800) (lf 131955623329876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 34638576148511) (lf 8855355988668131672116) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040927431) (lf 1103473178237517846) (lf 16040927431) (lf 16040927431)) (node (lf 3375457) (lf 7453223284083444187168) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 8560262117887677497380) (lf 1204357)) (node (lf 29140078370853) (lf 16107044970) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 8855446060660679245876) (lf 13624729795) (lf 13624729795)) (node (lf 62129454227497) (lf 1103492969715548186) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000833945388945089052676) (lf 16644104312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289445) (lf 8855392004271011168284) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495237412451287052) (lf 1008908577824047162) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 118755108257854) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1117004867103031372) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 954855486690852904) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 116555346903124) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 8191246156226359771144) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 12080414772) (lf 88521223397517) (lf 88521223397517)) (node (lf 3691307031) (lf 94565114265644) (lf 3691307031) (lf 3691307031)) (node (lf 6510338139) (lf 1130525561388253192) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 8191246162823429537812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 8191327237512327004198) (lf 1409359877)) (node (lf 810742502202319010) (lf 7822194192156302082076) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117111747289221) (lf 1008911881861857334) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 1130525562998865952) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 92368305733672) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 1080949679992946716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 116561118183508) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 1130531063107223622) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087049461892) (lf 92369446043676) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030833321) (lf 7822230229749414133804) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 1117010363385987158) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293461) (lf 7231790286609372577804) (lf 3293461) (lf 3293461))) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (node (lf 171527438237736) (lf 819754094268170292) (lf 171527438237736) (lf 171527438237736)) (node (lf 1585320401457315872) (lf 137998105034764) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 8191102048734865047574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 1044931877553029168) (lf 13221666949)) (node (lf 12282306727) (lf 6863008536317934354460) (lf 12282306727) (lf 12282306727)) (node (lf 4765294601) (lf 9150548930943806783542) (lf 4765294601) (lf 4765294601)) (node (lf 1974385) (lf 1130511269750145062) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 98965106933812) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 7527082322370501181480) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190349) (lf 123158188032096) (lf 15101190349) (lf 15101190349)) (node (lf 136905708437720) (lf 8559919828922833928200) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 963870386419851398) (lf 102265856147496) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3959873587) (lf 864793394579718188) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 1117015860944126048) (lf 8120901719) (lf 8120901719)) (node (lf 3277089) (lf 7231862344203410636812) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652048) (lf 116561923440716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 137451504287914) (lf 963875885453852724) (lf 137451504287914) (lf 137451504287914)) (node (lf 1859747) (lf 1130496974890811412) (lf 1859747) (lf 1859747)) (node (lf 3473749) (lf 7453205266386399789082) (lf 3473749) (lf 3473749)))) (node (node (node (lf 756683911430455428) (lf 13691347020) (lf 8560262135479863541828) (lf 756683911430455428)) (node (lf 26940786647049) (lf 9150422815860589019164) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 954868686601748538) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 1319057) (lf 1116992772475125814) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 837761896781660200) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1117004865827799116) (lf 6107586579) (lf 6107586579)) (node (lf 210014640521278) (lf 747672309095251976) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6862900449933387776138) (lf 116559775957036) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074931) (lf 7896125292435443646508) (lf 4094074931) (lf 4094074931)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 5682272796012252938260) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 14362116182) (lf 2886000675) (lf 2886000675)) (node (lf 11732412989545260630046) (lf 954862083760619572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040878279) (lf 137998776123414) (lf 16040878279) (lf 16040878279)) (node (lf 3514795) (lf 909815090625626144) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 7453232293481722200100) (lf 286725)) (node (lf 11208532131) (lf 819290) (lf 11208532131) (lf 11208532131)) (node (lf 12953452704) (lf 8265105214304626065460) (lf 12953452704) (lf 12953452704)) (node (lf 16040648871) (lf 1130531059885998102) (lf 16040648871) (lf 16040648871))) (node (node (lf 221195) (lf 1106010) (lf 8781695132953935151192) (lf 221195)) (node (lf 3288670217) (lf 1008911880117026844) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385788735498) (lf 105565599383610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13651122103079349665842) (lf 1130512369932877872) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812127763) (lf 102261695397895) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 105564391374888) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 8855401042256591503444) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 8560054936911655288840) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 11543593004) (lf 1286173) (lf 1286173)) (node (lf 3557072917) (lf 954857685043019820) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1130493675550572552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 693635710636474388) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3359091) (lf 7453277330577507614758) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 6862945485923151052828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 1080962874132480052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161833) (lf 1130534358689366042) (lf 7584161833) (lf 7584161833))) (node (node (lf 7526974222789667537028) (lf 963856091493089308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8560081976655523119240) (lf 85768618590236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980237) (lf 1116994970223149114) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056518695862450) (lf 138004682096702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981046450943836164) (lf 7114276871) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11216124826914795126824) (lf 1116985074618417192) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002018649834291348) (lf 9150666041026793046100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 8191327221019652587528) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 12886392886) (lf 121506572181645) (lf 121506572181645)) (node (lf 135801968320663) (lf 8855446056262632734764) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025162959) (lf 1103463281961631756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162431) (lf 7453178242589612261398) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 909820588183765034) (lf 2483200005)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 116561924366468) (lf 8265060179407863906358) (lf 116561924366468) (lf 116561924366468)) (node (lf 16175177901) (lf 792723702222815268) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 105564659351559) (lf 1433745) (lf 1433745)) (node (lf 837765199746654346) (lf 864785697729773608) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 1117009268706312276) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 1130534361910591562) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632915856606773254) (lf 12886179868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607889) (lf 8855247897879028072492) (lf 132504104607889) (lf 132504104607889)) (node (lf 8191327264458147414166) (lf 1117015860944044122) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326231) (lf 8559955859918876213260) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487963) (lf 9150404814656219037748) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101321433) (lf 1130525561656688652) (lf 15101321433) (lf 15101321433)) (node (lf 3490121) (lf 909809593067487254) (lf 3490121) (lf 3490121)))) (node (node (node (lf 581639) (lf 11543830572) (lf 909835981346619454) (lf 581639)) (node (lf 26940786663461) (lf 819740901202378780) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973254153) (lf 1116992771199811638) (lf 5973254153) (lf 5973254153)) (node (lf 132507192107241) (lf 1130525563401519142) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214731785) (lf 1080962875944468532) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 810740298614734888) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 136352327729252) (lf 16174915729) (lf 16174915729)) (node (lf 25502318652) (lf 7453160220494521352200) (lf 25502318652) (lf 25502318652))) (node (node (lf 50029725442067) (lf 11275026472) (lf 50029725442067) (lf 50029725442067)) (node (lf 12282405043) (lf 9150422824656682041388) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 1117024657037197418) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211559) (lf 8560036924712169029644) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454621) (lf 131955086458956) (lf 123708011454621) (lf 123708011454621)) (node (lf 4094124085) (lf 1080969475765698612) (lf 4094124085) (lf 4094124085)) (node (lf 13134604255219359170596) (lf 1130514567077117972) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490135) (lf 7453250302382673575962) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 7969759141945038684196) (lf 548875)) (node (lf 11476983971) (lf 15033204832) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1008905279020679220) (lf 5033746499) (lf 5033746499)) (node (lf 1071984269831225510) (lf 1130494776270176282) (lf 1071984269831225510) (lf 1071984269831225510))) (node (node (lf 1269899) (lf 819207) (lf 1269899) (lf 1269899)) (node (lf 97318121824421) (lf 1116998271174115356) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263389532298) (lf 918836585679126586) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007251) (lf 1130525564072607792) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 12886040666) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 918826689000734760) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623812) (lf 116555346821204) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3416479) (lf 972852292208803848) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 102266661453876) (lf 15944730714125) (lf 15944730714125)) (node (lf 134152566751396) (lf 9150539918246993887276) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101304989) (lf 1130500272620437512) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 7453205263087864905748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3506547) (lf 999890383050096678) (lf 1597579)) (node (lf 99517145063587) (lf 756690506016423964) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042021443) (lf 837769592289312822) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175145129) (lf 1130500274231050272) (lf 16175145129) (lf 16175145129))) (node (node (lf 139275) (lf 1080949681804935196) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 1008892085149630492) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 963882483328925772) (lf 15906480325) (lf 15906480325)) (node (lf 958549) (lf 1130525565414785092) (lf 958549) (lf 958549))) (node (node (lf 99516339626117) (lf 136348770959450) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524526761) (lf 1080956277062664232) (lf 97318524526761) (lf 97318524526761)) (node (lf 47834326425623) (lf 1080981565830021206) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 12214550582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1107986125593821334) (lf 1080958476085968940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269340830) (lf 1130491476795719692) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309887) (lf 738672806421889046) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 7453367404769078444074) (lf 10000343173)) (node (lf 10846892702916925472774) (lf 7822230220953321111580) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118211393151171) (lf 954863183674900534) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584211051) (lf 1130514568150859812) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695883) (lf 94565113888779) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 8264916056523206393896) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 117660629942358) (lf 1958095) (lf 1958095)) (node (lf 16577650871) (lf 1130531064717836382) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 10469802012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 7896026213243641315372) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798001593970114710) (lf 131948912394330) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 6125012663782550487052) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 14362869846) (lf 10671579287) (lf 10671579287)) (node (lf 34638576050203) (lf 8264979113515059462196) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961569) (lf 1130485979774369812) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375437) (lf 1071939182068744214) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1044946171204288574) (lf 1630343)) (node (lf 3288670247) (lf 7822257242551085383708) (lf 3288670247) (lf 3288670247)) (node (lf 1477237858288304136) (lf 9150593966940080570422) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 132507192074417) (lf 138000118300714) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 837769590141796359) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577765) (lf 819747497198403624) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069697327248) (lf 954875277900152908) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 137455329968348) (lf 6125057697579801018376) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 50031738707987) (lf 131952670539816) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550856883) (lf 105564659728428) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454570708) (lf 137999447662624) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326247) (lf 909804095509348364) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453079196) (lf 123159530176596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4094074909) (lf 8265060178308352278580) (lf 4094074909) (lf 4094074909)) (node (lf 15638225095) (lf 1130488178931875862) (lf 15638225095) (lf 15638225095)) (node (lf 3473755) (lf 8560172040397571784730) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 909817289648881700) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 868452) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1116991671688183860) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 137999044558874) (lf 1908841) (lf 1908841))) (node (node (lf 24740152582149) (lf 868363) (lf 24740152582149) (lf 24740152582149)) (node (lf 128104984289447) (lf 8265096193911231774748) (lf 128104984289447) (lf 128104984289447)) (node (lf 42336231399437) (lf 963872580879171642) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 138001997414462) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 112156897542155) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 9150503887250951602216) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 1008922871877861460) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 8560172030501967134728) (lf 3178761) (lf 3178761))) (node (node (lf 10478020865789331144716) (lf 117659824472116) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1499191) (lf 9150548925446248644652) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 909801899371872264) (lf 1826911) (lf 1826911)) (node (lf 3227961) (lf 7453250299084138692628) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 8560172046994641551398) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 6715389547731715719196) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 954868686333313078) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076801099) (lf 1130514567882424352) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 819747500218302504) (lf 385035) (lf 385035)) (node (lf 90067113590792198824411146) (lf 85769021325340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1080976073640771660) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 1130514570432561222) (lf 2007221) (lf 2007221))) (node (node (lf 810733704834072708) (lf 131948912394251) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607919) (lf 6715425585324827770924) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441748119) (lf 117654858530902) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 6272559594774731063308) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 131953610063926) (lf 2214846487) (lf 2214846487)) (node (lf 8120623157) (lf 7527091336166825705524) (lf 8120623157) (lf 8120623157)) (node (lf 1843297) (lf 1130496974353940492) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 6494001593950499291158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 8560262121186212380714) (lf 11074117765)) (node (lf 11342766243) (lf 810733701947621404) (lf 11342766243) (lf 11342766243)) (node (lf 963883583311200390) (lf 8265105215404137693238) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960527) (lf 1130496976098770982) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433759) (lf 105565196967988) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 6715425583125804515368) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 12885770330) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 5460866824533992112136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819742003734659206) (lf 94569274638376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691421747) (lf 819749697295401004) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1080987063388242016) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 6272613637970259607564) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 1572970) (lf 1318945) (lf 1318945)) (node (lf 11584834534455803985946) (lf 9150422829054728552500) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1859683) (lf 1103472078591655956) (lf 1859683) (lf 1859683)) (node (lf 3375445) (lf 6125039693076896153626) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740061023700435124228) (lf 1572999) (lf 1071984262045827134) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 837755299309240348) (lf 7046766631) (lf 7046766631)) (node (lf 50032947060803) (lf 1116992771199942710) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177905) (lf 1103492970789290026) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456905) (lf 963870384875814966) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 7822257249148155150376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 963882477154910284) (lf 5839167571) (lf 5839167571)) (node (lf 7449862207) (lf 8560027915313891016712) (lf 7449862207) (lf 7449862207))) (node (node (lf 85232590957989897410068490) (lf 102266124582956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824083) (lf 1080969475228827692) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007638) (lf 16845283390) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260715) (lf 8191264172823892541452) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 9150503893848021368884) (lf 4228341815) (lf 4228341815)) (node (lf 16040927399) (lf 1130494776001740822) (lf 16040927399) (lf 16040927399)) (node (lf 3408225) (lf 7453232291282698944544) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 765703200279183398) (lf 1335429)) (node (lf 55528357437477) (lf 16643981418) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 9150593965840568942644) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 1130514567479771162) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 9150539909450900865052) (lf 128104447385737) (lf 128104447385737)) (node (lf 182524098150412) (lf 1008908578226700346) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056371) (lf 134704670638142) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1117009265149542484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071953480082866342) (lf 963862685274521640) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002018649834406084) (lf 1080980466318475348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 8560181037701221892104) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 12080463924) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638307680295) (lf 1080958476085837868) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510338135) (lf 1044909888193232904) (lf 6510338135) (lf 6510338135)) (node (lf 3473723) (lf 8191327227616722354196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 8560262118987189125158) (lf 2483101701)) (node (lf 774711505958748292) (lf 774704903854850076) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 116561924366530) (lf 105565330898998) (lf 116561924366530) (lf 116561924366530)) (node (lf 1630363545429098538) (lf 1130531060557086752) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 810742494416699399) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 1116978477548781596) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1008922877649223764) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 1130534361642156102) (lf 974935) (lf 974935))) (node (node (lf 7822230220957683957892) (lf 94568469331996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766673) (lf 810742496966901804) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631447) (lf 9150666042126304673878) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 7305577262904345001996) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 117660227125306) (lf 4228112411) (lf 4228112411)) (node (lf 171531867439144) (lf 8264961099116549947444) (lf 171531867439144) (lf 171531867439144)) (node (lf 193520556818464) (lf 1130511268005314572) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342663) (lf 8560036930209727168534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 8560262124484747264048) (lf 13221798021)) (node (lf 11745419427) (lf 864791194482688028) (lf 11745419427) (lf 11745419427)) (node (lf 7047159879) (lf 1008906378532306998) (lf 7047159879) (lf 7047159879)) (node (lf 62129856913457) (lf 1130512369261789222) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 98962757812235) (lf 1187857) (lf 1187857)) (node (lf 33538124849165) (lf 7822230227550390878248) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932173) (lf 123158188081248) (lf 16174932173) (lf 16174932173)) (node (lf 1121531563521933528) (lf 7453151213295266594824) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7896026205551422750854) (lf 12886278184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405347) (lf 837764094731173932) (lf 3691405347) (lf 3691405347)) (node (lf 6510288981) (lf 9150666047623862812768) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 7453223273088327909388) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455674384) (lf 117661435084876) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 137451504287898) (lf 105565196599348) (lf 137451504287898) (lf 137451504287898)) (node (lf 57731139264581) (lf 1130500273425743892) (lf 57731139264581) (lf 57731139264581)) (node (lf 3490133) (lf 7453223280784909303834) (lf 3490133) (lf 3490133)))) (node (node (node (lf 92368171745412) (lf 14228185172) (lf 8560289157077627813956) (lf 92368171745412)) (node (lf 57727649128485) (lf 918839887569453084) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979607107) (lf 963875885856505914) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 1130531061228175402) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 105565598990343) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 8855274917277769089064) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 1117004865827848268) (lf 14430150867) (lf 14430150867)) (node (lf 3162371) (lf 7453232278088559411208) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 117659287601196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3557187621) (lf 8265060173910305767468) (lf 3557187621) (lf 3557187621)) (node (lf 50033349713947) (lf 1130484879457419272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506477) (lf 7453160227091591118868) (lf 3506477) (lf 3506477))) (node (node (lf 3422871587) (lf 14362165334) (lf 3422871587) (lf 3422871587)) (node (lf 12953452704) (lf 954862084163272756) (lf 12953452704) (lf 12953452704)) (node (lf 16040878247) (lf 1130511268676403222) (lf 16040878247) (lf 16040878247)) (node (lf 3375461) (lf 972865486348337184) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 8191102056431446442020) (lf 548869)) (node (lf 11476967587) (lf 868442) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 963869283418030132) (lf 1597507) (lf 1597507)) (node (lf 16577519783) (lf 1130534358420930582) (lf 16577519783) (lf 16577519783))) (node (node (lf 352267) (lf 1138778) (lf 352267) (lf 352267)) (node (lf 7046832169) (lf 105563586068508) (lf 7046832169) (lf 7046832169)) (node (lf 113813212455107) (lf 1080969476168351802) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 1130514568956166192) (lf 2023669) (lf 2023669))) (node (node (lf 3422773267) (lf 102263641948218) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 105564391424040) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 7453277314084833198088) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 131952938975276) (lf 18143888236565) (lf 18143888236565)) (node (lf 33538661720085) (lf 954857685714108460) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765570287405265141786) (lf 747672312786239496) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260721) (lf 7453178241490100633620) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3391859) (lf 8560081975002093977638) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 7527028272577902870556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1116991671688314932) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 1130493677161185312) (lf 8121032745) (lf 8121032745))) (node (node (lf 7527046280383705464964) (lf 85771235835932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044928033423917192) (lf 85769021243420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793849485) (lf 1116994970223198266) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 1130512371275055172) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 9060565082) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 1008898682219397160) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 1008923970718351446) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 8560262102494514708488) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 112162400469046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 100617260679318) (lf 9150593961442522431532) (lf 100617260679318) (lf 100617260679318)) (node (lf 123710025162911) (lf 1130484879725854732) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211583) (lf 8191048005539336503318) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 972870983906476074) (lf 4630683653)) (node (lf 30239321546787) (lf 6715425576528734748700) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630279) (lf 918834386655871030) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 1130500274499485732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 918828887084204043) (lf 1695889) (lf 1695889)) (node (lf 837764100167843978) (lf 7822194198753371848744) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695947) (lf 117660629811286) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 1103509466550960216) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 116558702215196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7084346957107568115856) (lf 9150395803058917769260) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9076798002144061571222) (lf 7114358874) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (node (lf 33539064422427) (lf 864793395116589108) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025179297) (lf 1044912087216488460) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 972859988790198294) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 11543863340) (lf 972886377069330494) (lf 1122439)) (node (lf 2751782949) (lf 8855256896282189807644) (lf 2751782949) (lf 2751782949)) (node (lf 7046995977) (lf 1008906378800791606) (lf 7046995977) (lf 7046995977)) (node (lf 16175194349) (lf 1130531060959739942) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473609) (lf 1116991671687872519) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 8855247895680004816936) (lf 97318390292621) (lf 97318390292621)) (node (lf 131956429406412) (lf 131954281152618) (lf 131956429406412) (lf 131956429406412)) (node (lf 2056429) (lf 8191029983444245594120) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 123156577386536) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550840499) (lf 918839888643194924) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043093) (lf 137997837049864) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 7453250294686092181516) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454609) (lf 136353133035596) (lf 123708011454609) (lf 123708011454609)) (node (lf 4094124077) (lf 1116998272784728116) (lf 4094124077) (lf 4094124077)) (node (lf 13134604253569890156580) (lf 1103500665894404116) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 7453277323980437848090) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7231916400593078714404) (lf 286739)) (node (lf 12013854883) (lf 15033253984) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 98962758123572) (lf 5570650179) (lf 5570650179)) (node (lf 1108013066850189478) (lf 765696606900404250) (lf 1108013066850189478) (lf 1108013066850189478))) (node (node (lf 1400971) (lf 1106020) (lf 1400971) (lf 1400971)) (node (lf 92919941079177) (lf 918820093004709916) (lf 92919941079177) (lf 92919941079177)) (node (lf 112163810721930) (lf 954865382295502906) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 1130531061630828592) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 12885770247) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 8265060171711282511912) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623764) (lf 1080980466318393428) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 1044909887320473608) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025429) (lf 12886376500) (lf 33537051025429) (lf 33537051025429)) (node (lf 134152566751380) (lf 963864884297777196) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832804045) (lf 137997836599304) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 7453223277486374420500) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1044926379994890278) (lf 1335443)) (node (lf 99517413499043) (lf 756690506419077148) (lf 99517413499043) (lf 99517413499043)) (node (lf 5704884293) (lf 837769593363054646) (lf 5704884293) (lf 5704884293)) (node (lf 16712016041) (lf 137999447212064) (lf 16712016041) (lf 16712016041))) (node (node (lf 253969) (lf 1116978478823964700) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 1008892085552283676) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 112163071672396) (lf 13758931085) (lf 13758931085)) (node (lf 958517) (lf 1103509465208782916) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 1117015862219309152) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783085) (lf 1116985074618499112) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 1117010363385856086) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 5903624713299868942348) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 135252212498582) (lf 1116987273641803820) (lf 135252212498582) (lf 135252212498582)) (node (lf 123160269275294) (lf 738667312554737676) (lf 123160269275294) (lf 123160269275294)) (node (lf 3350935) (lf 7453223278585886048278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 7453376411968333201450) (lf 11074084997)) (node (lf 10846928731713944436742) (lf 810733700873879580) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893165251) (lf 8855392018564662329398) (lf 13893165251) (lf 13893165251)) (node (lf 62129856929871) (lf 1130525563267301412) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 94567328989228) (lf 1302663) (lf 1302663)) (node (lf 33538393350187) (lf 774711501595705384) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 1080981571198910550) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 1103512765488545886) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 10469851164) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855301943827497287824) (lf 819749696221659180) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1777753) (lf 136347495776346) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 6272586616372495335436) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 1572954) (lf 14966579355) (lf 14966579355)) (node (lf 32439015923739) (lf 837768493448773684) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304993) (lf 1103466581033435156) (lf 15101304993) (lf 15101304993)) (node (lf 3391821) (lf 8560172038198548529174) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 12214951990) (lf 999917870841004094) (lf 1122313)) (node (lf 26940786663433) (lf 7896044218846057807900) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 100062672486454) (lf 1663051) (lf 1663051)) (node (lf 16175194289) (lf 1130511270018580522) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 8264961092519480180776) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429406352) (lf 9150539935839179931724) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986864223) (lf 7231862342004387381256) (lf 7986864223) (lf 7986864223))) (node (node (lf 85231410240267290920763402) (lf 136350717116456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282388643) (lf 1008911881190768684) (lf 12282388643) (lf 12282388643)) (node (lf 123159866687700) (lf 137999716098084) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162411) (lf 972854491232059404) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 14227898452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4094009373) (lf 918833286741590068) (lf 4094009373) (lf 4094009373)) (node (lf 15638225063) (lf 1130491477466808342) (lf 15638225063) (lf 15638225063)) (node (lf 3490139) (lf 8560199061995336056858) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8560172045895129923620) (lf 1106053)) (node (lf 1351717) (lf 16107044964) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1008905279289163828) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642341) (lf 1130511268944838682) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 1138794) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 954848889621086236) (lf 128104447402121) (lf 128104447402121)) (node (lf 182524098199620) (lf 1008908577555562554) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023603) (lf 134703730999358) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 112157300195339) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 7896161319033439420456) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 8855446078252865290324) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 7453376393276635529224) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799912972) (lf 12080332852) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228309031) (lf 1008900880974168108) (lf 4228309031) (lf 4228309031)) (node (lf 53332690034775) (lf 1130514566271811592) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277113) (lf 909808493555859476) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3449251) (lf 8191264187117543702566) (lf 1089541)) (node (lf 99517413499013) (lf 6862963500321660567580) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042021381) (lf 963875885588070454) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076604459) (lf 1103500666699710496) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 837761898727817256) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 1080949679992897564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 1117004870659801164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991351) (lf 1130522267014070342) (lf 991351) (lf 991351))) (node (node (lf 954848892909928580) (lf 136348770959466) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766697) (lf 6862999537914772619308) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881991) (lf 1080981565830103126) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 6493920523659648335884) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 136351656640566) (lf 4228128799) (lf 4228128799)) (node (lf 8120623145) (lf 7822239241346715402292) (lf 8120623145) (lf 8120623145)) (node (lf 53332690018337) (lf 792710508083281932) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 7453232285785140805654) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 909823886718648368) (lf 13221601413)) (node (lf 100617059377319) (lf 8855247889082935050268) (lf 100617059377319) (lf 100617059377319)) (node (lf 5973270597) (lf 963870382527004726) (lf 5973270597) (lf 5973270597)) (node (lf 7449960495) (lf 1130500274633703462) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695903) (lf 918833285130780683) (lf 1695903) (lf 1695903)) (node (lf 33538124898317) (lf 6862999535715749363752) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714439) (lf 131954281152602) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521933528) (lf 7231754255613330292744) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 963857191810515078) (lf 98967321215016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857203) (lf 8855256905078282829868) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 1117015860944076896) (lf 6510288983) (lf 6510288983)) (node (lf 3211553) (lf 720652910354235404) (lf 3211553) (lf 3211553))) (node (node (lf 1297054836638056464) (lf 16107700336) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 11584825526706189451290) (lf 918839889180065844) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7181475939) (lf 1130493676355878932) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 6272613645666841002010) (lf 3391829) (lf 3391829)))) (node (node (node (lf 756683911430455428) (lf 1572875) (lf 7969885260326791331908) (lf 756683911430455428)) (node (lf 57727112241161) (lf 837755299711893532) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829040083011) (lf 9150666024534118629430) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175145137) (lf 1130514568553513002) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187977) (lf 100064886997046) (lf 1187977) (lf 1187977)) (node (lf 1062944631225090188) (lf 837761895707918376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1117004865827717196) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652382) (lf 6272640657369000624136) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 102815008792731) (lf 12886310956) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 1116998272247857196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354476007636) (lf 138003608412254) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 8781559983183671934988) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 14362034262) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 954862083089530932) (lf 4228341807) (lf 4228341807)) (node (lf 16577798311) (lf 1130496975025029142) (lf 16577798311) (lf 16577798311)) (node (lf 3440993) (lf 8560036935707285307424) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 7453250308979743342630) (lf 1597573)) (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 98963160858676) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 1130522264061280282) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835717) (lf 756690508633669660) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104984289417) (lf 963856089278496796) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758980293) (lf 8855446063959214129210) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 138003205521470) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 117657073041494) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8855401018067335692328) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1117009263874310228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 8191264170624869285896) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 131953475846196) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638307680279) (lf 1116987273641672748) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510338127) (lf 1130531058946473992) (lf 6510338127) (lf 6510338127)) (node (lf 3506491) (lf 5903651740395191353366) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8781695105466144456742) (lf 4630585349)) (node (lf 810740302977712260) (lf 8264916049926136627228) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 954875284410613892) (lf 105565330948150) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630363545428901930) (lf 1130534359092019232) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 810742494416699403) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 9150666010240467468316) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 116561118265428) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 1130522267282505802) (lf 974903) (lf 974903))) (node (node (lf 954862087519248516) (lf 98966515908636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132504104607917) (lf 8264952087519248678956) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 123152013983834) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 819754094939258932) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 1130512367516958732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408201) (lf 8781397859094644441110) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 10470121500) (lf 909834881834975294) (lf 73735)) (node (lf 12282355879) (lf 7822239228152575868956) (lf 12282355879) (lf 12282355879)) (node (lf 5973270537) (lf 100062269751350) (lf 5973270537) (lf 5973270537)) (node (lf 202317723713640) (lf 1103492970520854566) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1140957193) (lf 98965375451188) (lf 1140957193) (lf 1140957193)) (node (lf 11068316686594672508964) (lf 7896017203845363302440) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16175079631) (lf 1117015865776078944) (lf 16175079631) (lf 16175079631)) (node (lf 136905574121688) (lf 8191020976244990836744) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1269787) (lf 112161460944936) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 837764095402262572) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769429) (lf 131948912394340) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 7969732107153134878732) (lf 3227941) (lf 3227941))) (node (node (lf 106113677910173) (lf 123158993305676) (lf 106113677910173) (lf 106113677910173)) (node (lf 137451504222362) (lf 1008911881727639604) (lf 137451504222362) (lf 137451504222362)) (node (lf 55531981545509) (lf 137998641905684) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539285) (lf 7453232287984164061210) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92368641532038) (lf 14228217940) (lf 8191327255104513048646) (lf 92368641532038)) (node (lf 2751766537) (lf 954868684588482588) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 105565599252538) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1130534359763107882) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 105565598990347) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 954868685393788968) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 963886874530332756) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075))) (node (node (lf 837756402579759242) (lf 11543461932) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 3557187605) (lf 918828889097732140) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 1130485978969063432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 8191029990041315360788) (lf 3522861) (lf 3522861))) (node (node (lf 6644097059) (lf 131955757547606) (lf 6644097059) (lf 6644097059)) (node (lf 1581232) (lf 8855392017465150701620) (lf 1581232) (lf 1581232)) (node (lf 15235342503) (lf 1130512368188047382) (lf 15235342503) (lf 15235342503)) (node (lf 3391845) (lf 8191327234213792120864) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p43912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d63ac9233905e1c628bec06304de45f2918c6371cc148be25f84c3245b39842678e5ca457018405e91a3029948a6293852f0b663992913c64d0655489634c86910c15488e4288798a4430244267848d094a36fa90fc0e901ce360a90ec771236a0c9a90dc5291a5548661668db0a36f46dc04e5217907e1c82898d131064d428634286e52142209290ac6fb109f1b94850884ea427422c3fe52119b7e473c6e2520fa1a21792423c8470dc94836078920b80aa028a8fdc069009647ea904c08700c607ec8f382b70eca481e41f8770a34346843b3520583ca1012901c06323cd473e26a91cea40310c486951ff8366062405e809b23fb1ca441e871ea3f703ac03c51f98116012c05151f780d247d603c91f38dd2012c02681aca287131c8a151f1897e130c75a47058e0a47be39680bca3db20bc3db51eb9cfa1b4c73c51e983ea0b228f3c1fb0499478602591e0a3cb3a148f1c40d089547860348078a287022c8a151df84964776082919da33a1da28edc0dd23b3019c8a251d7881a4756297844aa3a700bc16451d1a2fe38b28e7c5410b65473601c8074a39712fc26191c99d0e133c74251c78c6e10342bd8484a26b023489a51c5809a43228e1c4cf1d71467e030919ea38338642678e1ca37f03cc8dd46ff80c2039c14280bd0e521cb437f87050e2a1cfc8dec075000605122a5c04f0a950ca619480bca377013c03d51b981320c8c8dbc721236b20fc3c14077809a01da8d9c04d01e602028d8c091235f131c06d4b578dc230c45ab82b318e546b68d180bca33f467c05e51ab905e1cfa8d4c0e922652c26583864d1611469e326896ca34b01ac03d51a38e7e4686417872ca33f1cbc8ced0d902891e2614282871b3d0ca639883290e171c2c3c4519b850a36028ccc4611d1d465e31b8e00a32b02140438e10a327022c0cf9128a32301841c283bb028a1e4c8c7c83d0e79375e0458185030e028c0298dd6a31b018401e80e5225b01d405e912d0e29462e32a80bca313205c3a651878dc20834164404983f2021c25784a51d663b14024840b002946168718322a307098c13083950289452e8a58762848744cc8938242a30306ec0a2517f8336456a8bec03b00e945ee147807aa2f320f43b1517780ce01da8bac83f0e9145ce17c9171840e0b228b7c0ed080945b641e87b2a2d720fc3955169810e0bf48b3c0e922c544f689e8730a2cb075c3b1883d0ea9458e0eb9161817a457e8968754a2bb012c03d515b8dc24566046817ea25744ac0c4808b1b95455e37f871500e945560858154a2a7092c8a8c741102e1da28a7c14500ea453639e914b907a1c528a4c83f0e69451e249847ea28b012c03c5143894a1232865c091219545060308144a27f1d0c0fd913d849644ee385876aa273214c406c845101944d63709134848742cc768423b84760074121513783f6092a89ac113030544ce1919131817a44be3c0912d907a1ca2895c185030e06246f58dcb2253014c0515127898212f4892cebd099e3b1240fc20504c11c3e387881ea11b423436a512380a242d2890c0eb00f5447e0798076a23b1b84876c08d03051b6e2b1862321d9084635985670db5083e10782110d491c46388883aa2371acc376511982ce064a88bc6b70df5445636a86a90e1a20ca3c5c8450f15444635a91108e271c4c420c8410dc9444e42185b8a2230d941c7510f8d8e441a886c5bb10871fd4386c70d10861b9236bc6b10dad442635884fd0ace4422885c6bf0df54426098851ea19f16e43eb88450fe91e3637290cf0f19441e35886da905320a434247d9906e1f62882c38f00b208f2881c6b10c561b0c36c51018fde1fec3cf50ff8faa1f9e42887e6a1fb1f9c42888308daf18ac36b50fb8dc20f741ef8373058543e641b878ca1ef100c87ac345066a036a879c6990d16429a878c317058543be37b865f109e214440c50ed8daa13c62dc8835106e1fda273c4e7018e13c2875c6ad0aa613d4286407d80ce0a7403e50e98716043c09a448988361222267c091099e106c24850e78d6a0e32872c135005e08fa871c76321c320f43c043e18dc20f8286fc4d503a215042d547a5907a1e9286ec0c701ae07aa86dc7b921b3205c3a050d786ce0e3286ac0cd01a600d2869c6ab0bd243463728801219f20dc42342098412082c35250cd80da133c22a50cb89a212427cec0fb00f13e6e07981c903d13dfe7ce8f7f0a563e6a2dec59b0b79432607990c780ce01e2862d0b3217107ce085813683db07cc06181eca187191c37646df8d621b7a860c4cb09dd42fe31986c30db542f603380f5053201ea2a5c067053a01ea244c091099e12222a2c54b0d2a151285dc5cf0dd9170e2e186eca173365c2bd8d9aa1571b242a345ad8122105485545a98b5a035c2d450b7899213ba85ac06701ee01ea859c1cb0b9242c626585aea15f019c856c0f700f142ae24f84c7091142a626484548d1b1a6c34690a78b261bb2852c4790afe428e37287e721432144420509f86320b1284ec20d0581426e41987ff908a1ffa84cc2df212f1b943bd88211091425634d868d2127191c848c58b0dd9161e2d18587097e1bda847c4790b094236418908b90a2213a545ca8b07d2321a844c4ff0a0200d2328c64f0ca202f2843c59709f215fa664c55b0ac63322668ccd10aae337a36ac6a90da9) (q (ReplayFast.packedGroup 6 0x60406a80c301ae073c0e3801b021a380c2018def1b9a1bd40c88e071b52196419f80a2a53744d4947928d250a4a440868199223a100c06a80d7039e380c37a92999c0e4a563378658a5231b84344869d25220e3c5e852918dc230bc1d988cea51f1b84617839925191c4638887dc903f0c4c40f528d93662754344869d0dc23854200808d038e4a340c1810d071d4a3646783b313394a1e42987e9908a1fa241ac83710694a0e39880bca30f385489a8dfa8fcb1f943fd88588faf21143eb48cf92d6066e370819b24ee233c9419135250e3a046fd8061251a38bc0da928f01aa035c0e78ea1252239b416491870066396424882ff1d32022425e91a8a52303a404382fd25223a9432c865b226248242608e592527181474a5291898a4a52947d135250e37ec9468e2f036a018474088cf0dd21b840c1817f005e008c018810d035e4a44736928f25263a9494a84b9097e4a5e2488e98a52b0bf404391a8a527133407880daa51f3a0473682fd119e03642488e99251e0c6c9048e58a51f3a0473682fd010e4a3c7525291a26a37ec0da80610dc20f5416480a101b20bec18c848d1d4a3a64044928f897e46a2946c8cf250e4a3489a8dfb00c23a0437081c7030605fc8bf802f006204340c28dbb1bbe020c071804101321c8441f872b251e0b2406c82fb063212447528e99097e02f485981c31d414a3e37382f516e54a3674086e10806071c0c1817f22fe00bc08681851b76377c04180e300820264390883f0f060c8c17d82fd25170b247365287a26a4a1c944c69d0d220eaa870c76f21c20c8a942c6e125094a0e93b928925063832944c25b1c2a4a1e37083ff250b4a046425283a4ee09141ff9282919f1b9c047808b05ea233a941c6e1190a385434e869107524a0293fc0630dc244dc12591e91c2149de0cd927724fe3854941833725021a743489278a50749fc70a92770d3a1a441fa927916a94a061fa8c3ea4ff44d493f8337130949fe93f833b16e549fe34e8691075649dc3448c3f19ce0fd46fd839b1cb20a5436c8ea319d2185c67052778dc22d8419b8c84a4e7182c30784d70cb1066e0cd885aa4e30aec5e0c773105e1d9c8f3485b8dc2270a1b0c6bd0b3a1bea0cdd27106c2385489a8dfb00c20b2c1ea8e6d055e2f0472c91370ed61fc43a1869d0d220ec4630819b223a06c40e78ea10b42052a0cdc36124e2385489a8dfb00c20b2c1ea8e6d055e2f0472c91370ed61fc43a1819b0f421ec442d80ff028a05240e186bd0df52f0689a869d0d220eac5e083ff187d2f06344869d051a39241c68bc1044631ba938c36124e644d46fd927f24ee49c293fd135073637ea93dce99097e3a921eac08d0dc20f52938d1351bf6018404682cb0d121a443708e5924f63924147820505220a346c782c70db23a049378e6d01ce0b4403a8dbb0e2e067441f8ddf0e6a040493883b519d149ee04682cb0d121a743708217071a49ec88e80d5058a39b416a8dbb033a377c93ec385133949ee34e8689042e0e340868ddf070a2f8a93bc08d05961b841cd840107fe39640e38331051a45fc1628e491b760b5473652739c2a0d861fa836096af0c441ff43d5858e0b1401780d522390d865ab869d0d220d8489a83d486c30b2c3708e1124e6023c0fa82c683370f9c0cd8b5707ae0d841ad835724e644d404686890d3a1a4437083ab187e2f04200838f038e04340c1527385961b84708808f058e0b1400e8033040e083406280d905f60c4418c84911c1638347098e251c3a0b6c031824b011212fc6d5876b014e1fc424987cb0902102c2578e1696af49cc1fa927705961a743488b5707fe49e461f4b578d121a74348828d05360ea436c8e23187e31d41a18b570c2e31ba93bc2cb0d121a743488e0b05aa36ac1c6927724f3096c1d45277987e2f04200838523263742939c3f5226a1a7434883d5875626ca1b1c1c722fd066e1f383d307aa0d8c1ad8357055e49cc0cd5275859a382a14cc04b01d6431a0cdc2cb1c2a363c14c8dbb226a37ec07591f9033638bc0da819d1bbe01840a2873d0e8220f440b87330ed249c489b80451cb20a3c724429985aa0b4472482991d0149ce70a92751c5e071c8bf8dbb01be49ca93ac0e524e544d60e69134a4e749bc02f82cb00ea1c5438b883d107e1d8c39a91371cb249c46dd82d505a239241468e80a4e30234370819d1bbe048c0c2817f0302030c00d80a2833b0234370819ca4df02343708039007636ec6ef819d821a06740c0526d86b60fd41e9519381da464a3ccc4af014d1c4e3898798a4d7384431b8e1ca4d3013c85a526784da3982932c26d1c1942e685c8d80a4c70a1c76652618d321a4432c862d0c1d497e26680daa4bb0bf417f8e54a4b313642d751cd80c2496417e9131239a3ae46cd925b88c23b3292ccd8b24af39f42308e70a39b130425e8d93239a3ad292ac04d216948b626084bd2459494e13d8e40a4a303ac8fc512981860324894524fa49e49446d381871b5549460c881891ba1493e6e98e09031a36b2926c0e91b5945ae05e916b0ee148de41e876ea43348dc90c8db480fb013c03e524b8b8a15228e6d1cd2441492673b84cf1ce1491e24692210926491601c809aa48707ec1295241817a468489b523f905e1d9a91ec1451bed48ee07380e31af548e6132826f1b0948de16d82d11c85) (ReplayFast.packedGroup 6 0x35c0648e99099e124474a840723a9490e96b824502be466c9218637260b0e647365243848a017c8eb91e90c0a0e6474a51e987323a92124c6050bea392c1418eba848b02d40af919b226a37d496b8df70492380431b82451c0d092606b80c9099e12446ff841508b637f2122c6050bea38142308dfe816b071c0e791350362035402f80b5049237bc6fd8e0301ca0c2c9808245260a02f4396882f0ece457c1348df125aa490c6fb515f81aa03243709137049647a46fb4245a26a09246fd830b038e37bc07280b50d3a1a4412283b100be100c6fc826f11e611da124c1c700de09248af931381ca487c716515f849202d40e380d500be457c13782691c5a4bac97b88170e821d6c123515f816a06c48af830b15d9453e06a80c90dc244dc12591e91c552bb602f91bd0fe21dac125800f000a453a124c0b5039e06c406a80c900be1b84124915f06164c4c57691bd0fe21dac89b824b23d239ea8dec05f0e3a1d0c8de53138492457c18580b5038e06c406a805f01ca037c6d6819d05ce374c71581012623467489b4aed8492457c18580b500be2bb440b876904a14be6262912695db09248af80b515da4be498851a1a3420942988c1c701ae035437a930fa52a38fa576c75b0e8209248af80b5226a1a7434882450762071c06b80d515da1bd461c82470686196471f515f816a071c0e781b10192017c370926f1c5e3a8407280750e2a1c6441e882f0e7a1d640a2814b01fe16748af530d9c6a133c71952f98eb61d040d880c900be1b840a2814b01fe165c8afc181030a0762124c0d50186098c987834f038e09a413b92f9039e09248af930d1c9e394437a866d1ca54c3e0e3826304d209dc97c81cf01ae0354124915f261a390c72783d5067e196437a8e52a61b073c96a8e7b1cfa4c34336930aa61b4b5406b80d50cb24c2e37a8e7ea613205c3d552ff9c564b5471352f98186035407280df1c4e38f46d682eb254319dc1a5515f816a071c0e780d701aa017c97b88170e821d6c1238e3b1c7a1bd49708e3e848f06c4064805f0dc2091a124c0b5038e06c4064805f0dc238bc72480e525aa39b497b88170e821d6c123c14503ae03fc97f40b582be466c0e381cf0362035c06a80c900be091c1d080b51c5e3a84137826904ee09240728e811c923a8c96a8e6d010e19dc32c8ea5098a18dc05e8e990e5a133c248882f1d2a101c3db91d491ff02f48af81dc848f071c89a805f0dc237bc6fd80e50616091c20192fb04de11dc1fa88fe88ef44d46fd81cf1c064c040d880d5017a1ca441e87810656196c9504247a26a4be46d48039039e380c9808dfb0616071c6f780e50362017c06a9305017a1cac41f87010e5220f43aa87150e3e057c8cd80c90dc201d4123847703024c1e0c281d688ef44d40e38def01ae032401880ff021a124400a8dcd1c0211dc0c8809aa5f344d40e78e03260237ec18581c71bde03940d8805f01aa4c1405e8729107a1d5438a819d1b9a00ec03a82691be24be49575305810e020c6fb930385ce36a2980c4bd098238042678dfe816b071c06a80c900be1b841d0926f1c5e039403a87150e2e20f441f87290e7a1c8497e80b505fe0c147408e6d07aa0b9c16482cb1b7600bc04c92ff830a060297ec1c71c5e03940e78ea10362017c97e8ddf0202051c2978e95099e3a6404484bd01794bf60e38e2f01ca073c75081b101ae032402f86e1033a04346dd81810106061405e84bd0982491c74c52fb9d020e846fc52f9830a071c89a81b103ae37ba97bc30503f64bca97ac741102e4bce3b48252a5e304140dd8087079a0e840b792cf23561d2a977c731056a4bb63f88776a5d71b847238e6b011e45c2972d2e51c494b5610392d4a5d314ec30952e780d2074429c8156a5cb0f3473f52df837a021496f52e3840e0bd23dec7af0f790b9e04586e105ce0b12970c66d0cb14b7e1fd816f0f5a1fc43a751fda3fa02f296ec72b01790d8e07280df1c520d8c6d952db8206040470691351be94b6673583cd1d014b5e04792aca5ab1b8404782e5058d48d691a81d6a4e71a643489272a5a70f340b752d181860d1a967c10502894b361e682b4a59713e42cb8580a59301ac40f52c7810e0ad2947d28f017905fe04686e90dc20c4c1a380c301de05fc962d11d021a06ba961c6e70dc20be417b92c186220b22956c6e125591e6e422879aa57f017c07281b503ae0514954d1ab0eb14a2640b8774a337233c89a92892519233e46792bf1c26466c9548dd1119e098c92a52bfa55237444678263257e019c02680f500f54afe6c089d51c2a233c95f84010516388c2fa8e250dea42cc71052bfa51a4af634e869107514aee15b92b981324ade3bb92b58fe21c9a959ce0b256303bc1758346a55f022c07782eb24154ab610683170591253e4f88121129d4aa608f92a9119e098c3448691133a0ee41c28a1d1c161b6403e8d8104e6383410285f9047e386402e92ab88b6385a954c6890d3a0e3a953c1d508014a963bb801525471fc438452a1a26a035c0e786591c061bd4703529f8626098294dc01b009606bc0c05161a2c2076a947c8170e5d4a36947928d07ea26ca948c0c3019e01da947d28d250a1b84483928f253637b4948810b02aa07240e88e210dea3894201929d862a133494a529ba51e1b84484928d250a44d494d8a7702fe))) (q (ReplayFast.packedGroup 6 0x1d2122c0b5049e091470a8105257e061492142458362093c392836301ca075406a80c900be1b841858aed04c609a413b864f058a4bcc08292cf257e1cfc0c28189105e09143d4840307f60f346da92af1c854bce05a80d50186384c9508e228c9f1c940d8824f01ca0c2c576826906c6050434e8691076202d406b80d50d32193c8cd8e131c164b54122833f0cb2389493584cf0c25193e0d880e506162bb413481d501ae035402f8085020a4b3c95f87410e7e205c41782450e5e1ea4201833f017a0fec32c83cd02ce1ecc630864f18c51c9612781d5028202d40e980e50362035402f8e0d1cb204149678725257e1cfc6d98185030e20bc6ec87a922524bcc72a830725fb0f341fd424f8736093a97bc0d701aa18ac32c52f38596017c17382e91cae3904180827b007a0c8c03a92dba4661e12392c0b51c1a021407281b101aa032402f86e10312075c945875b079a205c72a8725058a0b2c01c8098a517041404291eb02dd491606a80c90dc207d40fd928aa48707540a080b503a6490c749845b08ca3a5474f85370b8a16a2921c0b51c2a041404281d50282074c07281b101ae030c02f9243028e1cf441e871f0eaa4b6c0ec85b509d2124c25792451b754b6e06180c9030e06246ef8dbb00a64ace25780a4a487035c06785270b52171474f852b1d2a104c22a51eb8e961d24417883f0e7e1d5c0a391ad83b2149c2da85a8849f0e6472c4247807247aa122c0e5016a06c406180d506c6091470982471c164b54708830515da098c13b834f0cee388a123c0e50362017c13481f7237a1fc43b5824e848b06c41b1824501ca017c967873d0e8220f440b87150ed2091c6dc91ad007209a403a436381ca09bc17f8aec848f017c0d892cf0e82205c3b4873d107a1c5438f824501ca0d8c12380e50186035402f826304d209dc1a3834f0596490c979830d0f6619b473e92d51ca1490e04280d501921b840fa8005059236d48f5c18901311ece73f92d51ca50d8e02f81b1259e1d0440b92f6848b06c406a805f048a4b3c39e8741107a205c38a876906c6098c1378269235a0b9c95887b31c8546b606a92eb0f6707ec182825286c7039402f824780ea0014127424581ca02d40d880d5048a2bb417f83051c260b9c7084245816a0354131826f04d24acc70940b58362035c06a80c90dc2073c0e380b5048a1ecc1238e651c524bf472a83d505920b2c0178033030212440c28e6101124c3c1b181d7257e1d6c96d88171bb21c940ce80991b65091e06b80c925ae4c9c8d69243048d46b60438083011236d4158d1431ced091e96b81c70362017c1588e6d1c5603948d68247017946b696b80d701aa0c3c1808e7f0f734a547354247848a071c96b8e2b01ca1ecc12342b1a3d61ecc12281b100be0ac4001926f028a0c1c8d642b1a3d64c9c3d982450362035c064805f0dc20ac40c0803101fe12440a28741102e1cbc3dc80bd060e0c2474c8ea50c0a475c74a51eb838e01bc072921f01be47ac71642b1838e01bc158931305624cd40c293270f6609140e381b100be02f4394872d266220f4417932b0eaa1cfc168814b265e38b299ac30705fa3a02158c185264e06c406b80d500be0ac48f59331017a0c1c1849333a52a3a92998c7b3048a071c0d8805f0e521cb441e882f0eaa1cfc0a2814b02024cb4997c59d03b14cb66d6819d1ba547ae0af919b038e035c06a80e51b5a450c8f58e34856306140af919b038e06c402f80df26560b2c15880bd0e5220f438a807504c610040bf532b81be4c9c3d982450362017c04c87230e4220bc41f873f0e56052c05e852f26530c1c1848e950c0a3a92993d2d70f6609140e381cf0362017c7508e3b1cf603940438307264e02f4123c7290e5a20f441787550e7e091a993c1cf01ae032499093259d82133c991c4911d72105422d8eac8f6709140e787b307323a82990c4bb097e3ae43028ed0a63f18dc76047b3816a071c0d880d701aa032402f86e10f660d8c72c8e29245a4c3c97e8e5507aa0b24165802f0066081c0c084911c8206147308089263e20fc39080991b660b9c72b830104f644ca98fc75703ad4bf605a930f245a091472c836302be466c0d880d701aa017c0438307017a1ca4396883d105e1c543db92fd1cc218dc734865923ae39742f98e6700ea0a2498ec66f1cad4c3e01c803b1b6606746ec52fd816a035c06484cf0922397420a845b1cb51ece06b80c90f66490e25e84c50982449c30285f51d6a3aec246849f239b119c75347b3a5ae09140e3805f24861ecc3db87b9107a20bc40b871f0e2a1cb43a091cd007a4c3c7178e6d25fa039418480751d4a0a0c2fa8ea2a6370c3c73f530f873209128f5c637261d473612291cd073239228e6c24525ae4c1492187b9102e1d043db882f0e5a1ecc41e87150e3e0e540af919b038e073c0d880d701aa033c037820504c2098c146829123d64c54044863723d21964302865b073238bc97e8e8101ca0ac48e65319a5ae1b9c32d86790c0a39c47428e95060e4c5e073832aa3d709140af919b039e44d406b80d501921a6434886e10d36133c24684910a9a182424980310cb206048f58185228614bc6df808301be491298ac3991d3147ae37386890d221b6406b80c90dc212348a184e105ea15d450089bd12fa0acc8f55243848a017c921839923ab) (q (ReplayFast.packedGroup 6 0x3a3a9a2c4bd09823a6498ec4cf1d291c9606b80d500e21964392830b05fe19bc740472581ae035403886591cb20c0498e407180e21046208830d061e3962208ce6906163a92038c4110486072412280b503620354064805f0dc201c47348e251c7e3a947689127010a02f4394883d0e2a1c9473f82c9040e193c72952ff8686100a392c0b51c4a02140d8805f224e02f4395883f0ee21d2406b80c301920f340fd82b5059644ac0b9857b1d8a133c2488ebd082a091e22d8eb280e3104412280b500e239947508e21048e39ec1e68725097e130c8e1d1c31d811c961238e7b03f602d471080850362035c064805f017a1cac41f8771057618dc9924247816a388404281b101ae0354064805f0dc20b2401981f5040e12447278ec104d212fc99d40718822091c03892ff0e4a03549a3934504de09a497553478dea49129a2c4c50362017c99ec08526754c0e2bd8e86a5ff02d437a8e1480e3091c26280b50362021c0388e0d1c2607ec137933c848f131420880b501ae0324123919b1c1a4bfc93584cf09223864980c41525554bfe05a81b101aa032402f86e105920b9c96a81f51b56382c04192f384d24cea123c2430392091c37a8e2e848f131420881b100be021405e80710e5220f438f86f5010a035406486e11cda0b1417382cb048e36ea94cc6f51cd936f6737845b249101c626284110362017c04280bd0e5a20bc3b3872b107e1f1c394883d0e3e090c0e480d701924a64267848d0922124c20a914325e636f40388dbf0312491a6dec0851cb636cc01f8189013501c6042805f23ce01c422d91ff1b794bce71992e188b638c294cc085098a1b8437a8d751d3215ec93fc6371932477e24283c7079e103e377840e868f1b841a38e2ea27f18dc64c44118486072412280b501aa1b8407280e701be38247178e3b1c7e38b46d682e7228638ac1a3ce35079a18dc2bd8c988487091412180b503620354064805f0dc237b46fa8e03010a0d1c98084111bee0b241038df104d244fc703830d2676039c06f93031bf144fe12180b51bda091470180c901ae1b8406a84111bee0b246fa82071be209a49808347010a06c402f865922be4cec1858dfa8823090c1228e03260237d41a380b51bda02140d880d701aa017c18284111c0e196489f824d0ed61fc439880bd22bf039c3378df8a27f09bc13b8df922be3812208c243048a380c37a8dfa881f103c20890a0848b090c0e88df5048a09bc6fc82771c0a457c05a8ded1bf609a46f892d51bee0f341a380850616072c6f780e50362017c89f8e070d321a4415d87710c2620fc267872b1c0212fc05e513f83a2090c6fa824504de37e413b8e0522be09a46f892d5227e37da8afc0d701aa4b8289fc6990d22381c3098637099e3802122c24303a237d41a38dfb0616017c122824c868f035406486e103ea07ec1648df6848b017c12181d11bf602d46f68df5039637bc0728245010a0c2c34e8691076206c406b80d50ed61d8c3f8883d0e621e041a392fb08060cac942865b0ca21964703434783a2090c0e58def01ca02d46f680851bea37ec18581b100be1dac3f88731017a1d9c41787730e4e035c06a83471bee07ec1e682bb0caa4a621a3c0b503a237b404281cb1bde039406a80c90dc20b1417382cb048e36a2122c085061606c406b80d501921b848af876b0ec61d9c3f8883d105e1cc43c087a9017a0fec1e68df705920b1401982cb09220c8c7008df9097e4a62121c1b101aa017c34e86910282091497991df06160e841d8827324fe090c97f80df227e072c1a3914f1b5a1d9c173882f1c564d0e3d492fca27f0e841858141016a06c406a805f03a64d0c7468dc505ce4b3c89f8e7aa68704141d0830b00be0944989c1b10ed61fc43a1814d0b3a168499381e118b94bfe1d08273061606c457651dd897e130c9864243848a4bcc8ef83a102821a7434883b104e649fc185805f063e039c8718243068e47747684347874209cc93f81cb08060d1a8eec08506161b848ee8e7b079a30b461792ff15d147760d880d701aa032437082c9058a00cc1658491226612fc760424380be0c2c1d0827301ce438c93f8085016a06c406a80c923ba4c4c37a86e104864b9498bc2cb0589438e06b80d50cb2196c8718250a4ff0c2c05a80d701aa0324995927f0ec620f43c086f51c4a196432d9341262e384a9a0c0d701aa4a528efd2f304e602d48ef8e14a67f18dc736533d861a017c073933b817a1cb4417876704994ce617f80d701aa196432d824d21c7438c1955337859238aa999c1cb1c5d477e979839b23bd209e42288270d09477e92281b100be477c06b80d505fe0c349998e80a3bb017c0d891dd229d4cc60738aeca5ff06c406b80d504a21dac3f88731017a11ec32a8ec11da2133c93052b581324ad43b54347810a0e8418581b10186035402f81cb259e1d0440b87690eea453c131826f04d238b497f834703f60f34997c2cb05694cae71081cb1c114c4e37089a2a5e7091471481cb1cca48b406a81411cb21a7434883b1016a383404281b101ae032402f86e125e639a432c865b2626395416482c500660b2c2488e610af64c9c19f8e5701ce0c0419453278dc230e41fa8c7ea62702d470681411cb20f3434e869107621b841cc89a2a5e7091471481cb1cca1c9637a8e588c9f017c134824f807a) (ReplayFast.packedGroup 6 0x450c75281cb03a2372c1e68e3f1c0e062494552e58a4e4a5e0828146a4b7124473b51df88c2388a8b4d34104853a3e9998ea08487090c7408071048645a48e58e910bea181474784611d0945a603892d7048639ac18380b51c260f346b991950362017c37080bd0e5620fc3a4877122d23a142678e870c0a3a4431b8c9905760ae4378857d001e080c100816f23ab0fbc85051cd860e0f34008801302ea11f415d5169816a01c496b9195048639ac18381b100be02f48cc872d105e1cfc05a82431c2601c40d8805f0bea3a4437a8e8d03a237e4893c10507320512882c6f51d19090e05a807125ae46540d880d701aa032402f91050cb217d4302865b224e0c0412181c9039645a405e872d105e1edc8e684611d9a38148eb852f1d86112c2038490a39b02d403892d7232a0c040d8805f017a1cac41f874901ae386475c8e711bfe3aec1e68105051205d4898857b05a2488475a5169a2d23ae475d84bd239a3ad28b4c4c124b5090e88280710bea18141218e3d08c238ca893d34f220b090c05a807125ae46540d8805f048a44149998e2f1c2a35d47528e6d1d4207245848dfb017a04143958725107e18dc2bd87490f8e477c0ba510580e24b5c1228243016a1b848938b0922d238247158403079a321431b9104961312fc584516983960724121807125ae091489380b5232a06c402f80bd0e5e205c3d586f5265639ec70183cd07320fea893c0b500e24b5c8ca81b100be38fc97281c90396381c7689127017a1cbc40b87ab23d20fea882c0d701921bd467381cb1c6a133c2488e33082a4b82673c0d701924c92584d1dd098a130c0e591c2960f133c760472583624d1405e872d105e1edc8ea465180e24b5c73680b5232a035c064805f007a07e400a82b7080e18dc94b4243848601c406b80d50cb2075420187250ca24b5c12280b5232a06c402f86e70dc22c245838e251cfe4b949868c7f190a0bd41428ce722652c1e05a807125ae46540d8805f160d2c2605a807125ae46540d8805f1d4a2c1e32982852265194606b80d50cb201c496b83210ca23a94736865d16120b3475182911c91194619080710ca22c1c12d92848ca30b2c06b80d50cb201c496b80b50362030c02f86e10ca231fc3268e251cfe44ac1688dcb22d2339e8a1847b1d89194619080d701aa196405a807125ae46540d8805f25ca0acc328865d16121ca473e8291107a390c38a824e8e4b075403880d701aa090c32c840325ae02d4370872519ae321c67382b31cfe384473686f502da059c1fa8e7b03a24afc6fb472580e24b5c06b80d50486196412281d5080602d40d8805f232a1b841948c8719ce19549728ea48487075405a807125ae46540d8805f0dce196c88282430cf2100c122872505960bd48a185f9065247c68f88ebd09763b126ebcea103a237ea392c65b03aa02d403892d7232a06c402f86e926a21c946eb81d1012606ac9a982d126aa490c6fd53558dc24c345b983290caa38929a9c0b503a201c496b81b100be38447368df70312041494583f5257d4d4602f803d04f64d6403a4dd780e24b5c05a81b10186017c39281d126a237c47248e0b1b62375c72183cd25154d4603880d5019e1a74348820505220eac13047259c9e0a4439247898e5202f2121c0710bea01bc3c4935126a60b4416580710bea181432d80b525ae46540d8805f26b64d5475d82431b9212ec8a18ec2a6b74d4c17e865b26b31c64417878506554d5e8a18e98a6ab030c064805f08ce01d42308ea7006e1e646df535380e2495e30285f525ae495a9a8c6e700e217d4302865b016a4b5c8ca81b100be4d4417a914326a639f47388e77051212ec1229130a6a71b9c03892d726a20bd48a186050cb602d48ca81b100be0bf49a98e191c3a12ec194535385fa1b9c03885f525ae4d4417a91430c0a196c0ea80b5232a06c402f86e108064d3c1e6832918fe321423d8ec308c23ad29a8c0710bea075496b80b50dc2100c9a78b5b07ea2d2412d8ac50512388c9868e7ca69f01c49a4c6050bea3a8c2308e94a61b0f345ad510580e2441426284bd0982449c2fa86051d6a3aec8e6c5ad2399441632d80b500e24b5c8ca81b100be0914142912e8e4b1a2434e8205220a08ea122d335060239b2121d2d71cfa0bf48974071816a06c406b80d500be091412181c900e2196432d8725261a38347148e65245a021407280bd0e5220f43c093491cae0cac144866b1ccd4d2606b80d5252a01c2986c0d500e2090c0e482450192017c370930d1c7603949a493411d1a4ce40fa81fb059239ea986c72501ae035412181c9016a06c4064805f0dc24d249868e0901ca47049a382c9006607d4248933b011238729a3d1951c2207ec99d51c1897a13048e0530da6921c9406b80d500e2196412181c90362017c0429347266e4d3499d84bd09824c329a6c0e70cde38b299bc0d501921b840fa81fb266d4d1e04293490e4a035c06a80710cb206c4064805f0d321a4437080e5268e18543078447099e4d340fa800503f60b2492484bd22594d3632d933b049a12f43b1883d0cde1e041958e86a68f039404293490e4a035c06a80710cb2196c0d8805f26824d349a3912f817a44bc195534d81aa032437084bd09824d2c99c81f503f60b24924534b9d1e17cc742534984de09dc9a3c0d701aa01c432c93410cd6)))) (q (q (ReplayFast.packedGroup 6 0x4c960a08071161245a4038824302823a3c02480b525ae46540d8805f017a1cac41f87c70ee21d248ca81b1264a05cc0b8801126420f3474a8ea5099e4d4474c53258362030c0648185264244ac9928e951c5e133c0c381891d32377c6dd863700a6120c24980a4a64b1b841e68de11932133c98fc6f5263d44ae71f8ea522560f341658175001e0ad2990d3611cd901260a08243016a01c496b91950362017c02481c90396194458481631d1e0f3405e872b107e1d243b8916902da133c2388725264204140b75321a5164b4e37a8ec0a5170f3431b857b0afa0ae415d8d770de20fbc9ad47259c0615ec70044719da215ec892416d9d7a1bd475c4049828201c40d8872503a20124584816d1bae0924267860524f60f348f5919708e147ae70384bf1c01465e02f928a849307440a080b500e24b5c8ca81b100be38cc6ff8249020a47aa6ebd2d71ce218149594b09a6524b5c7368e710c0a449a0b6c0490e4a07440a080b500e24b5c8ca81b100be02f4395883f0e921dc412484cf0c0a1c0c0b6816f001e041415d91971c0d05b639280490e061cb4417873f0e5220f43aa8595036205b41e68dd71c5d1c0e394883d0eaa01c496b93411c5509266ff8e711d2a041496940498e4a07441249169009211c65848e3e809301c496b8141256602ec0b28167030a090c05a91950362035c06180cf00be061c0c48049097e48847008de51b823ad495791291c9a0b2c01e81f9056a1dcc41787030e7e005467384070a4e1152024c189017605940b386e1224a44ac6e5847b08e20b2c1758c8d0572394c0248773105e1c0a959d249097e39fa124c72503a201c496b82492566471e89391c6a5671c940e8824902ce06140a08243016a01c496b91950362030c064805f017a1ca4395872d107a20fc41787550e921dc43e3873f1bd2378426792b31c7e4ccc71a91cd0c6e120415c8493012e0b2c0548daca56705940b3818503a2090c05a807125ae46540d8818703124acc67385270b524c162da81dca56737346d492af265537860c28e33030e06246f08dbf255e44a49598e4a9bd302d403892d7232a06c402f80bd0e5a20bc39f8df7260a4b3a124c1850282090c05a807125ae46540d886051c6637fc7388e9503120c1c6df92af04924634725472580e2090c0a08e8f25ae058c05a91950362017c32883cd060e02f46f4872b107e1d243b8916902de003c15d87251d723b44267931e8e4b05043924e8f81ae035494a92f91d724c845834de9830a01c496b814102c6194418383cd016a46540d8805f017a1cac41f877122d23a3c75c8ed11c76133c0c381891d8237a46e2863722520b2c15c4e8f8ca21c962bd86f52249194674a8ea1099e093e2bd8e9882c749242bd8e7a82834d74127916900e24b5c3708e8f02c6050464c8e6d1d4a1c940e9c6371d31050674781630282093c0d8805f0ca2074c999928b1bf5074e74781d2a35b04146fb46519d1e05943284e8f8282093c8b4844700e24b5c348869b03aa072c7478e6d1d4a1c946fd854d0a5e3a6431b857b1a55058e0b1824f264a45a405a807125ae46540d8805f235a4d940a0824f016a01c496b919503621cac41f874902e204146fd51ad82c6093c9929169016a01c496b91950362017c0b691ad26cb02f48e3ce6d06123a928d6c24f03621ca4396883d105e1d5439f81d30b2a4ccc6ebcdd7235a339a0e9c141016a074a0a0c24f264a45a405a807125ae46540d8805f0282375c7368ea5061202f4395883f0f8e1c948e38e988e4b093c06b80c90922116c20a8e9282c7093c8b48447016a01c496b919500be1a4434d816702c619440ea81c903963a3c6fd854d1cda3a9429783091a5618dc39253638a5e051a328c185049e4c948b48243016a01c496b91950362017c7368ea51c5e0c240c38189017a377c6dd872b255e44a441f8e4905961c043b88650a6c34b8473f535f851a0eac40f535da2d202d406b80c926b24c04248532f89261232995cdf71b5237c489492b383f24cba673c05f028d093e05a807125ae465499281b100be45a489380bd0e5220f43aa8ce726b2093c73f931b1c564cac9a0807125ae06140c38ddb00a64acc6fe424fa2d2339c9ac80b500e24b5c8ca93250362017c89380bd0e5620fc3b883cd049e0ad4165935c849f45a46739359079a02d403892d7232a4c940d8805f224e02f439788170f561ca441e87150486035406781f526be1184127535fa5ae449c130839507f54d768b480b500e24b5c8ca93250362017c89380bd0e5220f438a84470486030c06a86990d221184127834b1ca319dc304424f80be098c1468295049e39429adc203040242829acc07125ae02d49aad19b24d638929a9cdc11b9615ec9a8c63709094ace06180c925654d3e1e583c321414d060d881d6a65701c496b8e2b016a38440d88db50312075a98dc1cb25c31bd473d5127860e4c6a673c07125ae035c064846f091a127c8a1849319ce37f622d8e6e99cf45a4673845b0dea3aca673cdfd0396339a6fed2e1060e4c9405a807125ae465402f8dfd03a23884756932b1b8937f61839325016a01c496b919500be449c6fe8da91bda4cae01f91fea24f02d403892d7232a4c940d8805f060e02f4396882f0e7e449c9555325a2d2111c03892d7016a06c402f84c3098247c47128e7f1da2) (q (ReplayFast.packedGroup 6 0xb1416482cb0066081c2478e530926129401e809d1b953256010857b1d8a1bd474c48c38dea3b12381c3971cc1008638180210122133c2699322916f48cc3b947058122134c248802702d705ac32c40218e060084042805f1d821c1417d831506360c647468e651d4239ec07381fb04de06f445b847b24e122de02f933a8e0b13343818ec10042021402486590cde19ac74681411d9a39ec38282fd0512039c02f84611d72181473281fb23ce4cec3b3847b105e1dcc15d4705837a3a82381c70306320c6c18a82fb01b2032c2bd81bf010a230c267848d2286127c64a8e8f00be1c1472e88b71d091c1602f84c10e0a396a747c0e701be36e272dc05f0ece116c72d8e831bd307ec6dec26f049932562bd8dbc91870c6418d831505f6017c73b8e871cc2039c45bc26f03f6168c99d47038af6012438184cd0cb237a474c47038af6008402484cd0cb219bc3358141118637a4294c049099a196433781410cd61b8474385291d860a2438180db00d601b493088b68e073a1c37386e10e05230e2bd924908c239f20a0c6e1011e0b2401281408e07022c6e082f505a2230a294ce871cee1b9c37080fb01e2100c1a3cdc105ea093e168930c82d70244381848c82831b9c370808f058a0b2406d8207068d00860a0802101a23252010cea10dc20f342948e7b004a0084164414182ce05ac042805f0282093c17d83150632103c73693451d02037c01c82d123fa0262127c4cd009219641278de98122123424884e5192f009c06d424f849e05062bd86e1079a05040128021004e034406982c924b53256750852980921b9c37083cd1cf6023c18c82c50592081c26685288f7344f405e470389ca036a0a0c57b00921b9c37083cd0282058c0478319058a0b2410382491d6a1324294c65901b619bc1a3c0f105f1092637081d3811e0c64164803309a612420a0c3cd0af6059c0b580850092017c22384c1028203ec26680b51cee0ac4048848d01be00e406d849301360bec8fe41418982111c2bd808500be133405a8e771c560ac4048848d01ca00e424991ff05f60c043dc40b5899a1a64348808f255a0c64038c6590cd6183a024c0d501ae02d402480e701be01c47098dab22864a549ac40718092037c073807101ae0354370814103960d1c9108249079e37a40e98ea11d823b441e6913e83a737a4124804901be035c1a392210dc23a3c64c85290dea074a294c2490dc23a3c06a80d700e201240738347079e05040e48e070e063254294859d1d96174464b4703836202d403892d7232a09240a081c91bd2035406b804901ce0d1c1e787030e9620bc39f8e07020a017c8afc527028d3a3e6f480d501ae01c402480e7068e0f3c12480df244205040e581c90d221a6c1e68dfb1d4a3a6431b8e8f0a8e486c74f4e8f8282035c038804901ce37a41e680df1b764b5c96c80c30ba213a427784af0cee3a4c2338ea29bd3035406b80710092039c1a383cf25ae39fc0a0931b1cd90f3e32c86050cde3a12124c04901be035c1a392210282072c07380d50ca2092423892d3068e05040e580d501ae01c402480e701be092423892d702c619441e686e10c6e270a124c2490cb10d1e0a081cb0392012406f807125ae1a44370869b088e15341a383cf26423a3c1e68c99192a44ac31b8de9191944ae768852f1c0d3a3e34d8691088e15347508dfb1d4a36ec297914303a634aa1e7c3470282072c02480df01ce103c6f48c8d0af60f3c7464de99bc21bd48a18dc49bc3450c6e54c8da5a63b121e7c07125ae012406f814103960ac420783cd03920f3c0828347016202d48ca80d5081a15ec7688dc50c6e090c727828d255e077c958440f9d4236ec2bd9356879f1c948a18da8856339ec6da857b05610d1e34d814103961a440e484470a9a0124073807125ae035c06a86e10cb2457c1a3866f25b23a342978c94868f012407380d701aa19640a081cb01be09263378db91d1a450c98141418092039406f8dad228638d403892d71c56050471f86370dc238bc12483cd081632647188475095e3232124c04901ca037c6d691431c6a01c496b8e2b028238fc31b80e71c5a02c405a9195019e1a743488e2f068e0f3471d81d11bde0414121935f1c4d090e02f803d03f24a9415d41418092039406b80d5269a1962024c071016a05040248e19099e18149ac40498282090c05a807125ae46540d8805f009209240e481cb16123a3c05e872b107e1d243b887c71bc218141e781711bd246b21e7cde1099e4c84381932b020a05d41f483cd079e35d47508e99081e4d42381ce070e063a926f0cdff1ce23a54381c105079a05d2124c049028202d403892d7232a06c402f86e1264a074458491691bc2092426787031bd21d2441f872b017a47ac93d83cd1932465c32a8e3e9bd305c40b98105079a37ea381c07102822c2405a92d7232a06c402f92b30e0602f26f0d169264a07440248141016a01c496b91950362035c02f86e11bd2378489584cf23d649ec08283cd193205d432a874b105e1cfc8f492cea25738cc8f88189244137860c28de922d201c40a09325161207440248243016a4b5c8ca81b10186017c05e872b107e1d243b887c722563784267932b020a05d41e692431c5d4cae6fd8e01265347349a84de19d2a0f346f04de9a2d201c40a093251612074496b92b31bd1) (ReplayFast.packedGroup 6 0x1f1c3b88749004201241248201040616bc6b4c45f0b8a3afa101c4cb004108061e68307037a0214370857d239a18dc24082bb12120ae4249800f03f2080c10082cb0de205bc0c283ef012e42846b48d6f00aa02aa124c0d1079a4b941248ec5063614a2972d2e501a20c1c04281bd00be02f4396882f0ece09247308e8704de4c8e1cb9136a5cb03441e692e5062609242948ec4a5cb111c01086990d22092476284d924870c5432c91b78cda183a124c0d1060e02140de805f017a1cb441787b70e5620fc3b88749004247341244ecb8b8a117c76542498092017c99742478b66149c22540d1837a008404286e101a211bc04884cf09a21234248849300661054921840f255a092416482c706220b2c12391251cba3a14753826f007e48848db9356848f133c2618246a487012426885b30a4e02442488415080e009c01984cf00be1b8420792ad04920b242088311017a1cb441787b7048e11d49ac8e5c88eb017c225440f89a211bc207924881a306f4010804924b64c8c06884c323e212fc959806d239e023c95691eb216648bc1d08e3506c63a1c188934c81a34c8c18781bd00420214024805f017a1cb4417873f01a24b5c23a8e71239e13546de8df688eb4b5c265840f809216bc22f924281a34c8c18781bd00424c942078475004206f4187808500be02f4396882f0e7e0344930c04900be39748e784d51bea36f697285b281a3023c187805f017a1cb4417873f0e5220f43c080490dc236f406880d90b66149c9ac91cf26b609bc930935d858e0b2c19152618e5a20bc3b3805f24c14d6e02f92fb029637e29acc08f0e5a20bc3b38729107a1e04187804900be1b84742826f26ae0b2c163802f03ea092c1ca83a102aa37fa9abc30f064536f604780490dc20b240fa8dbd09aa05026dec72d105e1d9c187805f1b7a3a1223ac08f061e02140de805f017a1cb441787670f6e012437084751cc23a1c137824d04a207d4009839507420b242258e0101a2149c0ad4475810a103402f80bd0e5a20bc3db8049265d103e047808500be02f401080490dc20c4496a82e7058a0b24165802503ea103c9a684751d694d3626a8db181fa036a23ac72b107e1c04394883d0e3e021402f8e4b1b7e00f423a440f810a017c05e872b107e1c04394883d0e3e36c401e92f31cc236cc206840ea5e7017c9794db18e5620fc3808729107a1c7c042805f1c9a36c42068039081f103c04c5325861e02140de805f017a1cb441787b7009239dc72a93411ce2473c26a93251bed4d06024805f081a4cbe2258527099616ca991c02124b6012434e86910dc239fc762808f255a39a499191f108f6473c1d88e07216604141d08e3f185e059c95f53239cfe023c9568e69082206f4042804926463af48e784d51c0e4c962d981050742149c91553238092117c76584cb0b8a16ba3d9c72d105e1d9c73f808f255a39a4208804900be1b843d9831104d207dc164824b004a00bc1ca83a102aa381a92dd257009213640de916924e2496c95891cf251639547358df7263709bc981c3a115d94ac68cb80b51ce1465e22384bb232d49c6180830b1cad496e0249169037a021402f80bd0e5a20bc3db876724b649c4952c4d90b66149c0de8085239e4a2c72a8c951bed4a2e18c8140a4e3017c3708e5d1ce23a140478319059209bc930c1f50499496e02484d90b66149c02f91e32435490e2e28e78a437111c8cbc0b51ced45a626c8ead862a4a5264ac105074248aa0b1c2cb047900860b18021120f133c75c845b0b5a3ab2010c02102c63b4404280490d321a443708ec1192a037407380df1d1a37140458ea105ce39ec31b83cd120e45a418980db0992182418986e1052a19dc57d834b04fe0bac727516981ce3a3406f8dc505ce39ec0588e6503f60aec3b9882f0ece02c402f807323cd0b9e18882e6992b058c7608ea10042058c76884bf010a017c0de830f017a1cac41f87490ee2325496b8e7b0c6e0f349458de18576003c0b74c958042058c76884bf010a06f402f830f017a1cac41f87711cca325473d8637079a07ec15d4c9582c639940108ed1097e02140de805f061e02f464a8e8d04de45a432d8de1018a03642758493232d46b631a90a0a32f12fc05e872b107e1f1c326848100264cea6f0ce8d04de023c02f86e11bc20b228b4c08f061e1b848988ecd85960b1c6f0c1f526753256047872b107e1c04394883d0e3e058c042805f0dc20c4417382c50592371416581f5007211d6766809908ea103e0b2801482c7008464a816322d237848d68163004232548b48de11d4a0c2404892f9037e021402f80bd0e5220f438f91971d02490c20751e985a2486a8cbcc9522d2012472dc313192d37860df8085232e0c4c72d9197062637828cbd1e9232e378637a92f9060e017c05e8729107a1c7c74880911bc2490e16884c724374cbc76651e981be1bd46f051ad81be103a64bc091192d465e0488049192f131c07e8c970921058e0b1916925ae39b28b4c021192a44f634884cf1bfb1a64309416382c603646fe4e5ba2863a3a6fec021192a133c0488491082a1bd4123c2471d79058e64a913d1cb64b5c0b185ad1bf944f604880490dc2037406f82b1059200948d74e5b8042104464a92f9037e021402f80bd0e5220f438f86f51cb53b3601c809c9cb7024404286e11cfe))) (q (ReplayFast.packedGroup 6 0x132474a4d79899a132475e47b3899239c2083cb0706264b5c01080850092017c0839295238e02f4395872d107e20bc3e387b71af21ecc48385af1cb64d046b447b3810a017c58392d70626041c94a91c7017a01ac01080490dc21ecc6d8c3cd120636c2083cb0725ae021402f8107099a471c05e872b107e1f1c2668b0725ae132c4834107960e0c4c96b8021010a012402f84cd238e02f4395883f0f8e041c6bcce6d1d4a325c8b48e98820f021402f80bd0e5620fc3b8874900421b843d983cd1932116c0ba81730dea1bcc759800f0212041c6bc85ad056a230c1f7863921411ece37a87b2a3433adc74c513f86264b5c035802100921b8475c85b325ca396c89f83cd1932240c31b934d1d6944fe293805f1ce2150494b8df69d731b8475c8e7b1da2133c1e6913f1d81241e01080851da239ec4838ec122d310349a84ecb837a06fc7504e4ba34202f26bac305226d2c1e5838d7509723ab493d8165263935d658380850092017c6ba8ea12486132c0d98ead0b6610440b28527017a3a5439691cf105e37ec39f936e9aeb2c1c07e8d7500420214024805f0dc206fc7258ead08223a9405e872b107e1f1c0b28e9500da133c74c8eb701b60c4493f8e6c9d6f023c99f89289c971a6434884c9099a184a583c02100921a7434881bd1c9612e458385af22d216d47658ea7099e473c1d891eb1d6e48bc1d0865518c13ade97290b30e7a38fc41e93709d4f12e402485af23e216b42e28ea708ca3ada765c4b9009216bc22391f110b716b442d4b079d964be476884c3097e2c1c0b64ecb89723ab2725c1bd010a017c8e6925d22d2104405e872d105e1edc39f8ecb08ea49848e6925d037a021402f804922d2104405e872d105e1edc39f8ecb08ea1ca441e87550e2a16bc2da85b30a4e32548598e4b239e07746f74e4b9c66076432781850312392c9578dbe9d9701242d78ecb25c9497634c869109aa136430951cda6ee3ab492e93771d5a104401086e126ae111c26791cd26f60f3498f8c98a6f701b402493798dea39ec07e936ca39b06f4042805f017a1cac41f87c70ee21d2401086e10f66449407e83cd03f6473423f890302e60ad42498097030a0b2c0548dcaa6ef13340b284c902d94dd62238612a3ab07ec64c817302ea0ad431c86f30212041c8ea53738f6a20fc3e3536d811e0c4406d448d812212329b3c0f903d5497673286f51cd1080e6dd82e71cd903460de8021010a00442068175079a486a010c02101a2080c07292428407080c92e92d726ce034474a8e81099e1814122927b26d9080e92e80210092080c0af86e90dc242cc07e9359011621cc0d5816710bd4dc63aa81dca6df0414673525da4ba192c9b380d11d2a4dbc267927aa4bb0344752802101a2080c02485b30b5e3ab49b385b50a4e021472c8e951d02490c26791cf251649740d98e991bf639b49b6847b020a07ec673873d0e8220f440b87550eea07640b382baa6df10449b6d3670042012410185b30a4e0344042805f1d2a473c6fd810503764dae05e91a3028d4da634c869105f601c29b3c0210092080c2d780d108be171474f5319836638ba921d0b31c5d11d602485af08ea101c2068d691d7702442484475898601242d9852708e9034601080490d3a1a4437080d101ba039407380df236e44f41e693190116490c2659359244242cc71a8e331c5201b48e78ebb076237bc71f936587424d7e31b8c2ea487008406880e501be4c6404580e7236e0374024820324864d66035831301b54c668598daca487111c34c86910492184a8dbd0b31c5944f68598e2b05ce36b275fce7f05ce372a124c6990d22490a100c7490ee21f1c1004165888e4d5a068c021009203441e6824908de0244268848d0b5e059498c913d1cb63afc8db8655224944f6048802109a212442678049004e0ab40af86e90dce1b8489e8ebb1d0a488404982d121660bd471981ab031228da9abc6990d22184a98cc0210492491e04884d109221054024885b0b5d3aae22f845b1d5505960108049049213442d78091092210542468493099e034418381bd010a017c05e87290e5a20f4417871f0e7e216c753803f02ca498472d8e8524420b4404e41658492024401084d10922105426780490b5e101c0688307010a06f402f80bd0e5220f442d8ea7007e1cac41f87010e3e07ec00a8165248d216e22f845b0b8a3aaa124c1bd0042012402f8249097216cc2d785270b6a36f442d8eb5239e380408281470e7a20f43aa90b303ba38d242dc0d104920f3423d885a9d7f0c6c75f51b78dc242cc2018c849d7f138432c4ebb8d321a4418a8659269a46da6dec049097216bc25d8d688493034418381bd00420214024805f017a1cac396883f105e1d243b887c70e7e092475d82011d6a473c26a8dbd1c013aee12480d1060e02140de805f017a1cb4417873f0e5220f43c080211ade4b9475f831b0c0a19649ab8e850bea3aec1449318a5cb01246b785b30a4e017c94b92e4a6af0c4c94a4ebf804201246b785b30a4e03441838085037a017c05e872d105e1cfc1e6926103f632549728ebf265f017c99d826f04ee4d2a75fc3151d7d4b9675e91cf1c0d32560de808519293afe6b780490d3a1a4437092951d7a01b48e7934d0762381c1d088ee9adf135426c8ebc849303441838085037a017c05e872b107e) (q (ReplayFast.packedGroup 6 0x335223ac04901a20374370802102da0f344818901028211cc06d869d0d22091c23a8af682db0344073814101ca05b4101d1b7160d05b606880df0282039475f913d040605b496b92e082db034406f80e5227a050475f8049090605940b6806d26f111d6198847489070504239c6990d2213243094141899a3ab406880e700423a040a0885a879f45d43da41418092133475680d101ce050474083cd0dc2008406e8e8f0116240406d831b2579091e03980d0820f3a1c25e8e8c81a3034408380210dc2091c1e792f908e60f3464c86551da242cc2018c7e88e703441e792f924f63a9475084cf09863a9a1e7c24701a201241e7806b0c0a0c6c38284731d2a12ec74c447389721964024870500421b841e685291932240c23980db09ca322a1e7c3cf048e034405c80bb0972012402f848316124d1472c8ea11d2a09bc2d985410a4e37ec0828ce70e82205c3b491e6961300840838907a57a216e1ff932689070f3c12380d10972012425d84c109063a8474c885b0b5d120e06884c10976041c01083cd0906491c6de4483855a1b9c3708ec122860bd46e282d116b90f3e06884b9020e0124241831b079e1c1425d8e868907041c74080d10042012434e869109063a148e484bd1d1a42cc8e7840307624c9a241c0d1020e12ec2608e87248e3a32123c0d1020e0084024869d0d22091c97c847f098612fc959808f255a470c8598ea70806133c8e783b1264e3a6223fc69d0d223a9473f8ed1011e4ab4859840308eb0ea4993440fa3963a42123c0d1020e01240b88e6d048e492423784bd24b639ea123c4c1232e103c73d417189724a2a0a0d28b1cd5034623a810700420214024805f1612034496b8245017a1cac41f87490ee21f1c0a0847f048e241c7528e95099e3a6475b863726a2120c0088013092605c415b818505960b446dd80f10151241e8e682451612021437083cd1932240c0ba8173001e040c0828185056a0b2c16882cd2442372499586f50c6e3ae48e78eb4848f11fc0a08b09010a017c23a810701a24b5c12280bd0e5620fc3e38729107a1c7c01082471d4a45a474c80912286131c8f48dba848f11fc0a08b09010a017c23a810701a24b5c12280bd0e5a20bc3db872b107e1f1c3b887490042012437083cd120605d40b98011001e040c0c282b505960b441668dbf1b921bd412389069b9337ac6e58e5300b239026dfc6e100420f344818085018e132c263890726a61bd40518deb00b2394a23fc1411612021402f8475020e034496b8245017a1ca441e8781004239fc12283ff050a489c66a41419612021402f8475020e034496b8245017a1cac41f87710e92495c9a4831b00d6008404280490dc20f344818175001e0ad416884cd01b617d40788dc90c0a11846df40d1961211d4042805f01a2104405e872b0e5a20fc41787490ee21d9c6eb81411bd2008415691cd08222c2404286e1079a32640ba800f056a0b449109105246239a20a0cdd71612021402f80d1082211d4083802100923acc74a8e5b1cb239b4267814104de3a64062808f017a1cac41f87c70dc24cec0fa8013058e11fc16584932262196c2754eb39bae2c24042805f01a2104405e872d105e1cfc7598e6924c247aa759cb09010a017c068841108ea09bc8a38dd701a2008473f924908de4c947595147811e02f4394883d0f021b8499d81f526b937a66f48e589c8303c40514dd78d22034434c937481a32c24083808501a2375c99a8e411b623962720c08500be02f4395883f0ee21d2423a810700421b841e6890302ea05cc0078185056a0b2c16882cd265e39026ebc4cd020e01246eb913fa51639b26ebcb0901a2133423a8107010a017c18080bd0e5220f43c08dd724923954137913f0cb60caa89fc08500be02f4395883f0f8e133408380210cb2031499784eb0026451a068c0d1020e4cd423a8021010a017c37080bd0e5620fc3a48771227e39641e6890302ea05cc0078185056a0b2c16882cd1c8336cc9068e40a27f1cb44178767220b017c6f440d1888e0084042805f099a02d49b48e6d037a02f4395846108b620fc73e8e6f0e921f1c33585ad01a2196490d80c508fe124c2754475820e0084042805f1d0206f489f8e91061e02f4395872d107e20bc3a487710f8e1cfc23a8e852392441496b93291cd544162648e811d2206f48828e5688eb041c74081bd010a017c89f8e91061e02f4396882f0f6e3a4458384cb08e944fe08384cd227e0c6c1e786590cd6466289fc107099a3a040de8d7300420214024805f0dc249c472b80bd0e561cb441f882f0e921dc439f925d1d0a4724945913f1cd64b648ea8e8ca4bb041c74081bd0042021422380b525b205d40b9845f08b603fc08181851d163a0c6ee805b0a3204da917c3cd074230b28f5c6f51cc94416882913f809216cc2a0852726b5375e024928a9b6307ec9974b079d02441474841078042012418f8b0700d64b5c1898107097236c46eb83cf227e3a9407e80db0caa24a289fd2f9004201243708eb9079a3a9c481934c9b6312e41898447192e3ab48f84107820e2c260de931921663b2a083c107160e0c4c96b806b063e0084042804900be47341e78b09017a1cb4417873f234244fc6d891eaa3433a9407e8c972342036a6d8c6e11b6147ae94c8e7ea39b132c2668d791cb63ace37a8eb89cb7) (ReplayFast.packedGroup 6 0x44d464b89008e0300840248e250f66384c70e8e191c1a022425f8701038203448e78dec8e0309bc073802100be02f4394883d0e2a1c046f683a11c951c0613780e700421c04085917d1ba11c06036808f0042017c32780751c1600dc01f8207006a104c70b410780e20504010919b020e4b5c3d9913510b61c143d98049224e111c8f887011b7a35a48584dbd8dc20234024818301fe44d489380212336017c0448529017a1cb4417873f0996457c2d947018f661b840468049030603fc89a844723e200848cd805f0e02022405e872d105e1cfc2948dbd0c6e44ac0a34dbd80be4d8c73d45298a52381a380c05f1cee380476080870a5e4daa0b2ce871cd618dc748410782ca01c601080490dc21334038810700d60c6c3028e19011a456c0c180db021a1c02083c071099a05040108dbd226a041c6d8c1c1036e03448598dee820f050426680711b7a023489a804922b6216c3708183004604346e4831901fe49c402f81070b66149c6d88e551bea398404381470e82205c3978de9017936c62668049020e16cc293814100e236f4046913522b6216c3708183004604346e4831901fe49c402f8dd704de36c48f3808703f61dac99787f10e8637a470083a1029937a634e869107620504010919b08f64c9c85984029baf050497d8df9269609dc5764107828213340388dbd011a01248ad885b0dc2060c011810d1b920c64938805f020e395c72a8e5d261e3994043922d0be602f473387290512455a083c141099a01c46de808d226a01248ad885b0dc2060c011810d1b920c64938810704de36c46eb93031c01375e0fd808700be4cbc8f384bd0ed6380c3f883a12379041e0a08e870112041a6e4c0490e02036a6dfd31b1bfd1c0637487009b634c0c6fb41079cd6041c6d84dbda4e200840248e131c3a386470680e704de36f42d985411bda07049814dbd804201249458e1103f6022470980e701a238848e0932e848b15e48504071899a012437486e1048a02348ad818300460434038831b01b61c0607d80f1035d01c62668447048a44d4645814110b649c403883190e023a1c6bcce6126363802645c02100921a4434d81c1036e03446f785b30b5e2c262e3854890b7012407280e723a23a3a380c40d0976022493886e1011a01240c180ff226a017c05e87290e561cb441e883f105e1c54380873f0ece216c5848df52452051a584c6e1011a01240c1810d01fe44d402f81fb002a00ec6ee8dcd04de0e8489b485b8dc202340248183021a39ac6ed917d1ca9091626680211c3a09142fa91de848b05040108e13009209142d7845f0b8a387a122c0211c1a09bc03883191c2207ec25d80890602039c02f80d1267501c622386990d2201c20b6d335048a39aa0a0c02123360124370929d02da3854752808d030600c40a0863708eb3a64101c4c7092105060b68141062239b20b6d29d009205b423a92d70626080c584447582da008402486e1191611d404884cf09223864018818288eb322c94e841102da00848cd804900be1b8442d808d226a060c10180ff062211d42d98527120235e431b8e611c0207ec1d092f5029135e689a8e771bee070464b490180be381c73f8e6903820e840fd92f5120111d6188802101a211d45838c978dc20234024818301fe44d4010919b00be022425f86371caa37dc1d081450e82205c39780bd01ca037c715917f1b6911d601080d10dc20234024818301fe44d402f8e7f1da2240404392f90e82205c39784750179216e01080491c3238943d9806d011e0c449a6885a991705b40108049192e05b40248c8b0b66149c2d78447253a1044348869b1af244d49254d79888e47c4010805f1c1a38743d9840d25aa112c70587bb03ee09a43f8876b0499322e0b680210092322c64bc091092200c420a911d2555322e94e8447082205b4010919b009247c4645820306224d84043931f0dc20234024818301fe44d401080d11c0e44ac73483a1245611d607280df08e9322e0108e2510b71bd471042038dd21b8410147b380424d520b6c0212336012406c816d25ae216c6bc87b30c6e325c2648eb490b70364069929d25ae2c2489a86e1019a01240c1802f0d3a1a64348844710b52c26010919b0092389464b926a82db132c06c8049192e0084068929d08220364066919b00921b845849135030600bc07f82c902da039406f936108ea18dc71a917f1b812c2625c80d9019a00848cd86e11c4a383470e926b01124b5417382c91c1636ac0fa80df25e52c1e37a91c282db12e4010919b00be05b404380bd0e5a20bc39f89010c6e39842418e009203017c70384831cd105b625c80d9019a017c0b68e551bee02241d080bd234648f242dc609052a1ed61d5929e8e0b07047038e010a5318dc6fb44838742051223ace3f22fe372a123c30b1ca9080e046915b0306008c08680db01de03e40d74141804201243708e151cda02340a0416d804201243708e1d1cee05068e9818281a307040e28e03226a3882010c0d101ce03940a0820302da012401081410d321a4423a806b0626325c2948ea523423a642648637048e120c591452982da0f34024802101a2050406e84750dc2240c9ac84c90d321a441238af709070a54304447582da012401080d101be050406e84751b763a9404591431d3218dc49393570992036c1238b230662))))) (q (q (q (ReplayFast.packedGroup 6 0x365c7308471076238041d084911cee1c1638282c889233b1434c86910dc20f34617864d186219dc3054471a53a104476289050091104694e84110092035406486e90d3a1a6434886e108e20ec424881cb0e824b5417382c903561c1404280211b1235fc6d08d831b0a35ec03183a1097e010c0c480e114ca47fc23c8a608e83012424881cb0d3a1a4423883b1253a030c06787b3228a1d02583c06325e11d0634e869107621ba437081ab0e820f34583863708023212583c6e11cd238fc6e58e07074224260c48a5a8e831b8473f8d711caa36d46fb8e2b074206245308a5b08e62992248c69d0d2211c41d8929d0492111c02480d501921a64370849105920344382c7410c1512469b083cd09222422238d29d0492111c02480c301aa032437081c903a203448fb8705003a012c16484708e0b030c067807888e31b849b083cd08e23ae437a8a710e0a38fa238c6e10af611c471d8dc50c6e062453b49098dc230bc616863708e123be1d081050616018c37083cd03f630b412985a111de1daa124c6910092035c1248dfc920b0744969485b879a4d7a3d9c0211b160f3442d40498dc2012404783110592009437889048e8303d4012801d12011bc607e84c901b505ae1e583c30de242820a0c0fd020f132c06d40d18042368404ec6f51b3502568fe809c80931a64348809500924d540de81bb1d9605ac6fd4049820e38540e080d1009237b2083c1bd03763b2c6fd8049a39e012204ac107232a008434e869102820ec494e93550f66241404a8d8f1d3239647528dfb01ea18dc1cd8740920700846c7844700da194403d804d009647cc9278aa68e83041403180211b1e111c03686e1185e31840b3865114ca13542d991f30a4e05343a088170ed244dc131807a812b041c04a8e611c023b1403181fb020a0e8437a8ec104a613542d9876b0a4e23be3f887430299025634e86910762041c22383cd10b603d404a88ed872e240a248c8ed1d721bd424848ed8af61c941d08e64812b0f3437088ed11de30b4617847b0af614a431b847d020a39a47688d6f03f616cc2938c95029a1d0439f8817105e1c1c3ba874b002a0ad40b78037012a0b2c0c280a31b95241694e935692070e646fa4901853e01ea42dc0210dc236246bf93651b411ece94e93550282041c0108d8b1cda39dc72a8df71cfe019c07a8063020a0e8425f935725c213542d98527192a05343a088170ed242cc71580e11b6a012c03d90bd04c6390c0fb824a8e03012c03d8483853e182a239c3cb078615f4122c6f12359080e37983c107920912100c69d0d220ec401086e11b1235fc6c790b9245d0506101929d26aa120c23980f50e02080c94e935508e64d5c8e78447090603d4034810704023a6471786511d4a3adc31b80db23ee05045538739831236ea100d1cf088e4d548ca8739160e0f348e780f500d21b8425f8637120a3264484857b0402036c71d883f0e5602f407081411b891ce61e691cf088e03d403486e11c7e11c448180db23ee050453887058312372a380c47501ea01a434e869107520554014801b01b60cc488f4491872e39a2239d29d08e5120e01086990d221b846c78d971b420f3431b8c9902d642e223ad1f71f35091e02590c884074a7434c8691264205ae8e786128283012c07a806923ee01ec19691f88103014414f8080820f041c18383051cb1041e1238e6c80e3205c39c404989b20922010c02100921b840388e15011a060c0188475004201c48c38e150dc20234024818301fe008c017814110b649bc8cd8089020e396496b8e6d02da18dc752831b08fe05ac02f8203017911fe25d92928407017c394872d107a20bc38a873f230601d2083c02100e2461c083816b838606d49218ea0820f05040388e810042461c70a86e1011a01240c1810d1bbe216c8be8715107a1cf439482ff011203fc02f80bd028e12e425e85270b663a82038c04900e2080c0b584cf012211bc01080490dc2041c8928e19030600c424884d1160d05ae03584d3063605aa101c071099e0084024820301a213442d98ebb1916105489a85391d563862101c14124e201c4267846f0042080c8e48e191cba039c89a8dbe840701c4083c09100921b8408381830062080a083c021098e4c0475d40718042466c038847f25ae1ecc89a870500e211fc96b87b30dc202340248183021a03fc018802f0282216c89a80212336449c083805f0906449475a8e011bca39dc01d8087231601ac02f87290e5a20f441787150e7e01d40a3814504c6149c1ca8700890701c423f92d70f661b8404680490306043407f8031005e050442d91350042466c0b29127020e017c0448483017a12f425f847b1da242cc20189ce890700848cd92d70a5201ac02f87290e5a20f441787150e7e120c31b8e711bb648f401d839500ea051c13185270e03098406c845489071ca441e871500be37ac75e803b00ea0a242fc8ed288ff041c03881410042104438091351b620504038810708221c0442d913508fe35e48e4447f80e210440a081070e0200848cd8901055a120c25e84bf08f611fa241c3d505960224370808d0092060c07f915b030a216c89a805f017a1ca4396883d105e1c7c38a873f0906325c98780991b6601d41749252992f022402f82cb04de44ca241c05f1bf2120c72b49018dc20234024818301fe) (q (ReplayFast.packedGroup 6 0x80412282b101a20c742398e3f1ada38a434e86910dc24d5c8e783b11bde4c9c94283a10afa05ae31a816b185511ce938802108e60a646c4447388e60a640de808501d2018c25f80bd0e5a20bc3db8021099616cc2938c951afe473c8f18d9288e7008414c8da0863b165493881bd010a1ba40d5824f01b216bc2d985b50a4e0c747148e3f23ba36b403180e3017a32543968def105e473c3db91e31c650c760de808501d20c746d981891142298218ec1bd010a018c53081891b9612fc64a80bd1b521cb4908882f081a1edc22540d18092080418e829901a1103e1738ed0863b100c37481ab063a0b9c71d431d8dc20c741738d771b8a0f2e0c48a8314d211cc544431d9da21c146e542b1a4e200846c68e571c5a103c1738e8d0532018c0de80851b72038405e872d105e1edc12780d90b66149c64a8df9239e4792127c08f0dce1b848b982c4848b012420182010d321a4418e82b10f66019c122808b01d6036c26a8612848b01241008403056a1ba437386e105ea06ac122824f056201242019271099616bc2da8c2c848b1b9c17a86e11cfe35c47158db503122a0c51c8a69151215f41f383cb04891ece01086e11b42362c241c637079a321215ac6e102ca4b64642420180921b9c3708201011e0c6416282c9004a081c17c82b501da497c37380490402023c18c86e1058a0b2410382f9056a03b40fa801d24e21a7434881c90762104486481cb039200846c48d9b247235fc031824d020a0e8498942b58092080404783190dc20b2410381f5004a007415a80c301ae1964208848311821c0e151807a890700846c4921f2472018c99c4411804a007401080791b190ad6373808f06321b8416282c9040e0be401282cb02e249c40de808508220ad40108d89243e48e40319132882300846c682b581d6497a100c1bd00921a7434887030402398473b82b50392072c1d88e0111de3b0215ace7703f6018c74380211b2e035c06a86590186033c2018e3501d20d1c99c8b5d04e23b0a100c70301ae035432c80c3019e012434e8691056a07240e583b10822120c8a282008907072c0e480c3019e49c40108d8b1cd6395473d8df716ba018c08283a11cfa4c4c13882508823012424184110f650ad638180c3019e012434e869108060ac40e883b1056a24241e6914500421b846c48d7f074230aa5aec04b118124260e880d701aa19643358b5c856b0124201869d0d221c0c06b80d50cb20ac40e883b1264e49c40de80850dd21b9c37082f5035619ac5ae83cd12120ad4127c24f1b650ad603181fb056a479c12982710742381215ac1fb00c61dac3b387f1105e1cc43b982bb056a11ec168924d0179242634e869107621b8472b8e2d25f624246dc4b5da4e239ac72a8e2b1bee39f403180e9074209c487146518dce0bd40108d8b18623632158c04905621942460c62d00f51c0e024869d0d221b844608e77079a0ea41ff8703185523f601090c71b2d0d1e73b8e870dce1b841a348c1809223f48598c2f0f66104412390b30092008485c890688230f340249271037a021437386e105ea104416880e316ba23045b0857b08f6399405e81fb25dd1ece85987b2985f42cc24148fd899a012493881bd010a00843708403185e362472a8e571c52019c07b83cd01d223f46428c7f08f615ec05e8e650e5216bc41e85b50eaa076c0c381891bb236cc0298078985f012420184cd24e206f40428063056216bc2d985b50b8a149c61680f1185e0f340fd8c971ad2012c4838d6f1c721b84642847918f212bc718846308ae38f42f98e329adf019c03186e101d2321423d807b04c64cea6b4c5c500421b846cc921f190a31fc23c847b18f232542578d7f1b22473c22b8d92992f012403182b124e2100c26685af0b6a30b461783cd0b8a3a2c48386e1190a11e463c84af1d06118c22b934a985f13342d785c50b6a100c93886e11cd638ac73c80e9120e30bc642847908f631e495284af1ce2115c7374c2f837a021434e869102ce076c3ad88170e5e02f423d92b12502473c1d84c2d80c61ba437382f5035630b46178c310dc24c3490c8c8b809e42ba618c0210dc2093c6bd4c2f879a1b847168db9031229a2616c1bd010a39ac6da8e2b0312038c530c1db15122a0c3ad847b251d1d0639780bc8563018c024840324e206f404286e10e820ac41e687b3120e15ec71d80e9190a11ec05e872f102e1eac24847b385ce3a32158c0930562241a3a0c6e90dce1b8417a81ab0e820f343d989050af6093c6e249058dc231fa3d9c6e11c5a36e474681890af629c23a0cdb51c5639ec382c1890af62a0a380c0210dc2362c85c83cd18fd19461738e6489230e5c97e448385ce39ea208cdc505cf15ec4834249830a05ba024c0210dc2012406480d50186035c0d882491c2a38746c08e0d0112018c185929d26aa389496a82e7058a0b2425f8e0b1b560b2c00e80430822025407090c91c1110460108d81092642d419d84ea8493012406a80c900421a6434886e10822363c94e82490e0a39b2124c411253a3a940248e591d3200846c78249088e030c067869d0d321a4431b8483076237ec24881cb26661c043748dbb035606241cd8a64892337ec328839b18c1120e0108d8f01861a6434881c903a2120c4814471803a01ea208c04901aa0324010869d0d321a44370929d0822) (ReplayFast.packedGroup 6 0x30aa158c6e10af60ac4746926315d10f2e15a83fe8653091c1e682b501a21b841ff8c7f00424312123c04925ae0ad40b681bd01a2465401086e71b1639ac73b832904c60a3c1ff82f3048e36d490c80e316e62db4462847b22650ca602492d701a20ca473f86f5216639ea194c2b5009201ac96b80d107fe00846c5869d0d220c6c194801d23e609847cd83aa8653008496b8d8b01e6469215ac04901a24a7415a82c5852603e4035807e856b00846d090b305690ac61cc872483b7072406d416b80d646fa068c04925ae465403580210dce03440b58d8f1d323a0473681db1d4a18dc07b82b100f60134027804b23e60bcc90c924f14850ac675292d71cda3a040108d8f0dce0a5c14786791d463924179865d059a2eb20edce811c5e03a40d980211b1e4b5c0b6831b0c0a11fc74a8065099a196432d866b1d4611647498051216a098c897416b81a2100c02492d7004205ac1588d9682d70124068840302d6076c19483cd058a03dc0358078868f081411e432981ee06f420192d702da465403586e71cd639fc71584bf01d20ca4025807b04c60a5c33c8e7d0cba244c89743299c5635c437486e103560f2c6da41db80920344201816b037a4b5c0b6919500d60c6c30284cd01ee196432d866b03b60f3416290ac863b03a40708db8858b1ba437386e1009a012c8f98051249e12dc5388a7708f229aa0edce6b1c564ac47388e7d01d2019405e8729107a1e04195826304fa46ec721416ba5ae00843708d8b0e0219441e687b3063613643028c8518fe19646c984790cd631e46cf84af08b23642068c04900d6008434c86910626034494e816b03b6363a0b5d29d01a20124189806b00421a64348816b1b2e076e149831d1ca2076a0b5c04901a24a740b58293062601ac18e82c50cee076a18ec4cb01ea1ba4373807b0032007c0258051269a42a425b85a709d10b1634c86910c11076e07a8293062610041a7416b8042368401092d71b16100412240d180924b5c8ca806b00423b2c0688d8f1d3239b47178ea1052603d425e857b253a3a948e38637124a240c74a91690f8e20fc39580bd01c245746dd40d181a23b0494e88c281a3012496b929d080205ac0688e7a82d74c2c068c3cd063902d68b582ba8093034485980d1016a012471080211b0203cc7068e150d3a1a4434d83ff0752241c1cb85a10b3630dc61d85d108ea151a068c0b51c1a018c70e8089009238549388e130dc2100c70481b701d2076c0b593551c4a023c25f80d11d9a44ca0b5c0e91c2a383403188cf0d3a1a440b584bb08f6386499380d1072a0ec487191ce82d703a40db8089058a196c068816a858b03a40db8063017a1ca441e87810dc20cac19482cb058a3844047909e858b09c471180211b02019c46786e105660b446438dab01d62d720edc049016a384c70480e91c2a06dc70680631c3a02249388e21238249941cb8e4a82d7018c266865906324d1a068c0211b0203dc13282711c16152c71140b5809200840688d8f1d32076c05a81cb058902d605a80211b1e03cc344869d1d4215ec912854b238a39241c68ddf070a265a05ac0b507fe072c010816b1b1d02d60108d8f01e6019c74086e11d963a841a38e6d011e0c6405a82c90be600741038702868f39640108d8f068e038c1238dba868f07ec13684bd05fe018c99e42e780a242ba0edc0d100923a640ed82e685d31afc85042e79c5e06cc0428e8101d2396403182ff24f600846c780f7244a152c1738e4903ee4cea0edce811c5e03a40d984031cb20bfc031808504da103c75084d903b602f425d8e9505d207ec922913e85d300846c780f709b203a417f806326720ba432d834683b703a417f8729107a1e040ed832a881f021437084bd0af644cc4868c7f19aa0b2c159909f1cd90d1e07481b30042363c2d785b3239e16d42938dfb020a051c39e883d0eaa1e040ec8327030a062416591f91b750ba626c81b300c6196406a85b3239e09342938dfb0ed604143f88743028d0b9e0108d8f00ce098c132807b009e39220edc729107a1d5426c80e9036600846c7865b0cb203542d785b505321ce40ed42c587fe05ae079806723ea07a2068c0d1216605aa122c6e1090508062be90a082d7080464682450402012434e8691081e0b9c7328d7707520e5c0b542b580420272122c04907fd0346100804924e206f4042869d0d221b842018245019203540688e611d0e3b1471a806301d2230c76081d10762380494283a118560f3432a864d1cee4c5c19440d1848a030c06a80c90092100c100869d0d221b8406881d107620ad416282c9049e0ba41a38e291ada38fc6f783a102d50d1e165869d0d220ec49939271037a021420880e9250a11ec1a387051bea01842394705a50a018c239c64d06510d1e7348e5300c60994899416ba64e15f4370816b25090ad634e86910762100c93886e1056a0d1c7148e2b1c7e37bc1d0885a868f4c9c2be81bd010a1b84074928508f614a403080bd0e5e205c3d583470c6e18d46b88e550742325461586bd269d0d1e0de8e691cfe0e8497e431d8dc231fc642857b0c6e3b42122c0490806080493881bd004209146cb8e611d8a018c18e88c31d820a647438e3501d202143748dc10356093c0c480d9151216bc32a85b522c10c760108d9708060ac61a3804b01d623f2122c0490806))) (q (ReplayFast.packedGroup 6 0x42d2068c049226a01e403d81c702be1a7434883ab251a027496b820301e61b8404681830046059418d925e812b1b9c96b82f501121b846fc8dcd1b5237dc02080e305a2051c5ad83f901290276024815f0d3a1a4489a83ab251a01e41ff807b0406071c8bf86e90dce23b4207824680f70224024815f0d3a1a4489a83ab251a01e41ff814500f6098c04e91871c5e3a0403081b501a2396496b828f02da39b47248637059a3a9423f91a881a3057c8c381b500c2022494686e107360bfc61c8c2b08f646a416582b307aa39b204ec07b04c6012403c81450112057c34e8691226a0eac94683ff0dce4c9c23d8479013a4b5c147816d05e603440b5911d01aa0ac40bf8e271c560e641668b4882ff0704030816d02be1a74348913507564a341ff831d033a05fa158c6e11cd60e64158416b838205b40af869d0d2244d41d5928d07fe03fc08682b502fe389c0b58dd282ff0704030839902fd0ad60e08e471bba05ae1cc919081a3022489a814707950276024815f0d3a1a4489a83ab251a01e41ff932708f601ec13181450112023437080d111da49c40b5809d042e0ad406a81b1039e0ca41e4841108e245c40bf4471836238a46e9914f020246720bfc6e101d244cc05e8c2b0e5a0acc4178ddb0e7e05fa208c0490dd21b9c0ce840f85ce12da1e4d3270dc235cc9758e8d0c7215e461583c107921bcc8504329a26a37bc6fc80e908ed0ad689a815f251a05ac15a808d0dd21a2434e86e122b6060c017810d035e0e3c050824083370e6c1368aea80f7012403c814500920ad4033819b018601ea0cdc049056a019c04686e90dc2456c0c1810d224206ba0a2c69d0d2244d41d583ff011a00846c78d8d1afe0ca41808399028a2bac956826d1b110276201913501a21a7434883b106520224131815f033649c4993847b08fa11e41e581c108220354061840f1c5a38a471383a1266e453c3b587f10e621c2405e80e3265a040404e440f838249c489a80d1063a067420780e9017a44cc39482cb107a47e43aa9306863b0c741278471243244ca238cdb91c8e39ac16a80430129104689a80d124e20f2c04686e1030603fc08684111c52389c6e983a103ee0114125801525461daa208c6e1011a060c086915b030a0704938913501a2459c207c0d11cae377472392fb03ee454c0bf43cba26a37bc6fc8df1036e03a489982cb059a0f546fb43298112098c0af819b226a0234010869d0d22363c6c68d7f04060c0403081c10806487c0a283d5255a0b2c1d8913308f64c9a101c089038e456c0cc818522fe44d40108d8d1afe48ec6bd8d7d060201840e0804104060264390883f0e5602f425e90b31b35080e01082cb05a20f546c54147a5ae01944878dff0c0a14a20a2c089226a00846c6921f1afe360c03081c1040635f40808329039e366c25e80bd0e521cb441e882f0eaa1cfc0ee8145028e0e542cb93268653008489a8d7f00c202248ad818503ae1d643ad882f102e1cfc3978147017a149c25c84bd0b66366a101c0211b1636346b386e70dc206740868d7b05ea44741688b7316da073c5ad86390406366a0bfc101028901e6024815f00f205fc131927705260ca20bfc07900d6012489a808d0d3a1a44370817f038e060c01787b482ff01e496b806b009244d40af869d0d221b9c20083ab02fe4a3440f929f05ee0ca400e80ef00f50ca603c92d706510e3604681cf02810276022801480f3012489a869d0d220ec404e815f251a071c04686e1030600bc1c683290036008c07c8078871b1b849604247848e4c9a194c0211b2e362c31b929d1b410276024913502be1a7434883b1251a008404e8d8f1d320ca414f838d07aa0c4419d9272871b39b431b929d1d490ca601083291b1d05ae0b59326813b012489a869d0d220ec404e80f5056a431a194c2b501ea45da15ac04d011a1ba4370929a856330ac1598b4882d711e40b583991865091e23c8c32848b013c85e416b9bea0e5c61940d180c2018c6fa409d82be4a3404680210dc2365c94e8da10c6e362c18882c9005e44740e7809c80930084344869d0dce1b8402492d701a2233c6b58e151c3a360470893550c720c6c3028e19097605ac7098245048e0a3c85983ff1c160bcc1c68e21059a2db459c86f30af22d6c1ab83e52141091e70980211b023854035869d0d220ffc2088ded07560e641308aeb040a09e470542459c26181470c80651c2a4b5c7088307004236048ca8e09036e03a41228263051e49d48994245880600846c092691c264b5c70886e71c160bcc1668ac504fa17d4711416b81a2012496b929d26a9034602492d700421b9c06882451b1e3a6473682471d0205ac14783ff1c920bcc1668b6d0af642cc750416b848a012406882471d024b5c7368e990042363c035869d0d221b9c1ff841107560ac4752863702d6392417982cd04f22b420b5c02102d6363a158c0211b1e03cc035831b08e20982123c021058a363a122c0d100924b5c37382b5048e0f341228329051e0ffc17983cb21660ac21e5c6e11d0e103c72642b1879a0f2c15886e11c9e103e1668b5a87973a34158c57b1209091612383cd056a0344024806b0d3a1a443708329079610441d582b108e609142078e0088e71b847038399185510467cd91f3223d0ac634e86910dc20eac99385f521661c94158840fa62a) (q (ReplayFast.packedGroup 6 0xadc3b9882f0e321942381c0870e4e0c040de83cd0e5607ec15d8773105e1c0a396cedd031a3b62395c0871ec63e441688103031a0ae40cd816e8e4f0724392c06922a9056e1e4815b0e033f9c812857da08202141e6830b03f615f2124c0850206061c0b7415b879202741248fe5203e3c0c04281bd00c609bc0ad8ff90e4a3e54085805300d205540ac81d120a6035c06180e706021c9c0ee85b70e024142393c0e706021d643ad882f102e1c643c38075065600fc32d904d095e13aa392c0e7030e48d48be415b839239d480f806902aa006c24881c900d205540858f950346045c00d815b01da09bc0738063037a021473a83010e02414428f917d0e360e5c40b89a513521e5c0f283bd0abe26ba380c0e7011614ec29c904f20a6130489982cb014e116c257904c87c720843bd4249879202741f182488afb0aec3b9882f0e0109262be82488b3f06dc07381fb010e0c04045917d0e2a1c6441e882f0ede1d6415b81d705960b340c2920d1fb90926043830100d23bf47ef8ff501ce06f41e687051f22042c0aa80c303a240dc2cf883f0e921dc415d82b1001e09222cfc05f0e561d5c05e859f03b91c160c386398892075a1f1c3c9013a0f8c31c470386021c063b38063072e051c89b465181ce45f21f1c1fb0392021c180806902aa00bc00d80ff022a042c1f186511c363ba41378655056e0e3c16582cd04823f72344c4b3217519560318bc08ca303b404583cd033a061405280a303d6191c2c586ed0d6a1acc6f1894f17a118e61e4809d1dfa3f7c0e4806902aa042c7c88285007603fc00d83cd037a039c02f8e5f010e12440c2816f0e9620bc38c8074892303b404580a50146424c0f543c987923f9c24890248b4701a40e4815489234104207c30b010a07ec1e682bb0ee220fc3d381bd09210f2604e840f079215f61fe8397134914a632382f28907038c168818908ed11fe07f810b033a11ee23d8189030e3cfa23dcf59031a3e3223bc087079a0aec3bb87f10e4e0674001809888eb0c0423844738ee620bc3b3806306024c8a238c0e9064505961cb8164833b021c0de83cd033a05ba207c301203e3f7c04381bd079a0f247fa80e923f63d8c168818905721ddc3f887270e9e103a224c0870eb61d5c40b883f0eea1d246f043f9a36a1dc21e4c0690392055400d83c887974ae415c43c980d23e7204ec09d079240a482b90451f8a3fa408281bb05fe018c1cd826d26210f261e48fe7204a41047e18085079a0c2c0fd82bb0ee620bc39f817087930c0414c83f907923f947e08f67010a06f408283a101c60f2c80584111ff206240de81712552075a208c04f21910f2e071806300ce07dc132804304961dac3f887310e121d0c05e8015029a101c22485272152413a1e4c301010e07ec1e483cb1f49103e04c800302dd0f260fd808700c60c041d0840f074207ec043806306020f341e482ba881f3d4c16882b707930f243b943f98602407c7ef8fb71ec6021c0de83cd020a0b4415c87770fe21d3c0b78189031a3fd41ead1c51f210f26417876707910f2e1e682bb0ee620bc3b38063060203441e4c26d226d05c60de806307424b3a04ec09d02e23fa2193c0e7063a0adc3b8883f0e561d5c3c180bd03b20c9c25c85b50653196c277431d81ce01d401f905f01160b2c3cc42b58066090204ec09d204a407c77e8fdf1f6e034412342b1810e022c15d82b903f20b2c9059004848f06f402f8301259e1cfc4179342813b034418582471dd23f9c7d280e704de0272123c30b010a06f412383cd03f60aec3b8883f0f4e4bf2123c2472081093e0e585c703d5091e18581bd1f823c0c101c26f2661067615d819ba5121d320c1c0fb09d505fe3f887ac82cb0c2c03181bd25fa059489b414784da051a0b8d02920ae3c2c7e282ff01ce09bc0b6c1bb02d70e6c57641658ece20bc3d4414784e63c1a0a2cc3901a30e5c1cc8fb6813b07045764095804235fc1cd8d8880f716745c74079907a1d1a024c0210d3a1a4437386e10092057c89a807907fe0eac946807b1b2e380498a80671856025496b8e7705662d2417a82f3009603ac8bd40958d3a1a440249135075601e41ff86e100f6380498a8e871d3230ac0e08061060200846cb815f251a023473092670336027471a81c722fe456c0c18dc1033203fc0718de5012a464473b8e4d049e0a7418c9224813b01ec03c8e8724ce39841ff869d0d22012489a83ab1c024c5474c86e1185623cc0e0806106024c9c0af928d01d2025473b83d5059646a42d186551d823b140e78170812b44dc159918480f701240af869d0d2244d41d5928d00f2023401086e1011201ec0e3917f22b6060c0c28199004602548c38d8f1d0236ec6ef806101e6038c020809d25ae39b431b82d11d4a026418d860508fe1c8c06d8e95105e13643db91d71d410276024807b038e45fc04a8dbb22b606646ef804102be461c03080791d0200846c786e1011a060c017818501121a4434c8e59073609b404e80d11cda0f5416492c306320a7430540d185fe038c89b82d12569027604a80490042363c370808d00f6071c0a2409580f601240e3915b033245fc0af869d0d2244d41d5928d00f20ffc3738203264e11ec23c809d25ae05b417a809501a2051c147921907322d220a3c04900f201ec0e382030dc202340a2c1830036) (ReplayFast.packedGroup 6 0xaec15b83cd05a23db20a3c2470532051c82b857d1fcd051e14c8247009202740a38fe5208a3c0c0de815b1ff21e647ca839506c63f0482280e704de0bfc239824b000a07dc24180752016061438e87a90e160b2c23a4473872a0d8c7e0904501ce09bc3b4913b22f21d6c38e878103ae193c23a818520160b2c3d4415b874e072473a83950092056c2398f948b3f0b2c11c447384de0bfc328831d8e2a45e4128415b80a6056a0a3c24705fe0a64024809d072a07ec0a3859f1e163fec13784730f063e5c3b2913b240e1c7415b805301e20c722cfc1fb05fe0e542cf826f1dd20f343d582bb240e1e9a2cfc1fb05fe0e543c187650ed2481c3ad82bb056e0f3416582cd1dd23f6c7ee80e70b3e0d8c0db8f871f4a4c1c3d4c10b22521d8e3b181570d9a0ea20a3c1fb05fe0e540a38f0b04de1e0c3b2913b240e1c7415b82cb232619447cb4147872a051c0fd82ff0f061d9489d92070e3a0aec15b83cd05963ba48c986511f0d1e56081819c875f098c85a43a7874e1a5c1d747058da60ef2123c049013a0e547ef9029203e40941e68307048e3d8c16882b90eea4c243d542479fbe40a40de901f060e0f348128049013a0e5404582991dfa039c1238fb700d220dc7fa83fb0e0a1ea43d38f910f2a481c029810b05760ae40fa81f9059600d480282b506f20a141dd48379fbe06f41e68837107a067c7c8483d9fbe0f340de8837030a0c1c08192de906f03b418382b1105f1dd498483fa863b017c18e470583661c1223bc30708ed0ad600f82b4905b020c8dc482b80c64cea414c0631c95209602690c68487021c1214821836a46320cec3070339207e04392cc902f0c04195481186163252405c4bd23ad202602c90e490073324668480180da2402378c06d0de11fee0da8ce686c706d41b1407580be01d22f3c6ab0bcd05be042816e8497018c12542b7810e0ada0bac08502e90266041809889030224240444b80ca112a0b9c08502e5094e0318252849b018c126425180c609420a6c061029905260308148829701840a5409b8106026a1c4c6af0711144e35685128a231ab4288450f8d5a143a15dc0870575121604484848a1b1ab428642b9810e0ae22f4c6ab0bd1178e35585e28bcb1aac2f2407780d201da3fcc83710511f8e41b87e28f8320dc3e047cf906e20023d8c8450f9d1e5641787948ebf20bc3af4737905e1cda3c4c83d0f111bf641e86fc8f431ec43d047918f621e423bfc7b10efd1d4e3d887528fe31fec3fc47ef8ff61fba3eec7fb0fb91f4e3fd87d28f8b1fec3e247518ff61d423e8c82110211f1e41087d08f8720843e147b79042200a384c8510e111ed6428880a8f5f1ebc40443f18fe20fc23b0c7f10ec11e5e40b87968eb7205c3ad475d907e1d72372c84d0dc91ece42586e48f5b21243724685905a1a123d1c82b0d091c26412868487e31e8c1f840158e120052383c70700291bf637e80148907039402f84828f570f340de830707f51e6602f81b301ce09bc01d818709051e0e0318d748ef704140309180849306cc124477781d61dc602591768edf01ac94f476b8b224422108c6c504211d9e04790f08ec70164874475780da42a23a6c0f7216d02ae04580aa814f022c05343918d6a0e42130c06b04c1122e048848a891f024424742c9811e0b22160c08f05810b0e04782c28e93023c84e42c7811e0b1a1eec6e107b9147e359851e82ab01a40aa415d80d2057203fc06700fd029604580a48147022c05140a9811602a20acc06902b1055e03481568a4b1acc29245218d66148228ec6b30a39148e3598522871f1ad41c743938d6a0e4a36cc6b10db11b7635886dc87bf1b841ef43db8dc20f6a0bec08d02f905ee046817a830302340c0445580da11523a3c46f00911b5e36186d68e7f1ad486b473d8836433239cc05121911cd60108da08e6300846cd472f80423662395c0211b2d1ca60108d928e4300846c847198042362a381c0211b091c060108d82892300846bd43cb804236021e4c0211b1d0c9e0108d9e82b7067c24840bd89661bb204ec09d02b640a482b8fe9208a0bfc04281fb07923fec07480bd1eda0b441368326817b415c1e48ffb1fd206cc822808523f63c2c23980bd1f2d0c9e87082b6817b042c029826f03f60bfc031806902aa056406181d120d61c041659129030a03a419387150e3220f441787290eb202f40ec84c10b6e0f2a380c26f05fe4822239c26f01d20bfc031917d0e2a20f43b191e6879741a429d9064879341140fd8fe9010a415c17f87271f2e0f247b680e305a201040c692ba87931c9c7cb8fe907923c2c01d905701ce040c0e4904503f6021417f8e9700d20554017801b092206148be87150e2e20f441f876f0e6a0adc09182cb059a0de41209014879303b48f0415b813a0f240ad870106021c0c1e58fdf1dd23d4c7f28fdb04de020c16881fb056e0fe423a43cb837a0f2c03184731e063d9c7fc80e704de00e40c48483a46a01d2239c08506020f340fd82bb090609bc239448386023bac2418ed887970214180901f1dfa3fd47b183cd01ce062401c82d107951c0e3818fe51ece1c9c7ca818d203e3c0c13780e700c606f4042803b060245f438a87170e3220f441f882f0e521c843c280bd01360cac24984b90cb6060a381c7270602021c3818f871fbe3ba47a981fb05a2)))) (q (q (ReplayFast.packedGroup 6 0x5cc25c85991e3e074486f80db1e2e0c542618f2287ab47647b6874f1eb102d60a28163060a07ec05a8f0b079a067415d81030eea0ac476e40b5828a058c18281fb016a3db41e6819d160e0aec07f81031e961dcc2d18f3f00ee48fc1ca83d4816b058c04e804b016a18e40cf871f8e3e3e5c122839324fa405205ac09d009605140b18305016a067c38f8f97020642d41228263202a298457587328f4f098c8bb471f860a07ec1e682bb0ee648fc3d390b487ab098c3c14145813a058c18281fb010e018c0a2871f03de0f547858ed9079a022c15d8773240e46ac96e817109723b9403480db03a23c7c26292951e450f568ec83d4905f07ec18282b70ee648fc3d3c2630ee30e5c3c1471f828a06140b1830503f6021c03186391e163b641e681bd01160aec3b9920723564b740b884b91dca076e03481da8c73058c18281fb010e018c04e80670c723db41e681bd05761dcc90391ab25ba05c425c8f4b0392036c1ef88728c730c140fd92af24a20b2c15b8773235648fc1218f9b0b3e05c40688faf04ce1e0a2cfc9051f89090e19b8776828b06140b1809d016a090c7858ed9079a4abc0a28ef1065a0f7c1338afa8487090c1eac82508f5090e0c283d483df06f40d98ffa828b061492880a31dd6014c0c38edc816b027418a80d5060a07ec0438063048607bc2e481451e163c8c78f83cd037a131405a4145813a0c5406a81ef0b923e6c1d383d51eda3ddc7ba8f4b028a13142d0881087ab4944025832d22ed090e18281fb065e090c15ccf6d04930f340de8397105e0aea121d2af24a23bc4785826702c908e633a86ec82c7092477e82431ec6037c80f8fdf20520c1c1e68163047218e47fa423984923bf480f9029060e090c7b180df02c6211480280391fbe0f5439b82630e3e026c04c82cb04723e4424981bd00be02147308e5f013a0ae425c874105634c2415842b981f213a42758675217508e61ea87330206056c091812503ea0de4217823900ba40ca0b1cfdf203e092477e82431ec6037c01c859f00ea09fc8028fdf1ec606347c8805904c606247fa901f20520f3418382b10f4e481c15d82b903ea058a2cfc1891fea06347c890290e2a1e94158c7ab072a1c9c06842439fbe407c1218ff520520ac41248efd01ca1d3a121c2b10486098c04e82491dfa407c7ef8771033e3e4401d902902060f540ce873303ea07e4091900506f2167a158c243013a092477e818505611dc61248efd04860274158d2af04fe4012121c09d04923bf47ef901f04863fd407282b10e6e40a23a5c58f0dd91cde1ea871500ea000c002819c87ab0f341838079246e0f5400782ba856303940778185030e4abc7c8900500a6028c1658849060e40a2121c09d0492407c7ef82b1205203bc77e8243033e3e44081803b033a0f540fa81f90e96401439b805505d6048c0538379047212bc14d903308ce40e22cfc05505d608e21eac3cd037a05ba158c09d0492407c7ef81852052090e77e92af200a03bc7308e5f060e0f341218f912326014c47e82ef0dd9090e15887730ebe00f40fc8103070a091c1218229059610a405180572065092680f824907aa3d8c7ef859f1fea062407090290e9f0c1c1e686388b3f3d8c131901f23663e44814818d0082040c18383cd037a056c0b781f503f21d2c3a790050e6e4bb4027812305720de42cf43d58492098c04e80f50ee10abe1c7823e8493407c1ea82af013a3fd47b180e11fbe062407a8245200a211412488251f210abe41f809c849307e40818045070a2984399873b00f21d8412482af0449051e0fc82b7028e089a5d6c137027e043c8734639836618e25aec0f5218d29ae0208a6a95db149c0ab483f81ea47621ead01f1fbe0274814883f1ec60f54122900487ab07e40ad83d4907f407c7ef9029079a02741228777200a20fc7c89193033e0cdc7cd83df074e03444d1483f83f20c1c0818045033a20fc123443f80ba10fa575d17924052ba60ab803108a929ae16a824694c301141c28122924b105c22149138e260f42486c41308a91c8e04c81230e6e1c8a484c10b02aa04d41ca8379120f23143c1490587361dea422c2d51089240e26484e8920319c437648fd81e2069425880a491e7104c29b845491df00cc22048ed8d621bb2383c52f029901c60388706833705bc0cd82ba88e711cc3b948cf8966029a462c7690f2e0eea461c85b1e95230642d8ee4916f0bf490e82b6914300bc08a838f0481216e1cd878322a21dea428c7e70b3215fa426c1b3030e00ec241484b8826110a424c1f9007a0adc45b8074908b010c0fc8099256e0ada41fc2cb030a494241ec04f22ed20de07d81ea882f106420b86a48afb01d48a6877a848f07e41c282b7044a051e3af8772813b012404e8395048e051c82b8fe720820c1c1e681fb05761dcc91f825282b706343ca4147828e091c024809d072a15f40ad90451ece3fe47f2818904da038c17f81bd22ca09423ccc7f10b7115f6123826d00920274123815b028e3d9c07183950afa3c0c01c879922761c7403a47a981f613a23ccc2ff072a09423b1c1c9030a06347ca810b0ec515f6079857d2016194602790c68afb038c17f81f705b64614125415b848e0bfc0a38049013a0e540fd815b1ea60b442be82b682b707ec17f815b0afb1dcc91f826d049511ce91f878282b7) (q (ReplayFast.packedGroup 6 0x471404e80211f2a0914084900a804300e406e8163013a010c01080e501be026c70d8fdb1ea602f47c3814580a605120b0c8fd0dd902f61398fe900420e5c70d8907070a3f7404cd2af00aa068c04c409b8072010c06f80b102c6026c0b08f6c8137010c0b18273013600e402180e502c607ec05880bd0c723fea05ec1fb23260b2c15b8773235648fc3c183950e4e03442cf409b8072010c072816303f602bc058809d01363fec7c683cd02060aec0cd8773030a48fc9578ff304d2480a04dc04302c609cc01c8043004202b405880dd02c602740b68103007619b405e809b00aa40541c2839312ad026e74b80b101ba01e423f92af0146026c80a40bd807607ec031816f00aa015c80a905f070a091c16580bd030a05cc53040bd9d2e008405484b1017905be01d81fb00c605bc14d9015070a091c16580a3014e06142578a6120be05ce399873b0dfa1d84214822882df01e474b802100de0a9c23f92ae82db07ec31c8f96808700e40b1809d00863ba47f4816d23b63d4c0708fdb236609147ee82d5105d05b60588f8723b63d4c0b6826704ea3f7403e8fee82db29ac0b9415b827616440d5414789fa14720a2c8fd01331bb403cc2ef119d01163f5857e808700e40b180450086051404c80791db203847754145808a058c0fd8039016205bc0a2407983f602c406e83cd05761dcc3ba923f26121dc4131807701a21eaa021c15b008a02740b181fb007202c403c8043028b09247854043816246cc1228263053e05147b6901520da010c16a81470bc20b9c82f4145a366098c08f81fb079a2c1c15d8773247e05143c183950e4d01e608f819f07aa01e20adc045023e058c0fd80390162037404e815b044a0ae404e8163007202c40228185255e05bc778826702d905be06e8053218d056e0c282b107aa3b6403cc07902d902667b680e11ff501160b181fb013a00e40588045013205bc12281d902b6040c0ce8267202907663368f971eda29ac80a416f80961c7a084c39324f9026678587951db901160c28045013211ec957815b030e04220adc2671f1d02660228263030a07ec15880791db23db485a8267009e056a03cc263255e1ddc1338ef0808b05b403c8245008901e60fd8639013101160b68185056201e40228f9b02de05947b6416f848649420b6c1fb0c723c2a022c1d91182230c022925101370b2c12340999f2e061c7fd407987aa3b7201cc40701363f940b1809d208a0c2c13983970856402c0b68fc1037a39cc18f843f1f2a11247b3803900ea1c5438b807922f2485c125800f08e602640b783c3213111ce0c48ff90ec61c9a224c30b04e60e5c215900b05d64abc8c981851ff2120c0eb80050eb248fc125443f861609cc1cb803b063b0c7403a442b83ee193c8a5824a881f0d948734407813a026c7818163081e099c203440f8136411404e8f0302c6101c1cb830b03ee092c3b4879701ea0eec1c288251f29101e122900a83df040c53041698f1a0e2205ac51b0dd9026e05a809b013a058c0b48fe904e63d4c01c80750e2a45e43b841699fd205a413981b71fb607bc38a864f00ea3f7401d92af033e3e1a0f7c30503f645e491b878307e60aea0b4cfe902d23f6c13980ef060a07ec1cb87830eca1da489d92070eb61c7415b81d700ea0b2c0c28037014505a67f4830503f609cc1cb87830eca44ec903871d056e01d4165803b23263e1a04dc09d01fa026a0b0c1fb079a0aec1398654813702d40b182730135056e7ae815b1f1d04960e88154813702d40b1830503f6021c031809d089211dc0de81ef081e3db401c80750e2a1c5c8bc9237242e45243c182bb056e0e540b0816905aa1c9c04d86fd202a3e5c2498407024a141c215843f20bd103e0de81ef060a103c239447f83461bb223bc163016a0c140fd847f0caa0aec1e684768cab0c1432a447f813a058c05a872d060a103c39b8ffb109a3e5c02980a3030a0c140eb847f0eb11cde1828473a3263e5c01d84728e5b0c14336c1fb0c730f3432a82ba88ff48fc90144779eda00e4239c07515d61c52224c30503f611cc7e283cd0e6e0aec0c287732466193c03a8faf00721122239c30502d911269578f4a881f0b2c175884920290b5e1cd914083b3216c7d7410984ce3fca05ac09d01fa058c04e80b51fd23ba41828109030a47647a9884502e709147ee4109860a07ec0b98f53048a3f7416a810882e70c140fd92af24a23f74165810984ce0adc1cb8472816b058c18281fb010e018c04e80b5081e07bc112847f1b2a3c2c77583cd033a11dc22482bb02120b5c0ec8775240e462496e884110a205ca23fc305108a18e41828845048a1d3c7f9422581260c140fd8185031211ec7758ffb009a0f3415d877323561d7c0b88fa908fe01dc122813504c63fcc1bc804305aa0892207c30503f60ac42078f0b079a056c58382bb1dba3b943b98727247e0e54129440f860a21142078639848a40522ccc3150cda0d2a207c30503f60f340ce815b160e0aec07f8773247e05142d18245072a3e3c3c1826323650ac6049830503f606140c683d51e161cb41e682bb05621dd21eac40f1f2e01348d9826310b63f140e48908828b3df48d9826301a21e0a05ac163060a07ec0438063013a051405a81ef07aa3c2c76c8eeb079a2c1c045844905763b940ec8775240e01a42da918925ba) (ReplayFast.packedGroup 6 0x365c06480bf005200640f581371bba22e20c3c0cd0192023448f85ab1bbd00866f0886f1b2e13b40c388871bb20244046808f0042032405f8029003215ec43381eb026e22e442f41879192061c433c2111105061e43382b3019202fc014801903d604dc0c3859b1151232606480bf00520064464891f042207ac09b892889db033405f8deb0b2613b46f089211bdb18ac36c4deb9bc21ac46e986ed12421b646f280cb017e0ffc317834a9bcb19cc1ff49218d8a247c2cd89209bc337846f2886e9b7b164c6de4de58a4e37646cb80cd019216c46f24dd99bb237a636186d89bcb0fd46f1cfc9073640b26f0c8870b2e222a6efc1671f4e0e6c7f04dd9819600ac31782609b7b033405f8091011600b400c8443096e19c427748f783d61002453c569108921ae437886710d6365c453885f0d52221c1ad83e70116006404681670dca36f43d088f707a60b541cb839907fe3e8c6c08fa091ef0d6c7a4839907a51be684586f8915b0fd46d648ab886a178a453cdc11115228e21a889f8d0a21ee3ee850c90d7219c47b886f10f6217c045808d0b2206b409883b510d521ee44f887f0abe37643ee808b011a21ec0d6811f114521ee2c9887b110e13dc44984350a19228e28784f7110d227e43788a30abe37643f888a703aa1aec1f386a9080a22ac3868833076e1b5444f8617068622b2453c55f0b76166c45348f790de23dc4334ddd82ce221a47bc6a9112e0f9c1ad82b31b5a36f40b388f69bb70d0c1ff4dd987ce1aa43d94dcd8f6e1e3a6ddc08b011e0cfc6dd4dc1811602346e64d89823e06b246fc5890aca1d3a45cc08b011a37046c448b39166086c11188b8916722cc10e88de9baf0acc6de4db38bae1792494c8a712520acc0c3c08f1b66061c0c4818d1f11061e6d9808b011e3cd40c38f549ba702440244dcd8b1a07940d54dcb8c3617926e4c4f70a1d37161598479208a3f041d0901e8fbf175c15984790c81069e3c887de82b7022c0148019011a056c0d34dc19b820e847bd8f9f03223d222f5c5eb0d493706045808d1faa3e040c88f4c9b7f1eb4387865e9b7b023c04683d71c1e1c4a6ddc64505e936e615983d70c7a1e763e8879c9b6b1eb43db85e29b67022c047808d1e9e3f5c0c88f829b631f4431e48f787ea23da427c84f0df136b61f382149b5708c417b4d89811602346c2cd891b0a3e2c0c68f569b1336247ec4da9848a10126d0c7dd0a1d367e2cd85809b373fac7fe81891edd3666045808d0dd606ac39381ac9b2f00a406481549b2b1c442874d938ff221526c8c0cd017e13ba6c7c4f71b1b18e44234d8b909214326c4cf8503223d426c2c18703123ce26c1d14d2281360614683469aff015c0534b0b963610c458542158566244a109c213042a1a92242d0870ab2165c3f487f50b75103625d840d08964dcc2424d7d8b8e16c26bdc10519a135e618581c523dd35de07c81cb01b535d633b84c909d535ce18882e5040e0b026b8c031192a422409b4d6f9ade3c2413990269adf0a1c13682851dfd09262c6856509fa09226b6c5d70bcd35ae330870f107135a694385809acf016409d4ce7820204147964cd180c24daa64bc05d006932562ec86cb0d49323606380c50cb1321e17e832307f24b1a63cc63d18770ab41ed4c318fde21643f687d10c9a18ec617c67b0ded30b6177835181de029a1a4c351018a0d225e0c2b30c9a412a583c40103421bb2575c36d07b529ae2c980a1035d298630d8c2292130e647dc490589ea154428748fd89ea15441b0850f0fb22152467c697071d23162c486ec827f162428e4139827e006c09c48c38c9a1be2460c7d10e6522de34a910690b71f3c4074445842e439a21ec43d003e1112428c7ad0e1e198a426c0f1014d21263ee87b2908b1b14883483f8b3616ea417c36707c11ee63eb87ff0bc619fc286479586ce0e423bcc367071d18fe42087b50c7d1dd6366854c8ee71b341d54771868619e23b1c4fd0a411d8684b82e08ebf1eb43acc7d10c811d3e27e851e8e771ed43bc47378d6a1bb2399c64d0c7d1cb61ee868f0dd91c7e0f284008e2f1fd42dc45838b36160a37ec2470cdb13dc32ac7eb0c731f6428746018ea61b922d1c231081d167e21385e2896304bc291447f8f6a210223dc55f0a1e047c0d781d50b8111de098839088e71dfc1704449867e100a21fc84106ae488c1eb442986ce0f6a20fc35707ad101e10382c287ab022404382b0857304c41c9419b866e0ffa068c19b01a20e6c81442b18bae1902124c1310a3d091e27b85848487018c3dd91ed227647bc005824c8453072c07d8106844b0184297880b21b605320f7c30107f5076618081a3a50605fc1fd419d8b1a06ba025c04b0149066e0688fc482e7044c2d1416f8c8e12da0b6c29b2541058e1cc9140810303d40404161821a071c0cc817a828b08ec11e8369071d042616681f9116d02f61a580d909d502760428063061606f43dc409b8bf6180435240998b1e446a03cc5910dd9010e20f841d0d4900e607a8824804302740b1803901ba02c40108e751cee010c78180e501be3fe47b381451cee39d403c8099201501e613481f71f2a41141c28397118a092a021c021007202c40b1809d00863fe404d80e11ece39d406e804b00f239dc0b0409b9ff23f947ca8245030e402c0f7873322f2099c0fb824c8087))) (q (q (ReplayFast.packedGroup 6 0x1aac7074ec38c3237c2760c3b518793afe19f83fe9d73083418b82c89d6f0ed46264eb593ea15644f44e738bae190440787cf0866179a72ccbcd182e294472c8c189cb70f941f68a6c97932fec5268bc917fa396635585d707d21d7a719c3e5087d383e2eb875e9c030f941f68a68987f0ed461f4df5863219626e5c73314ad36e632086810bae0f5c5e74d7d979e0fa45294d798abe15446054d758fe2204a618cbd107d2295249aca5907d22f5223fc47f0e6524ce2af89a09263163470048a182162282416c0e3105905ae139816a92470c04707491987ce36e248bc0631af108960e1822484070bfc101482581ee209248ac3e9223123ce72c8e5a91a319346184175837e05d244ac6b31be9207e07e8d74902f072c6be416d81fa05b20b1c1c102c5202e183881e900303a440b47cd80ca202a3b0c1cf1ce51d260e481568e7703d440044998dc20604018915901ae11ce75d804887ab159c71940b7862e1d22041c083011202dc39d876108e612643e680850112021c3f387b507aa1904491867f0b091d8623980890106021c44a83eb0ec1233600f848e8ec31d8449848cb89a21232463c4d511e5225649a864511991cee05b873b1129205619b84028efb088c170476184460b8475a877c8e771cec23980890106204c3e9849888e711cc35789150c8e190c465893312620fac23f873b8112021c39944738106021c3b089190e76190c49a88d107aa088c1f5847310291cee48c8083010e231c11183eb122e0b8439d83d492331914323891891c30db41d448dd843e372a3b0c7610c321abc470864711ba2332471c66303aa0c7c20248e18d5e245c46ec3d50bae203c3e887cf0f5a235e1c085e48ec31abc041808704460fac3b040b7816e3adc47188d7117e237447086ab0c320f542eb880f0f6a3ae275ec56b220d235e04480830c8e235a75cc7cf0bca0b644204eb78112020c75b40b78112020c05b88e31d6f190c46bc8e111ae23741ea88131d6b1f4c218849a816f238405b8eb511c2203440d864d0cc13ad646e86150c2e37a44754eb38c5e37a2756c4310bd10c7630a86d8820310c42f140b787aa2372058c6a10c1d00ee1cd8273020200ec0589141016e02bc18e40b1807609cc3a190d922761c6c12880b100e93aae35183ac9d4f0d9c1ee4ea3851a4b22750c2cd08e9092e0fb82670495381e0fd8e069d3331ec1f48a7e9d2f0fa45404e95886a35b2748c3ed07de2d1a747c5890a3d3a3650b89e593ca10d44f94e8b8c4a188c5974e87a2a2052a075c1f70616092a025c0eb00953a16103823c9d071a9420b8e818bb600d273fc6b7211a1bda73ec4130ead39ee2af91148ecf08343b34e7986160e5c4144e7781e601fa73ac0e500e939ce26885ae9ca316347284e7180a2431a710c0f51c4139be2c981ae9cdb163c2914e6b89ee1432727c1f71c9d210e42185c09cd317142d545cb8b961bb2733c5910e9d39962bb85750b1e13f42914e6187420d8a388c7110da9392e725846a9cbf1a8c34b854c9cbb11742318f109cb7396c83b846920f1396e23284672101396622d846108be41ea72bc1fb1055395618292029c87034c06084ad1c8613aa215c2690855394e78e84571e29394632286ec9c9f099470f4e3d8a3238f23a3c0d300ce009c395cebb03ff1d1c39541fd83fe07f43844e4d8d6a429a725c7c51075184618593028c1b1844349860c9c93163c3a74e478d6e1bda721c027002e190c2204d7b837635ea720c2230bd138fe0ea910c9c7b009c00b84429c771b1436c4e3989ea143271ac6c71c4938ce362806d00d213f42a44de380da01a40338f251dce14ac78d45bf8b7e21aa438c25322a205322dfc5bf01a6030431584ee8f331e6437d45bf8a9e034c0678e3110da21d436c86970d8a22042d8888900d601a46f183f510e20f74200815f03aa16fc3fa88850fd24b2a3ccc79910b138c636386d89c5f005c0128647048138b619f823c9c5704dc1c94e2990da21841d988689c4f164c09b4e2580d601a41b283ac9c47377c38b4e21853e01fa0f7c1b703dd387e17f882a9c370b2470cc36d07b9385e0fb8e15861a0932709c1b722c5384610782609c1f0a1c19541758af605d2706c1bb020a0532705c4230d493826087801d06d204d2703c30504a538160e0814c9c071ad48614e018356067408690ec9bff1eb43e8863a9bfb1f443f64dfb82ae0ec26fcc99b129a04844f74df78dc21bb26fac4fd0d9a1a926f8c4331bdf175c2f14deb886218742f14c318b3630c433f867d0c7644e437b4c318b3630c448f4de18d6e1b526efc55d0c32377621987b88a1319fc28485e69bb3178c24b8dd78fa620126dec7ad0f8e1272494c6cd0a8524861b5812b0721247e2cd857e9193191c05082f49173206c1ff831f0cc122be3e7881c915b022c0478337114b08c417848678732400a010c02110e513b67e683971f7d0086437802109da370442f8dd91b82365c443816710ce21ae361910690cf00a400c856b026e174445c44ed804221bc435892d11a60f9c6e088af06b6059c6eb8936804321ac010889c830f1ab41ad88ac8043033405f8de10042219c0c386c50db236f427441879bc2220a010c0211bc237644378d9709da08440c388a489db378406680c9017e13b445286c50db207ac27788a98cee1012276cdd910de) (ReplayFast.packedGroup 6 0x43e41c4821f1646066c66a413d8d5e074c75c84cf055a11bc09e8e0f0d4e1834316862b16351a9e09e846f055a1abc7078a0503a63ae426786a70c1a18b43158a2d07722ae2353c46f055a1abc7078121154611bc5508ca50caa138464d413d855a11bc503813d19222a640b3841f0f3e1fbc2c184e11a2904f650381d31d72133c156846f154204f455e86a70c2a1832353c4e1155e1a9c6e18de6827b11bc0908aa319421374270849f1d763274018801f0b3610cc09e8f98954318ac5504aa382ce091c880841e9543074c33c8311098e2a5254ec51115371f744024a97808e0ab42378bc90d5a21043f38a971c1e36e45e78c0f02ce294a54bcbd1182229540b38246952b0b240198eba94b32fdc54a8bfc91af13dc2af8de71b1e1faa3afc6b70b361b6a353c55f141d19b631186d48c730eac0e6811302f90dee07d84ee808f37d402382bd099e11bc559837a87b3185c330437b855a0dec2c582bf057a1b8484a86ed0d4e1a3c343868b07b219b452c86391e220fb454e8a970e66175c30b880f0f9e235a31cc6870d4e2a6c31c847f0ac22a9427b8e370e6518e61f6812115461d7c31c884695371a1c3538f1b07da2aac55c84f70e6619344078ecf0fb2168455085430a9e143c74e8e7294b30ab452c8aa91e220fb454d4aa9855a2aec55b8aa90d6e175c27b8641101e204c3fc87ef06aa091c533815f1c352aee1f681211c1e2a8c6a484f70a1e1f7441d8de10c2a1822559c4d30cb12a8e2a785550a863c2a52ccabf07da3c6a336c9f1212a19b45518a59156a185c559880390063782559c54f0aaa150c54f4a59a12a0fb45598a5910812ace78b854f0aaa150c6954aa39a9e2af427b83ed0242211c42087d90fce143c2bf854f0b42150c69d466d9a9a2aec6b284f70cda143c3ea8a598fce2a8a336c54f0aaa150c69c43d986f642541ec8f090cda2ffc6008bfb11832ac4399466da12a23043368a5914a6372c558c617152719347aa466da12a19b4549873310261fbc551cf6d048d2a4e6078f7d0a9e15542a18c028cdb305427b8733101e204c3ec87ef048e15fc0c785a10a1e19b460548c19826295c61084f70bae190440788130fb21fbc123857f031e16842878c090cdb153c2a143d9984e307c6128c1114aa2ff435b861709ee0f6478e86d510661f5c3f48f7a87b3153c2aa8543180d0dee7a886af07b22a4c357866d11820fb45598aad15622a8c39986b70bae13dc407837b0ff119b63368d031a36157c4688aa49c6f203c6c7c7d90706143a552cf7d1549346e4688aaa9a071abc1f681211e361d7c423855f0c7319fc31c466d8cda38dc55b466d8d5e0fb40908f1b1c1e157c3368d4887b31abc1ec8d211a2a348c6868a991a360fb430b88411dd21f9c2a78559123e340c1da84f3125231321ecca0f1ede363c5538abd07b22ad26c7c6af07da04847ba855f1b1e3c5e78b8d469eeb3d646a74f6f9a9a2aec6b286559bce13dc2af86549ea33dbc7a889991eea3ddc2af8f7d11a2303a7bec5d70c2e190440788351bc13dee123818f0a1d3dde4688c149eeb304c6108f499e92379a7b7cc27183e30946088c1917fa0f6635b855f0c2e0f627b6c15f07b93d9e87f85109ec71574336c66d1bcd3d76219812109ee21242884f59a146379a6fac4c71be93d5e1a983dc9eab20347a9c81b0cbd3d465fb8a9597fe23445fc4a939e220fb45498a949e9f175c46e4e378d5e175c707864107da204c71b8aa89e97153c8874ecb886617a26fac0470d621b84376858b094e37d43178e889d531b0c3044df59d76007c21184211bea0afc267823f1d520be255dcabb02423482754c6b10dc21b0c30986a506da1dba74ec6af1bf20e1c7074e898db21b7c362856e95272a4c4688a9a808f137402343d98daa13dc1ec4e378fde379e27b891e9b8743f46f04be18a0a1a92416c4f7105a091a546cc111832309c27b855f123e20b687f850c900710cc3dc88328dfb01742214047808e128439643d9a1fa247a023cebb08461b842678047094219dc337823903231a1c30440479d7600c40be81c7039a0f640af8ebf057e1b8416584a505f22f847a58ebb003e08fc7a682630d5e138475d8031003e04f420a84230842133c156846f0942011c3438901150a064465f8ecb1c1d06462ae819115062a34543859b0c3a10cc83e41918d5e0fb40908e0f0dfa334a023c6a50a9a15b44018e371b863aa46f38e9d1d12011c0c8830110593d3625088ec9e972f8475f84e11d7600c400f813d082a2a2466e8ce119823354090859b08663e625f0c15f1d7e0ab42378be317b22f745f082471e93175c3acc7590fd91cb6370872c9c671abc7194f25877225aa784ce0f1e1218fa791c43321d53c7e2a79106922729dc1ab89129e3b309460f870d0c2e3b4278dce0f08fe358a78bc6171dd13c46707847f1a393c2e707847f1a6d3c263268c20887f1abc21f8c909183383c3d688c11aa92a1678483ed15093c2666d86af1c1d29ce1f283ed14e53c1e1da8c669e07356c1da8c689de3154c4fc4eeb87ca0fb453b4ee98e1a3b9e4198de09dcb295c1f48bd29b731b943d687a10fa236e258dcb1b0772347a42dc85b0bc93b763e78ed29db30fb45444ed3886635b24c5c3b713153b4641986d494972f1c1f48a4a9d9b0ed41dc89589d972f641f68a7e9d8b)) (q (ReplayFast.packedGroup 6 0x129c76c8d030942344a681c6ad08de211c55187cf0c96340c2508df70d0e1a2c3044bc99db210cc30e856117913b660c28eeb094e3b641f78b409db33bac356846f1db13bae263848c9db321043f38c0f1bce138460b4ed38a5e3d0a5d4c2ad056124a61f6812112522ea2767c3891d530d4c1ed4c31824230c46b64bcb97962012752c36d15d61b1c3b383a89d3b1b1c1d44e918d960eb2739c3990a61362e3568d8a9cb71ab472cc7ad0f6e3b4a71bcd8f15d5386e1da89b29c17048466e8dff8866144c2ae84e1174d37d63638d209b9b1ab42b08aba9b9715847744dc3855a2baa6dcc6cb1bd9363e3b388e09b1b0c746f84d558d5a211c3e78d4d8c3a37c26a4c49b1bae179a6a1c7cf063a179269fc055015534a61aa82e89a171a5c36c4489886a1ab43d988471c1e1f4c3e7849b05aa3a520b4c12107da1ab4244846f1752342c0b44cf98842382a5d4c6ad16fe2ea45d784350f661f7428985110a9e13cc27a879f172531be0b480970f661f4c1da849b086a2bac637416999f22bac0b4492982420fb43568b7f175210d43d983b50fba2d5428985110a9e155427989291725342e04b8d0a9a4318c436c4d1b8d5a088c55483890d06345e369850e9a2723b47484d0b8f661f4c217849a9a0718546f84cdd8d6237da66bc3eb16d1311e3e78e9482d32dfc623822306aa05a2651c6cb11c132861118e9499372d0c1f78c9a993b047c5e54c9b8d5a2d0c60f8bf1086a025c3d987d3093532662eb8dea992337341c44c31900a201c3c887dd18620e22581c3b9160530c63418510980f03c40524bd18bc6426c6f04bcb8fba144a5e4c7b91dcd2c8e3158ea89637153c36b48499092144a55fc4f51b192aee30e8ee8954b1b841b68c9491b7167488647518ea21a12253c027154a129c17a82f706760f6c1ef837311b608fa552c02715492ae60af83de9563166c90a4aa98bae483a552c6e10dda1a3c1ed4aa38bae37fa550c0fd08052a7e26384ee95331b243094a958d7a168490a4a71898e3aea537c563141924c676c8be2924f00c475d48e98b3a34a246dc01b003e05f406b8eba8963163c21d84b091b31aa43558c228e671aa435788e8808f035c0aa4027808e164c05080270e66236487681ad1ace04ec17c801d06220b2246cc02f00620b2406c8eba91830794498473381aa035c54a472d8fd21c5a23fcf751ab511ee1dc8b00857f074c5ef418f83a63372013c047055a11bc0c7847b08fe009c15f8cc3118232fa15fc02708fe11ec156846f057e1cb4399846f11b10afe66b88c119a50af61588cd2804f11fc23d82bf057a028401384cf055a11bc46d89270142164c1568a7114de23443998ab11a2529be1568d1d1a2e0ac440987ef123e160c84384f302be29bc6824a719a1e230468549278142009c46d80a108de249c39682b10e66074c6aa4927924e1ccc407880d106a206c5388d3f0abe188c6f049279a92350c2eb855f0c82203c41a88dd8c3a378223fc47b057a1b840508593004e11fc46e88ed19892376370859308de23b446d8d251a22234468c48d98562338a3afc4f50ff111fe23d82ad0dc2164c476846f08fe1cb432085d70e66358a23fc6e10b2623b42378d4b1aa21ccc406881b0c3224d223dc8d9149e275415e80a1004e236c23d8d211a1a1d7c68a447b8142009c46d846f08f6074c5074027804e11fa23dc0a1124e351c6a688db0d6e185c6a0855f0daa20cc23d87ff0cfe179446e821716462a5e19b82f8951b140c01a4a7b8a2614341c28508831f063c0234a6f835a06ac70d86c90e4e15320c7c2bd031e13740138eba949f164c37088ed143928b62dd850f03aa047c53548d98dc20ab423788d9133a28b45278a6f101a1cb440d8bfb17fe3004538c617126929be32085d70e663082527cc0f182a23046094a2d8b2623b2396c0a10b2611bc40987ef048e057c263872c926b193432f48db8b2602440f284e3035605dc8d748d9857a0ab44ce88db11b2063a46dc4e10b261b8447680a108de236c48981d31331244e6118f491839236e46d818e8f47096c306472d9d7606b4379c031003e04ea353c67b0da911fe0698eba88f7164c419883b0fae1fc423d43c589de03ec0d541d389ee164c6f387eb0fd21f643fa847a831f164c04884dd09ca1cb40bb80da827b10cc5464047899e0ab42378047027a107c0c78e5b07da0f9453881d30bae29d20e9c4f707ca0fb43718641101e204c3f7857f1bce16845398a6f212a28b453d86b70ff2363c1aa854f1252296a0c7c6a71dca11fc20f86e303a60ab42378bc91afa13dc2eb864110261f443f78247031e29241e183c50f46193446886b71d4a396449a843f8b1623b20c7c46f08fe0ab420f8d7d0bae190440987ef048e203c3ec84f7031e10fa353c47f083e0ab42378bc91afa175c32088130fde379c2708e5888ff2f2c1f48a4e883f3bac618413d808e0ab42378a97027a107c35386af1c1e11fc68e8ab71546328a353c6af055a11bc707847f1a91107e0238a9703a63ae426782ad08de1a9c20f8a9909ee29dc1ab86af12260fd44208a650fce15fc2d086f3153e428436685d50c25107e156846f083d28b62b4879f8d8a150a20fc41f0d5e32447ae8ca0887f10cc288441f82ce107c3cf87ef048e10fa353c047152e32645538d0d0242351c1ab86af108e) (ReplayFast.packedGroup 6 0x26ba66dc47911a132f630a8de8994719f431e858119370ab455c4c6f83c6100a636c59d198d319e26684ee98bf13f42b3851c988b183c3058c3189ae11525efc0d521f52f2642087e70f5a1f442c1891f02be19fc32082ad07bd2e8e2d086f696df2bac3668d8e96871abc42387ad21f20f8c1c482e101263622591c62f0dbd2c8636286150db92c6e11183eb21a52c0e2b186231dd12b36370803506e63a0a55dc22321a52abe3658e368f3f13f43cf47e38fc61faa555c6230c3a357a553c303226529ee0aa854c94ab0fac4c24a4f87d62dca520c64311d928f63228df6887f0fac111843e91d3166c4744a2d8446087c566479f8ace1e7a499d0f912531a041c448a38332100243dc3eb16ed1e8e36585db0d491dc62d0859b1a65009e0138eea8ddf1b242ba468587da0fac5204655876a26922f3c61d0ac617942eed09b0da913c61118aca894f1a0c1234027804e128635986430b1e37da21fc847048f43e43e78389048e179a211c4311a910dfe36486a4857f1aa455d4247884e047c29140279dd6190c3708f4d004e0afc5fe86af1a1a11bc691837f17120fac1238d150f661fbc2c1815f1c323ada1bfc027057e3afc66042bfa2060afc77586431d7e131c2508ebb1bee00cc3478b23066a0ffa15fc247004e0afc237837f0bae32ec6628cbd0b3610fc325842288f713c46f0443f8c7644e47234423804e133c1da83b9186a2bfc31687a286ff009c65f42bf804e2f6215ec35511450646219818f9be205a643d8804804f009c3218eea827b42841aa8c44804f04f401386e1087d04f60c880270d6205a4237813d031e11fc211418f8d5a2abc5538a551252290a09ec0270d620af2013c2470322009c23782bf027a0dfc0c78d5a86ff11ec6a98b03174504f609e8c1e857f1ab45cd8c111a8e353c6a083eb04461adc2af86550f661eb415f87dd0f6e0dfc53d85090bba428215fcb9b1822353c6a083eb0d6e39ea0c7c6ad057e2ebc1f58f74804f3bac013833f08de06440b48a89014233540c78a4e8323440c0c8447f8dc2429a211c4cf08450af62678df7057a108e246848f09a6108a15ec593094d06460c88247898e30c20e9c4f71b1506460b486ad099e11bc15e847f03a61dc449985d7032213dc3428de70afe091c6ab815f07d63864551884118da1bbc1aa87088d0b175c3f687ef0fa21ecc15883eb055a2bac5ac83550d7e1a120c8c6ad173e2aac1f5822309122a8c5548cf70c9618548798593032237da499cbab07d6352a3b8c6ad08de1adc49985d7147a13dc5168eeb16360fac31f8aa31d8a428430a861f0c960ab41aa877115d62bba58dca3f0b2637dc3438e37076a2d4251eceeb147a2c0e1f58dcc947b28f42c98df70d0e38dc1da8b4e8f7310d43dc49338d5a24cc15f8ba107d621043f3824702be38647834933876a0ee462f8b2111af096c65141d38d5a11bc0e98c23182a307448985d709ee379c15687eb15d62f1435f8ea90ff1074e267846f1dd6074c6aa8933145a294459f868d0b2637dc343861d11ae153c2aa8543180928b627b85d70d6e1ab46f387eb0fda1fe43e8835318760ac2499cc0d167a157c30e88d78bae378441987ff101a179416982b083a711bc5298c0f182e12940e9463f87d6344a23fc2bd0d5a11bc23f88d70c7e2ddc66f892987d63d6231fc929057e18fc5b742bf8d5a0afa494c6ad057e336a46bcb6d19b2334c31fc3eb1aa911fe5ee8be717be11ee6f3859b0abe1cb215ec2bd067e131c2468027894e009c46442bd857a3bac23d8cdf08de129c01380a105ee085c6728cd91bce3b743f5447b88f6129c01388c906762c0a23dc46f094e009c05088c903a60cec23d42bf91ae3d6215ec46f1dd6129c15e8c15183a13dc6f3859b0fd61fa43ec87f5126628b215ec46f094e028415f8bdc82d32c6c15e86ad08de2d0c09083ed08fe1b3c752816909c218fc4948223108e210487c87e707120d546348de718c124a62378bc88c7f18fc6a94169891a123c0b480d900660b0a31fcd4708de3d8a23fcb4307da048435684cf08de11fc270848d091e24a406c8033058631bc0b4447f8d5a18fc23f86558d5a1954111884721f21f3c3ec83890d021a0c68b85e48c7f18fc6b04b438d5a11bc6088b4319360fbc270884118321f9c6f34c3189c212325e4cb9b1ec62e8a21fc4c7087e123232acb9b0caa2e8a58dc185094e3baa31fcd470caa354a15ecbc9030a3bac25382bd09c218fc1f681210d5a11bc58d884721f230c47078223055a3b3a618c46f07da1b847a68d4a963704842378dc307da1ab442387d90942382a31fc4e107da0484356846f1636211c42090f90fb21ed41da8d1b1862192c31f863b055a19fc575850f0abe319a618c6e1150a185433c84a1098e0cd411c8ebb0d1e00cc591c2c307b52c6e1f681211b9a340a15ec2bd030a3bac2538bc909c20fb409086ad08de2c6c55188470c961f6461884cf1bfe131c75d842388462c8a58dc6ad099e11bc6a584c71d76108c42388410fb21ed4591864b0c7619fc58d850e9b872e647b18ba09aaf2e7c6f38ba69a971ab46ab8f591a9530c611184331861344e1118aa8857b2f241f68eeb1aaa11bc2708ec11b860af2542c6ad1b950af635683ed10821ed40908185150a195415e4d03973219545d04bc9830a133c3708bc91dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c3fa854f0b71038e2cd86ab030a3ebc6aa870d0dca21045f18911199a243c3fa88530efe1f9c11186bd06c21bdc8438ab9061e12fc15682df05c2038c70985bc9f5f1aac1f58be317b6175c23c86bd09f2421c3f587ed0ff21f441a98c3b0c8116163558cb316ce32b45eb85d70d7a13e41f5858521423e2e0af8f569f07216c5ef8f829f0f1b1435585910ace317c36e84270c2a3f9a7c1c6ab17ba32bc66a8b6d07d61eb43db8fc89e9311e42444c6d823e085c1c84bdf93aa273c42d83670bae272423c8c6d06ce3a0c4e5859102622f7c0af85830fda1f447c5864098db1574416476b90b61dac6364c9b8c2a1b7a55ccab9259531b664d8f8318da275264dccd517ba18647e64c6d9f020fac7a4476b90b61daa4bcc47912f11dae636876b193640127c1cb6719b62dca64dc9d50b360d9c80f4c6d98da273c4ea836711a211e46568f6d1ff9216e42d89d2985f166c356870d1936214c617485b8dc2164c520885b13ad3e06355870d1082214c3f387b519453dbe27e856718be1d3c094812f08722b32651c59b0bae193465186f690b7216c4bb4c799f0e0f7242dc9d50b263dbc42d815b18f2166c2df8feb1f01326e42087e70f6a367c64d863c9f03164c7c08be319820fac1118c5f084e18648694f818b2619347c0856718be1d3c097843906e640527c0c6191f5d31e666a864d18f23f6465d4c7998be109c30c8b21a01622bc6f7485b9ede1dac7eb89d51ede1dac802859b204a1aac42d88410fce3e0a42dcf6f0ed640142cd83670c9a31e47c08b21059f175c33082cf05b2216c7f44b2196423dba7c0cf6f0ed640142cd902509ee0d9c2a783dd02be3e02812c3671982407e326901598f2402e30c865ea00b335465d8feb8c9a3f627b7c6e10b2629047b78ce31ede3fac0af88e919963ff46694c53a00a3a9462950058d7a1bdc3268ea518c13fee1f58ffaa007186431f4f6f9fd6057c370859314823dbc03d8b6b16ea3ff45b64f6f9fd6057c37085931482275c63686ab1ede1c3442088530fce40147fe8581199a19f48015005998e335435e90038c9a1bda7b7c6e10b2629044eb8c6d07d6273c7b78ffd17b53dbe1b38c6d139e3ff47b7838f026232e27fec6bd25961fbc42c86f70c9a27527fdd0a325953fe635e86bf18ad3fd63558fe69fe719347f4407b8b3601ea5dcc6bd0d7e2ee25a1c22316853fbe2cd859d13ed31b62cd8c6c9fd70f741b3815b0dc2164c52090fb018a03642774bdf97be340a7f4c5d70c793f9e8688dee9fcb08744ab4fe1886639aa7ebcb731fae2da27efc8af0cc53f7621981d29fb718847db4fd796da3f5c5b84fd98c32377c7a94fd78aba3f56219861909ee063a6d8c7ad0bae36c27e6c6af16da18fc66947e38fc614c27b7c4f71edd3e067c085809edf16043f587d91ede15444e64f6f89ee3dba7acc511153637ba5f8cc1117e23d745fe4bef97f62fbc7ae8c0e96f31aac5bc83eb04462fae6a1884685bb10cc2ae86ab167a2fac2dc87f50ffe1ec43868e9505ba127278bcf591e2d3f262188d6d04462db27e2c3eb12ed3f0e2b386d6988f311c4234fc19f822f8c2ae8433149e074a7e0cf1d13911f1640287c508d93efe10b873e97531884563482d88f210d4735882d0fb6057c3e88ba907c13ee620b84409f6f15740c84faf997e2f645b48fa98d5618fa7d3c43503a52c065b6821d16013e963558aa89f4710d47358fa1953617a27cfc4351d2a20143ee850d09ea331a7cec435031d3e6e08f854f0a1d3e662a3854909aa16ba7cbc1a90356014c09d4f95863638427c8c0d709d13e3e1db89a4969f2d3c2dc4f8d9e3a25e27c5c2ad08513e067c087ea9f13140c3524f8782be367a7c2c4f706ce157c7c087eb1f07367c0af8ea69f031f647b7cf6f0a1d29665f48bf717fa11e452c4f7d823e44427bdc5a11eef1f9c2c04f758aae27a27b7c11f071d3d8e5ec87178aba1c5a7aec42f0aba433c7354f598fd61f647354c4998a60ecc58e4c4398920ecc58c4b0d98860ecc5864b4f8fe2208a565cb4f07662b2a471c70d1036238c4214f519e22015c0d64f4d885e362a63cc81b1032203484586f70cf631e21aec64d0d7e1bda091c42f21d501c61ae807102453d2666d8bd69e370ed44d6471789ee10bc78d8e6b08f21f5c6ff87169e3b13dc23c855d1e3710bc28684970f8f1f1c3ed4f1789ee1602788c1a9035a03b405348e195d61d9c70c817902ee23841d386cd02ad3c2e27b908e9e1319f46c54d9f89ee367a43dc87b17cd3c1e26785429dbb0fac76cc32110a13b3e39390aa97f3158c2b08bf89d8b0ee44ae4ec1942615744fa4eb79a26263a75ac0c917bd34ce27a8d8a9a3334642ae8eb49a3334642b08d329a3334042ad8d189d5311543064e83811a0f72699c5531a65391e1da89729c1f38640bb8e0b82ae0e9a6ffc59b18211cb696585970e59372e307860904b219626e1c3671b1f04c41c74d898b3a166c6014d5f890e13ba6aac4791791354e4cc85591329056e05f80c903e2056a6a5c17907b935062ad89f886eb2e7c9658b9486e70dcc1ba80349a37023404581ac9a2f26941d9895c986f1aec35c8c369a2b07c40d54047899e1234023854c9a2719544ec458590821f9c9658585195a11e46664d03835206b407681f094e329c425b4ce590821f9c8474cdf876a) (q (ReplayFast.packedGroup 6 0x33cc11186bf06aa11e442390a1091213cc6808591048d04a62eb86ab0d7a13e42d090a5027a2fb2022c04517220fac60240459d4a175c35585a1133213e41f58b7d16a211e41f880448107175c3558c0d172e349c62e836104461af41aa82e10b2204a48504027802a3a942c986e11482086401383df077e06142eb86ab1082422c0418c55180a34c435f83550c9a0d7485085791545020e42087e721161af427c85a1152a428404186f70b020d641aa865725bd0f7e2eb8c0d172e349c62e82230d7a0b861aa86ab108e4284170812989ea3422013c5d70d560d840948b3f180a306c1ef85a10c9a0b4c013808282530fac5c88b5102522e921efcc0518362ee42d08b9b1d662b8a1b0cc0d07d62e5a10cc6d7043104a635e84f90b4204a210cc01513a1080638487fd1b65038e1f8884681072ef41ae8c1a804f44e47f440158402285410080e3004e1b5c00a8ea50dc2084404186af0e1a214c3708a050b36355410c8c2f13c219342c98a41142d08666258ced06ba164c5208d1c8107303c2cd80828403009c00a80e31d4a080410c86ab10821f9c5038361042227c21b0cd9f112e057c23e83de8433175c35586c50dc23e1c42088470fce08647c08d55092a13dc6cf815f06c226d448889a6892b175c5bc8593148227ca10cc219044625fa10cc5d71a85080607186d7133a1aac07180270dae00543708f870f5a1edc1008f811aaa38ec30a8fe7086608621b0c6bf1eae428210ccbff12222fa2100c6c51b1a2fda013c01501c6009c3b5899b0d5e08046a384b11a6908067528015004e1dac4cd86af1ff223a450286e117921c346aa88530dee193431a820119ea244469b4027802a038c10c85a9004d0b861aa86ab07e20b762798246804f0b742c88027140e27f435588410fce4b2c8438ab902be0804156868116862612013c6ab0dc2175c0138f811aaa2f2410089ff12222772013c9f70d561eb41f187b70e1a214c1bc8ea50dc21af42ce86f71146282448880271bb62c3411d83611ada406424a863705c225fa1b0c21f09e10b7616e86ab1d4a1c343f0885306c227f4258c8410fce4b2c55c815f011e11f65ab90fa86c334ac6308d0d0d7a16741b0855109ea39ca16ec6ab1d4a1b842eb884705ba244423e8d55179208045bd86c30446350a23ec6ab0f5a1edc23e8b8f19fe3284678447d9bb62c3462184350aa234ca16ec6ab0e1a214c42385d71d4a0b747c08bc90402341462c84f71a510b762eb86ab1d4a0b747598c4885bb16744518d0f05ba318a1f8c3550d821fe216ec3550d821d7a10cc0150ed636248818ea517721aac386884110a61f9c37b899d0d56175c3268c13181213e4100891e80f7057c0d4401581c63a94370807b0dae00544bc859b14aa020e60f8bbf0106308448882dd17dd020e35f86c50c9a1b6430a90ee802b038c03d86d70d8a3a9400a808304320b7469083eb04760fc42cd847d17123d745bf447d87d63e342eb843d16f22b1c5d4821f086218ac80b42199d4a1ac43248df70b223acc1f583f10b3608621f8c3eb1595020e759808282530d5462940838dc2164c520801507d601ec75280830b7e04a410cc21915a20ecc5aa421987d60fc410c41298b261ac423f86c509fa159c62f84b10e9e10e40948acd019236647cc43f187d6261c1afc55d1c4508665638b8b1696087c608408387d6166c4bf401581c601ec36b86c51d4a020c110801505ba34845f8821913250b76362859109fa159c62f851f00b6110409484130f3e04942a4421985ba13dc38b8fb70c422b6a00ac0e300f61b5c0418ea50d6206141df86491bee164452c8eb3133a088410c88bf002908661108b9906be0864573435f99b62e745da42218b36265a041c0e300f61b5c370859314822d342df8083184a2114108854f1c462ff2041ceb30dae1b842c98a41169a1ac423f80831d4a06141df8015173208843268b9d15922b52110c6e10b26290436286b111ca2b9c10c8f6f17fd086627b8fda802b175c3718b3d117a0fc459a8b4515821afc468835d173611f442982190442005427d835f104d2e76362864d06ba215c387831d059d2e665dd885b15c21afc10e8b9a969b166c6ff885b0c9a08447ec8bf69593087430d8db3115e0b3a03dc07b0ed6266c52ac3eb130525e660783eb173101ee07185a900f61dac5ef8a55169a0fac564802712f2087c6ed895492f3166c6ed823b12f240625a6cea5173a2d346ed8957043a25c25cec59b173a009c6ed823b203211e44c84bdf8ed62f7c52aca5513392f7e03d876b17bd314e6c9835c97bf1b842c98a4115933a945648381169b2d343268b45043a3acc5734b4d9772166c37b8853101a3fa416989709593166c7528b9d07d6261c7598bdf15922d34608c6bf17352f7e35e8b9b12a92e762cd8ea51d662ee44ab899f1737193430d86f7121f484c6d9407b8ed6243c03d910310b524462c98a40921f30441f58b9a80f701ec32688a310ae1c3c80548a386ba314a42dcc1307d62e7203dc07b07d636223b5c0e30daf0d9c75388a3071d038e4e9885b0ed62f7c7c180e30d561b5c4878d5513a9243e6598f871f8232aa36bc85b0ed62f7c7c180e31f8a1b5c5f28fc31ec51b5e5b383eb17ad161618e863e840321043f386bd25963e2c10040e38b3616140718b6b16ea2dcc23c90870fd2) (ReplayFast.packedGroup 6 0x14343ea8f7b19990c7636180e30bce063e27b8433063a063a3ecc4330c32063a2f3c6e1002a163452087d9198512562d084950dee057c42985e707c11f661ee815f0ebf193424a875f1705125635e85a109f235a437b40e38dc200542c68a410d863a940718a068287031c2d940e392fe175c35584950286318c69684f50fb2216c0718c128fb30e3c36c811f0c2a10cc7ac41438c9a0c740a144959a1e12547598b188f3f19343afc619028511f63558cab198230d465c908f0bae11f22bfc5810fd61f647f044e389ee13e468343f189c6136c06d43758b22147a038cdfd211d005600a8a0d002a0dd4038836d06ce10b21bac37516de1d641bac37500e2005421643759b1e0fc45b78071002a0dd4216c9b1076a266a1f8cd4b0afe0054038837511d21aa4502899b076a2d4c62b83eb08590dd600a8071140a3e144f7413d812606ba038c375002b005409e836706da0fc40388f03183101c603883f1027a0d9c4cc407180e20fc409e836d19bd0fc609e83f10ebe1e7c1b68e1a8f3f0fc400a8a1c8ebf04f41f883671339160e11183eb192235b21f8c3f100e2158c3af8071027a0d9c11085828ed71b6c5a240479196011a3afc13d06da00546898367131d0fc609e807106da0fc4723443f8c9a186487743df8d5610fa038c01513120054355813d06a60d9c2eb80710d4626842c8843e84331684216413d8ebe2dbc10c813d19be0f7a3afc21907be04f466f875995d61d9c6a58e0e843304f410c47178d921a94371c5d91d0118d66a583db07ba1d9c0bb8dfa885b13e43d987ef0c6909562ed82550c1d0f7e09e8a0f07be04f44cc43df87be04f4371842d13020e3c1ee81990df2259c97f82d314211be61db89ae8dc704f44e8468b8872148a1efc13d002a0f7c60e468380ba1104298c033047913ee3f2853087bf363c038413d827a158c1ef44a78d06160221bc11f086d0f7e1ef84a7027a005427d86f90dc61a2c37cc9850b361aac1f583b51dd244341dc861703aa2abc57892ff18e51a2e3558a4f0f6633343f78f6d259513ee1ef84a7027a005434586e309f62dbc72344fb8b361aac1f58e3f09f51b8e5b78d1289f7166c35b86ab04460fac38686e51792214c3bf86f707fa18dc27d468b9a960fc42bf8e4687e3175c35b83f087bf04f42b183de85a71934169465790661fa431acf6d0b01179e156880d1fd10f7e1ef84a7027a166c2c1c8dd10761fc495385ba8aff2bac3b38e0e87bf0f7c4c744f18c3a12c66f088330ffe3532253c13d07be265c5578f1a87e3088c2f3413d87be005403884b1027a2dbc27e85910d56166c27883dd02be0fc411183eb108e1ecc3f784a70b010fc65d78b590bae30ec2cd83f1176212845c084790eb2160a278c3dd02be30ec61385d7178a166c1f884f11852204c25087ef17ea11e42c142dd9a26268209ecaaf096201c42c8801507be1aac1ee815f0afe04f469d8c5b172a175c1aa86bf04460fac42382dd214115fe2cd8c0b25961fb41ed87d1055a13c66138bc50bae19041f8847909e230a209ec4f9027913c62508bf4894f19fc2534437884e14921efcd8f00e20f7c21b8f8509e2281a2a8c22d046a00d2278c55f1f0a1adc167861709e20f741c7819925fe2822278c61f12c910de7c28cd50abe1adc30e82ce87bf27c44e5807107be10b44f589a90b360edc4b090e7042e0f741c78db303321ff497f908b06ba27ca1efc6170c3e25841ee838f03324bfc4f9439f87ba06641c74071802a286400a8071174e13c460e822307d6356c72d83de80e313c400a83df0d5601c45a38baf0bae0e7c347836d16b22e7c27b839d0fd6203c42a8d57194611e45d8816917010e7e00a8b9f09ee0f740af8d9f0fd60e745578b58873b0d5435f87f880e30f7c278807106da1a3c1a98015073e0e7450e439f802a1aac6138bc50bae1afc60a84f70b361fe43f5880f10aa15fc6518479185205a45fa407187be13c400a86ab00e2309c6a783eb10821f9c63c4071955e01c41cec2230d560fac72c40718bae00543558185178a305435f84f70b360f740af8d9f00e210dc3f587ef0ff221641ed839d073e0d7437b82ad0ece30a4325891308f22fd40b4868b1be6398c2a08a9889f70c7c16f44f1843213c4216c3671a9610b2278c015143a00541ef83670d6a12c42cd873f042e0f740af8d9f0fd61fbc3e788591d2a26dc1ae89e702d2287a258c01514151256326861b028512262818c94886f166c6cf9287221510b657587671c6e1b3470743f18c9a0d7489c863c86eb005450c42d38c2e050a167cfbf06b1050e35581430e1a2104554881b0f6a19841668fe882870b3c40d87ff101a36cc1698fe8827b1aac09e85d7175e3fec6a7413d827a0fac1ba847d16b104f642387b307e21fbc9658c6480e31aac6058c1511d6239c6138bc51af213d42cb92cb0bae1b0478b813d0fd610b421b81430fb21fe4038890488fb0fc43f543df802a27d21b0c6ab188d0d6636a909b1b650b863ff87d71b6631b42874219802a284a0b4c64308fd04f63f1858082532a6c6b64083995e331c580843509ea05a474a40278df2206200ac027002a2832013c027002a283a013c015004e08644c080831332088c36285d70d562faa041c3eb133101162b386dc804f175c35580151d4a009c10c8083008a04a45c88c55180a))) (q (ReplayFast.packedGroup 6 0x175c355857916762e0c5a58b8519ae13e469441d3802a163437088ed0106153c0e98635002a163437088ed114e203a31ac6a30b0712b428e41d3802a229c0bb808303a6136c0e9854f0d5615fc64d863e8aff154c4ca41d383a6330226dc55313f905de0418177057a2ddc0418177057a28740418177057a1e7c50f439f8d92182a0bbc54f073e005426d83670b1a0f742e981770b65150e2a189f48af3154c4be45438aa628021cfc367073d137e2038428810711f404142d9936e0ecc4b7412f8dc200542c686b30dda079425684b309c614740d584fd0afd04962a481250a85020e041836d05b1020e26f812f010627542bc897689bf1874097408389be04bc2c1808305b226742eb80150c3a163431a84fd0a3a109c5e84635802a18742c68de110661ffc6f784270a3a1a5431a44f38caa263a26fc015010615943ac82d9825e1b3c2c18eb682d30ab4320412f8b060b64097869706da1a1a097c0830d660054416816905b2163437084df11be13f4097851d09e61b347dc44f38b061b8404186b3105a00540b484df11be04bc2c682d909fa147416e86c51f71137e04186b3002a20b40b482d90b061aac26f87e510f60b7442a8e8f07ba057c27947e5802a0b6441680830fca215426fc0150b1a174c27184df0b6521662c686ec905b20b450e882d143e1e7c4c4457f8fc215fa42ac19907b920b616c85e7002a163437088ed0c92020c41684ad18bd20b600a80830b1a1b8447682d90c92203e1ee857f02ee1f823f2c8b71d1d13ce1b6880f09e6282c67289e685b31f941b68d4b010600542b282d88c8311bc320480f9a9e086469d47e5810600542b5858305b91a1e88382dc8aff16342bf81990ba5179e34b91068b0b0aa432882a28b07370c041457f895a14922bcc22309e31adc1ac40e389ea2c72041c47d0106038c27889f10afe15e45f18b73196633541f58fa68af3038c04184f113e215fc0b486871c6e15e22bfc6b502d232cc21a8cd51cd61f7441d88dc89e3020c27889ca8af330fc5f1450d98763fa209ec6b92229038e041813d01c50d762a890e6827b275c30b880281c7038c4f841298c9a35ac6f040e396d20b4c4f94083802a038c1a9868f06ce0db4041835d02d214340f2813d0af204a463a83b325fe2cc2094c1e50d56175c2bf84f7086604a444f82230d7e2d622bfcc6507664bfc59245798d562fd46138bc5182a10d42eb84f70d7e227a09ec01503ca16345c68d2319de300411185d71a2211e421885831a92047c09e450d8d1e05a41b683670d5621ec662850d19d2175c2bf84f70af234a45ac457f973e216c67b450d90f614322bcc223025210d465b435d81c6020c1ae450d97ea309c5a38f4918290d761b6836706a60ba41ae880f175e15fc6a7435d984e30a47ea8c1485d31aac5c68d23180231446928d1107d6175c174864d0d561c3455188530af20d72041c015114e143400a858d0dc223b4324868f0b0a143400a858d0dc223b4324808306da1a5c36c86311a2d020e28680150b1a1b8447686490d1e020c2c2c1e50472100a041c36717c614341b3836d06a61aac2eb8585010613dc5dc8433113d161634b83671059143600a88a7002a1c7c28683671982335427b85e68a1b005438f868f02d20d9c28689cf10aa1f9434b86ab0b09215627b87d917c91436347816906da0d9c286482d96d21aac2c28bd88a1b2da40e9ccbb132632e46618c3509f2186428640e381c60af450e885501c6074c15e8859105a2e042198129042e088c8738bf490b321540e980e3057a005442c81e51d061634370892b1146137c1ee817721ed228e3248737173e33dc60a83eb10b7088c1b0485999b220b465b485581c60af44fa41d381c60af40e988551a462ebc6a7857f184d21560e98015088a1384407c84509ee10cc3ec81290fdb2ec41118c28888b1aac00a8b8d180213848018d2483a71ad40b484451a462ebc6a78d650c3210cc73581d31f41111640786b502d21fb400a86b502d2211427b858d0dc21cdc0f284b31cde047c28787db0f6e10cc2228d6c908b35443268ec30c3220663ff8f528fdb1fb45c6480f99d2203c2708014825304a4735480f93ea33647ea8cea8fdb1e7c69247e596da3f545ba45e788662f8c5278d8a857b229c00a40e381c60af423e8cc519b232dc4168ce88aff0fac7ee450d8d82080224ac43117d10af615e847d8e3e005215ec2bd07ba057c66a85e713e10af624a80830fca0f740af84f90b4215fc75284f908fa2f62041c08319fe2e3c6788c0304463e7a041c5d7002a163437088ed0c9232ec15e8df501050af627a86bd0d5632bc61c82bd17b912561ee815f092a14343f2c9e9105a32b2286c5a109f215fc4e5449593d632bc2228f9e81c7005407184e10929138e0bb8eb4892b287428684e3092a34f43ec8d068fc73ddc42044958d7a12543afc64d143d14366888d2f1aa20c7627a87d885b30f741ed81770ece382a0c7c6bd0d7e316a071c6e1002a16345208d4b01c60c743af815f031e27c427b84330a1a1f6c3ea87b70fce16042d08d39172618642f481d389ee14343ed870f03a60b64331418f802a038c2c686e11482063a3f0c4db0b651d7e00a81e50b1a3a9c7cb42018bae1aac11183550401063e361818f07ba057c3af89f2863b038c18e8cc107ba057c2f3c4f70866) (q (ReplayFast.packedGroup 6 0x2cbc30c8b3297eb18943108d6297cb00f45f24bf18d6623125f7c26f16ed2fae016844097d34b6c1914be584f601d25f1c49907952f7e37684ad17bd2f863ad81dc97bf08e407e84ea97b3030c06b84ea97a3286450f8a1d0d5618647f34bc9812e26225ddc01b17752f161da899e977f07e41668c86977700c42204bb9872e3eaa5dad01d0c6e40c25d7cd8913312ea6106831704c12e9e085929102a92e7e189834e973b340c0e481a8920b044c4824b9b84760d1c5ccc36500b20e3a009c00d002620aa5cac4c50b712e4e32282f29723042c0ac4b8f80ba09025c5cd0b21cd2e0e12c80da930f1764228860e91f3185c478c6ab222a19ec90748d582624442457c6a30d2e151a40cc6b5130d1fce32688191b651fae218865f115e178a3a5c69721cd19b630b84330ac217a484d866c8e67096c1d347079c961b5237dc5d70f6e1f445c185e48c773d5431d452da1963c1a27dc6ab1b611216047831701b507f60e18706833303dc2e287ea813b190c3a5403b813a00ec3678574813b0664444403b81a6033c2d88889013a00ec0cccb95113500ee440806900da01ac2ac8b911bc640ec7e8803b1efd02764408b930b7e034c06785b11136008c00b88d510d216fc3998023002e04d435e88890ab201ac81d80691fa201b483f852d09f6378c04e81b507724afc0018482813b1af4444855900d640ec0348fd100da41fc29684fb1bc63ffc0cc819f1fe23de406f88850ab21af424285bb09761fcc84581fd0df60ee404e48d5830a04d210cc219173122d62ce888884330864035806911aa0ed41d388f084332e2c5c7886917320ee41da821911f222d25c5c88917322e2c2ac888091f301b4035806717361834154864b068639fc31188f89737034c060862d09dd2e3e5c58b9289f72e3c88b839b09f52e6644d8b8b172f22245cacb910b7d2e4e4448b918b3a22025c7c06b00d20e641cb8fba97171b1444d88690d9a0ed44364b898d9a3892384c3530e112e166ca86d497073fa410b82ad05e52e06322833f0cf12dfe18f83fe96fb444411f42038736080a2b4c6c50ad111fe050847e91b31abc46c4b7b806635c20ecc1b703b12de61cb80ea92470c04941870b12452dde3b4871b00ea00141264b75810a35ea5b7c4e109152db619d823105552d66355870c96af0cf419780da8ad315a436e4b558462439a5a9c1670b012d361b5838e968b03ec92f4b4384621cfa598c2f905ee0cbc1644b1d93260ee44b04b0d8b36442a580c0d501ae196216dc08d01160b6a56ac08b012212da45ec8f31e2622f47934acb8fda21ea564c6950d2e047255cc6cb04b63112554c1e525fd2a8e2b1888a95371a8434983aa8c07180c352419d83ca067254ac4f70a212966365860e901f0d0c40781e325fd29560e390ec949f06bc0d5810d1acd1f8602d813a8ee31dc43f08d449483030406984e89413140c2124a07811a43b4067803494071b347c44269a0363c9c134903c917f22fc4ec49f98b3a444a472c1af0356049c472498786ca325216fc2b305bd25e62b18ae291cb023401a42db817e032468a42d581222392168c2d120863dac16a901085a30b4416682db1ed10b467af82d1201924ae1cf8ea8923f1bb496281aa9227030c7c84905839a055a475c0d525a123a610382c691cf0734089815491cb105401a48e1867e0be215bc637056d237629188cb8d460e3a0a1c0c3028522fe762898e917b116478c480f901e19e245bc6cb0fda1a92451c41310a9227e2b18d4090f71b345f0485b824e00d242ac36906d600d23f6c36f0fd9086603582188a6b14d435248458c823b02416d08520e21bd4841480f899a13a23f6c37100691fae26584e88fcb32241fa8c408fc31674697479f8ab626523acc9970b42265236bcfef140616844fc46878aba3dd232acc7f0b4231f231fcd6f05160a1c13a8ef88b07345c4ab45538d8e12ca286c58d11d9138e08781110d49063e35b818e89670dc41d4447f8b2605ba222c10d03550ba62cd8f5c843301a41d341d39396154c4e6417783a615544e6412f91c2020c0bb8219002a16342a781e50ba61654270812f0c6a18742b089a913e61aec15ec64d21dd086600a80830a9e05dc270812f04320ba436b82bd1aca348c5d78c270c3210cc58d42e9802a1634041854f02ee07942e9821909c2165409784e3057a11141a9868f05d211fc42284b309ee06ac0ce815f023e10cc7b38580888b0f74222815f108a13dc2c084330fd61f3c76187ed1ad9138e36b8176843300542c6854f03ca174c27187e082ef0054270808302ee2dbc10c850d0ab63332286c0830a9e05dc10c910f1439086604181770b062dbc10c863f0a1a156c5b542198106153c0bb8b6f06da1aac32a8687221e0862286c36d0c3a1d641118db30ffa1ed4286855b199d1436326850c8eb3156c5ed468782ee1e7c50f8f4b010519562c181770c7f0db46c745838106160c31a863e8b07020c31f85830c8118fe041863f02ed086643d8cd904322e5226dc4db13e118fe2a7910f16de150a0bbc01509c205dc31f8dc309e519062b0897a8c7f25dc0bb80830b0618d62b089f08b0715843cf89f285bb156c2b089e883a7156c65c417782ee074c16e457989461bb20e9c0830a9e00542c686e111da074c78f858d0d2a160a0e9c1d302ee020c4c28015114e) (ReplayFast.packedGroup 6 0xa3c7988f39060207241328f45122a03cc03380db090a095c79a8173059a07e4796832507f2202a1dec31b18c5093e79c82651e8a3cac1de8f43049e13547a085c907321c122e4cf390f26463c0e581c10732052c29384638b9216c21decf39077a0f0637a8f46877b18140ed427d8bc209f20edc2651e8a03cc7998e7704c60ef42318f410e72194c79e81db2192194479a801f006e3cc42f081fb186214ec72a8f2b0eca1d7411382cd1e6e0e6c1e046538e723cec314c26508b23d12231c2651e8a1ce42318f3a877b1ce41328f451e760ef42318f40877b3d1c1de8f3b04ca3d147998e7704c603cc2088f310bc2385c22c876d1e7a1ebc26485d10c5213a43678e64877b3cec1328f450cb6118c7a085d10e9a1bfa132c3bd1e7a099479c43bd877a17e479943bd877a17cc7a3454b803e431a1dec0f30a963cc473b82631e722de43b4879721b20a7c79b83970f763cac32983bd1e811eee79c84c9039233fc57443bd9e7207041de855b029509963dd8f3304ca39da438c24b1e611bfe22c8f3c87833ce437f8f3d07824324293801f0ead1bfe7108d16878338847a282451e620a0407a83c100fe1d0c149913b01d63cca329c1c1060221c476a80e702d60a1479991bd02fe1c2c1fd832306560efc16580b71e6a021c37f86530c0a3d1a438c31f01e6093c328807f1e861bd47a385f30c0a0a8a1e0c1c10295076e26b80f300ce023c18c8f3901b6076c18581c71e563cb41d083c10e8644ec1258f31048a3cdc13682508783383429390c9003e30c2132c0f30a963cc41318b79247e1e143b490d90eca481c14f8f37072e0c2c0fb82651e8e0f0479a808f063221c406b81c70392346c6a08f2c90e3019c5a243c184ca03cc2a58f310c2a368c16692c7064a0f046df42538b663d0a007c1c100c20e8400591ef245648fc00782528017002400588709ab7021c0fd8e4f1c3e3cc4131826f107a3b526abc2fb06263ccc79c81fb0742355612991511c19354626184bf1e7a35362678f3e9a8b18146a24d4b82aa3caa0aec5270a5e05726a3c0fb1e5d351679e85f51a8711847a24d419c1a3caa69cc5271a7234ee3b490d90736052a69cc30d0736094269bc00f0499340613180f7107a340269ac06701ea036a699c45f0b8a3d02698c3bf030a05ea183c087060e47ba697c4cd1cd134b614585ef1e89325e20b8c968b8f01ac6d38da517ca01d47988037040a00fc01a84171e75093e39c85c71b4e03cc1278199218224447324d2b9d6615d2693c1b1036a06cc7958f2d0a72044c0ab440985fe0c0c2048f329a3b2de479c415d82ba3caa13ecf351e623cdc17882cd04fa2b3a68bcd171e89117622e8f448f770994204c5f51e8d099620482651e6d102614f8e7684cb42bc0798e711e7634740278f3104ca3ccc14b807e84cb099420487bb2276385a68ec5271a3a349c7954d1d8a5e3474694c4cb1e85349e0e48157003642ba68ec5270a5614bc7a088171e85346e079806703b6036c79581cb1da5345e39c8d1588b23cea689c77b1e5934460438e569a1f06c40dc81b51e863cac26585c50a7216c2686cd0b072e3ce2685c251105245e40008c4a9a1309c4132826f1e8a3cc403e8ed49a0f127c79d420384063caa682d3031e55340e8578ed49a03099c79844098812130c2254cff8a822c2637a8f428be32c242a645eb8be217aa67bcec118a315846284cf5a1ce4444679c059026d33c64e389b7042b0f9c1ad821498e7191419d8c72978f33941f38bc6987b30f41fa8c8299db2d241fa8b5a83af03940eb4ceb82a61b342a34ce992f624f4090897099cb0fac1f28b5a99b313143c44cd792ae2584090893a99ab3354804828b1dd9335613f82811dfd173e2e787a8999f03d47384ccd89fa0dfa65dc13119990aa606580bf054e32ec1544ccd8b22346a662c4f50aaa143a650c08b011e36aa48acca10c3a224a300c601122932f60ab83aa997708c41a64cb98c8e429a65bc7cd115a0082657c6970d421822656c25b055102c634b80b0919f233c36c45e19e62178479d4ca39dee18dc780482f89fa15942a447cd811e023441743cf8f9a0f3c0ba4ca1997a227264dc25b067618b41514c918c8a23b2643c5dd1bdd31fe30e8c1498f303bc0524c7384620bca636c6190fd531961f7870c909f19344274c6389ae076a630cdbb00412e8630e8968964f2b8c60b821d167d28b65168ba104362c9a62fc49d1bae17a262ec777048a0bd262dc6770c6531662b0899298af0ee44b34c55877225a2078c4a501e2131c2754c5383ca174a628c56313d9312e38a80749893286430c8a1e988f26841118a1887af0d5c15983d6873f18cc1cf484f8d7e0fd41f4884e921f243c4614c43838e4d9a37dc31f0df501e63598078988308746d94c3f8a6e1cf261dc4211d750b7e1f382de91df00744774c3999be2662565cacb006930be13f8285184f3f7c2f44c258dd606aa5f4cbe504f62fa260fc055109930762398c19882a012260acd4d0ac21772608c8df0b121594607c05b0a3930361fa835b07a1302e2c88522968b023c18c8b44980b0c2c12842c185960efc16042558d9209544c3803498070c641644c0198020a1c140827520013006600826704f2409a600d01304da40225fec25b05452fde31886de8dbb15ac36e4bf59e76115c79e4b3397ea)))) (q (q (ReplayFast.packedGroup 6 0x4c243b2875d01d63d140d880c301aa0b9c863839702ca178400e803707f63cd41608226829f00440028ed501d6054c0a7831f0545054e0618650816f02dc79c414f800a054a075c0051daa05cc79780111e66369c6d2814f1e6e0bfc07480ea829f035c06180d5053e19dc1a584ef21262f62075c0111e6605c47a1820d029e02140048f2d039a3cac79c80eb0742092a0b8c17103a23caa0b8c1cf1e5a3ce40088f33074205c4125d15100223ccc0028ed500fa21c20a7c0051daa01f479880111e66018c0d89283227600447998f39072e092a075c0111e6606c416b40059e7200147a280111e6606c406b80c3061603ac79581cd03a207247968f431e5e0214072814f1e6e19dc161875503ba16d427742c380223ccc03181b10f12083626284c11e8e071e2f98f3c829f03ac79581c91e5e03940e68f2d010a07447a180051e8a004479981b101ae030c137814f03ba16d427780111e660c2c03181b10cb619ac4008f4719b21e020a7c0eb1e56072479780e500223ccc18581058eb62dda075c0111e660e8418581b101d6071c79780e502d503ae0088f330e8644ec13980111e660e840028f450362035430880eb0f06039c7988f351e6e0b940b6400580223ccc13b800501ca3cbc0e48f2b1e720e840e3874322763012056c66f09dd0016141814f1e7e02240088f3304ee02b47a181050362035c06780c91b4e36941628f4708d23d0410684670c9e01d479d8f31006e001448684130d9214cc2fd86a51056387c1b983051e6e35cc79a420d811200447999233122e3ce20a7c14f0649072e10982c8829f1cf424f891311be10f2082c0111e6609dc06b80c3016602b47a184c1097a3cf479f841b08ce3cec24f891316de13aa056c0111e6606c40e88f2b0c223ce2008c14f03620c1c8c780111e6e0a541498f451daa1e4c02f81cb1e723d0c38d92330eb602b479780e503ba04142da8f2b039a3cb404281630cde3d1c1de84c523dd058e06b80c309dd02b60e481f9038d0046008807381d2039c79781731da90046183918f029e06c400887850f0e48cc3ad81cb1daa05cc14b8f2f1e8a077405680731e7902b62da8173063e06c406b80c31e720ff405b8f43065202b205bc1d1039e3cac6738162815b01942608877124501ce0a786051e8e02b40394011863e053c008820d016e3cf416185f905550b0e14886051e8a07d47a340b7841a3b540a78f39016e0a446a140b79daa0c7c18387a5029e06c479882ab016e0e6479581d10bea0f047a1420d829e004406a8173051e3cbc79884711e6a083479c847505960b0a183c14f03621c543aa878103963b540b982931e5e3cdc07481dd0b6a0c1a238c2fd059a11c2183c011029e0a4c79b81731e5e0c1c1fcc8011e710c1e06b80c3065107d618186288397053c0e58f45052a0a4479b8f3101ce2f920e5c14f01ae119c79d846908c23d0479e8605121a3d1c29d80ad1e55071e0e481c71a263caa05bc0e706022fa41fd82cb059a3cd41df80b6829f053c0a9c5c91da9053e0a781cb03923cbc072805f03a23d0c0e68f2d1e7200440d880c301aa01d438a871b0e3a48cc91b875b0e16054c1308ba903ea081479a8f311d420c1c4058f37098a0b2c1a5866f1e8d054e0e581c91e5e07447a180110362054c4b1859d03b9053e0e580d5019e03246d38da5007a00fc7988f3b040a098436583a3029e325a0e5c5c91e563b540e583f91e8211a422f86ff1e89072e7978f3903963d0c008870507810fe600883f90e0a3d1a1fcced5061e1ce401e83f91e611ce6008873901ca06c43d780750012360a3d7c05f002206c407283bd22591d162fc8f448023098c00882630b93030c03f424f89863d1a008c7af1e8a17d47a3801100e73cac0e8820e80231ebc7a285f51e8e17e479e84c31daa093c0088f43039601ca127ced501aa0984102824e80e7172479740119e7a14bc7a381b1072a052c3a287bd089601cc0068011077a467a3d7c28b1da91c162fa8f450c0a3cf4061870504ad1e4e0e881cb1e56041479747059e8a45dc891804f0bc225a2329c5890a450c3e26184c5097e3cf47a18c3f1e7d02b61318f39061e02b40b9829705263cbc7a28f370cba03a41cc832b0f0a46ac3bd8f2d0dea194a056cf3904c63b543828001001202b403a874d8e2a463c0b147059e721c1479781cb16111c1679c830f04c604147a282910e0a3cc239cc3991e711c1676a810510423d1426186ff8bf23cf22e4c2631daa093c1fcc1051e8a3b5410283f90bf23cf422d8f3b00ba2df2082c1050b923d1a329c1cf1e85172676a86050507118479e41059daa03940828f2d039e083e5848f38820b3ce41de820f1e7a130c082420f810a0ef406b8ed51b4e36942e482051e620a0c3038821041e12fc61d8f3e8b933ce41de8ed5020a12fc79f85c91e6200f414183990af918a632e832a8b93106c06b80cf122a3b546d38da507f2119c79d805d05aa1fb42ff887b08a90fe60ea8f391d460ff41cc89a4820b041404281b10732467a1dec30f1e710c962338f3a858b017c186882b0f1200146254265a2ee3b5212bc4611da9093e13f8f3083f30e6479541738e723cec0b986291e7905ce0b9826304ca3d14079828103b720f4798417383b605cc1628f3682e703cc1328f45122a076c12783bd1e8e19742648e7703b6) (q (ReplayFast.packedGroup 6 0x12e412980da837f018c08b815f0c2a047418d81cd1e5606ec0428061023603fc3a090d90136450208ecac9195e182434f811c822f045c04d8f38837b018c1cd8f2a83673d1c7a2830f037905260318f2b0052001407e8f3926b20e84799411987363cca08bc4c90036340c08b8f3700621154282852700c63cac07f81490a6e3d0c0e1814d21b201cc0318f2b0236369c6d28bef1e66052c30281191e8e3cb42628b748293045c79b80730062115408d8f41029243645f78f330bf211a47a2414980c63cac07f85270291045e0318f2b01fe00c408b831306223ccc79c8f3508aa149c70281b1a2a2381a08bc02902270014378409b83f2018e03181b11e8e0c6c79983191e6a0c5479b80731e7203640898f2d022e04546d38da5013617ac79e8f4504e20ada0d8c06303623cdc18883131e723cd479981b30eca0e5c70341b382263cb403181b11e6e3ce41888f35079a0c4c79981fb01b2046c0189207057618dc14941b1822e04546d38da503623ccc0df81b11e66099476a828500be044c79680631e720c5c79a83cd00e606cc042811b09864a0c385826b00e62efc0fa827c84d7044c796806303623ccc79c83171e6a0f341328ed5022a0a141f0831f15e61bd41fe90b31e8509960898f2d00c606c47998f39062e3cd41e6811507c2031400d87a702e601cc18f8bbf1e620a3c1fe8af28363018c062801b0362098c1378264836306cc0898f2d010a06c47a184c500e639e479c41bd88d23d020d8c031037a130c0d88f3c837b01cc79c81b302263cb40428e788367044c79681bd1e7106c62a0875682eb09cc76a406380c63ce2074c45f1e81019607f802f09b2134c7a18f3f036605d2031c1131e5a045407f802f0362018c8c4806509b2134c7a18f3f02ea0f340744065836207340898f2d00ca3ccc08b8115005200bc6d38da5013617ac79e8f4504d603a415bc1bd023600c468884bb05273aec79f426b800a09c413b8f371a6a3b52031c115022e06c40898f2d037a021408d80651e66018c0e687410052008c00284b901b609ac7a18769005e050407b8f371daa09bc72a80e884d7369c6d284c101363cf20e6c0230052001406e925e8363008c01480051e8e06c406e829301b503a60748f3483633d1c0898f2d037a01947998063022a046c018802f01d23cd40fd83cd03620aec31b8f3f21962c220d8c0850236481c6a892dc81d30f74164406582263cb40428117022a046c6d38da501d20e541d286a51e7206f41358f3d00ca096c0e68f4703623ae42618f35079a0adc160d28302fe1eaa15bceb91e6a006c0118029000a037406d9177098e3b5479f8d2d0c6e2bea149c4cb161109ae0748115022e369c6d283a50bfe1a92074c117022a369c6d280e9037f3cf40a5c5ff0c0e1a92074cda51b4e045c08a802f039a09840898f2d023609ac0748ed50526052c0df8d288527039c79b82951a8506ce1df82c8829736946d381cd01d23b547a384c300ca098c042829281d33d1c2618065088e098c042817302960a5c7978f371e8a06cc07492830e1607d2135c0230052001406d826b01ee3b52135c0290046001406d80dd1b4a369c08b8115005e07347a384c300ca098413181131e5a021408d826b052744b4230803d04fb3d141488f3084d700a4011800501b606cc6a3425381ee095a125c3011e71046e08d83bd1e8d046e266811a83630dc408983dc823706c417d8029005e001408d82c91e6a0bf479b8d35044f351476a41d185063d1208dc029004606c4018801b1b4e36941b9811b039b17f4301411b80620efc0d880ff000a045c08d85051e563aec7968f3f0c0a3cf41e7825283633ccc1858f3883330c342978d5482e3135c00283151a6a006448a873b1e89054e18a925e82970a7c149860c816f0c2415b4081816e3cf40b98f2f099603dc0408f411a4e1714277814b00fa19dc7988f3704f205cc79786771e6e03a43358f470606130c03e8f310cb603dc0328067000a054c79984851e6a021c166913082a719dc79b866b1e8e0c0c03e8f3101ee06c20a5c4cb01ee02dc0028f45122a052c0a98f3726b218320a9cf450296132c07b80811e82171427781990c860c7c33c414b80ce132c07b8005122a036c0408f410b8a05cc7978d2706360c647998f350b62052c72a85270a7234ec7954081816e3cf422e80b71e7a05c479b808102a505c603e8f3101ee132c0b98f2f01d210240b8912304c60a5c79981b11e8e19ac79c84ef036e2de42da8be10ed106c60b98f2f03ee03a470a8769247e1d6c3c2832b065216d479c81b703b905c605b8bf482a7115c79d40b7816e03dc2a540b789aa019c00280b71e6617e47a2891501ee2e0c7a2891500ce001407b9123107a12149ac827c829f0e847438c04829709ac1388f31048a3cda05bc1731e5e135422a85411e5606d42938067000a03dc05b8f470be63d1479c89150742036c0a5831901d71d0c79a913b1c0d02de0b98f2f1e5606d46808d388023003c79c400580223ccc0758f4504ea02dc0a78f37000a3b540088f33048a347479840b780223ccc0d88da71b4a1da486c87972612054c79580b707363d0c8a0814b01fe149c2978f39074e3cf418583fb0eae0eec1df8033083a1bd41bc837701363d1a0a9c0111e663ce418581cd1e5a001476a814f1e6e091479881f70ed2) (ReplayFast.packedGroup 6 0x1f47a3830d1e7a130c7a2867700c6020476a800b000a047422f84ef1e8234cc2e88f431e5e06e44148013072a05720a0c2731ca90476040817482272e6c751406380c2036406980cd000a01f40a0820f1e8d018603080811daa01b4141406181023b5414580611e8e245430a8081000a044c799860d023a4db406d8f3500c6021c72a8f39247e020476a846708d23cec7a088c7061e245c7a141138226052479e41138626245408941498102095a08ec91501023b5400280d908c21bc479e4061922a00140304081829e03dc0408f4702e23cdc26b811d02923d1448a81731e5e019c00280db05f60c6c18c8f331e6a3ce413881fb049a48fc3c28ea103b504760a48f45122a019c002816b1e6e018408e416b81ee19440a48f4502d63d1c48a806701ee00140a784c901b6098c798819904b23cca0ccc1491e8a197417d81731e5e07dc126923f0f0a0fe20b5c1491e8a245403380f7000a053c26480db063e0c6c64582a2817702ec0bd415382ca3cb20a7cf3d02923d141738d14829b03d403f41498c2a01f408ecf4701030204107411b80e6077208bc00b000a055a07fc1b91e5d02ee1df81ee81673cac0e08d0480fb02cc79b8f45000a01f405f80c101f603dc7978ed50bea3ccc05d81171e5603fc79a811b023a06e47a185391a5d04761ca82ff050a01cc3258da3023a3cec01f8e7509061c6c38e87970e160eec195814387da36fa08ec2ff00e60e542158f31040e0a14005805d05aa00d479f84131e7a12ec685411b9e6e3cbc76a8f33022e3cac005800502a903fe0598f371e8a01f407d8f2f01ee3b542fa8f33022e3cac05d82ff050a017c03980fe822f0e6c1b140ff810e002c00292e702aa3d0c1ca820d0372490205dc07d01ee03fc7a0407d9e6e133400280bb1e82045c08d80db011e3cd403e85f51e65046e7a0806700da3b5422f8f3c80fb09b47a08e5504da0bfc039807c822f01cc17d831906363ce479a8f33072e09b43c1807da47e1e1419182cd1e6201f407fced508be071a05dc66b099a13bc79b85c50ba23d0c797820d037217d405d8f3281d7080c76a40bb80e6001417f826d1ab6343479a8ed5011e0c6403380da81673d1433584cd1b4e369407e8e210be63b5479e809b08b602be5ef8f3a813713ac2c584ee80cb1bd479c40639daa0a0c76a80731e6e0c547a38f3900c6002c0028cff02ad018e79580731e6e0c4c79982771e7202bc0a7852708ce39f479d406181fa054a008ced50022089c7994011816602e405d816a8017001401480230062018c79581171e7a0194796800b0972130c26084bb1e8e3d0c79f848b21661d8479783f106360c547998f371e7202047308ed48017002c7a1811d0136018479980631e56046c00880d90136018479980631e5603fc05780731e6e052418880eb0299026e0058f43022e3cf40318f2b000a149c2958f410286026c06c8e688287045c79e80631e5614ac7a0852700163d0c0118029028606d4797822901b2205a0a1c0631e560184799839b0a4e06640308f3300163d0c0328f2d0236008c0a188291a120e3479b414380163d0c0118029000a022479f84d1028506660058f43000a03642d9406180163d0c0cc83171e6a021c08d83131e6e01cc0318f2b00c23ce40e087890eaa036407f800503463cbc66881c10a4e4c142d541a38332018c79580d900163d0c08b8f3d0346149c29588171e81068e0cc83131e6e01cc0318f2b1e72070418b8f35010e068a0ccc00b1e86047604d81171e7a018c79580230052001411484cb1e5e036c0da80f71daa0474293852b0449047608b8f3d00c63cac08d80ff19a20224083c45b1e7e16b479d409b804600a400280dd020d002e0058f331e72026c08e80731e6e0c4c0fa411d9e72045c79e80ff00c63cac04d81c30a5e046c915811d0781002e0de81991e6e045c79e81b100c63cac0e1852f023603fc0fa800b245506c608b8f3d00c63cac07f83111e6a3ce41d081b103f904760188089023a3cfa0d1c11b01fe33420ccc07300c63cac0e181171e7a14bc08d8d09002504762698eba8027090c009844a80cb3ce40cc8f37023a3ccc0318f2b074201920ccc1991e8e047479980631e5606ec08d8029000a0c540e681a31a6a05ac76a41a3833213347a34065834601cc0cc8f47023a3ccc0318f2b0376021408b8f3d00c2046c0118029000a07e496e8811037e45d4293852f1e6a3d0c03281438286036a0fcc0631e56008c01480050972036c07b80fb1daa398479741a380e606647a3811d1e66018c0af8ac91e56045c79e800501b20c6479c8f35074206fc2608f430b664964282924a8333047479980631e56066479b8073034506660fc80d9022e3cf408e8f3300c63cac00283111e6a3ce40fd8d5707420664293852b1e8608967348f4083f3047479980631e5607e41cd81f483f3018c795811d1e66068e1cd81171e7a130c0d141f5822e3cf40318f2b01fe008c014800501ba036c26584c71e86089479f41a380c63cac0dd8085023603fc8cf411d80c6057c564802f023a3d140d180731e6e0a543b783710755068e79c811d1e8a17d47a3809b022e3cf426181bf1e6a068c1df8eb88347018c79580850376046c03081a2837f018c79580850376046c03082c0823b3ce40af81171e7a018c0118029000a185408e831b037e))) (q (q (ReplayFast.packedGroup 6 0x17bc29a8904807f310c1ff403d81fa4302009c35707da088c1eb82b30efa06341c44011884e11bc23f400f85660d6c1fa83e707a1003630e85e8801708dc099839080131a8434983a8800f439c1c9810f00a60694052858f026d00164d283f51371000e25288cd109900060078f370496001c00180fb0001000e0078f3701023b5413780051e650006000808100123cfc79780111e7a00347958ed500263ccc0018715231e45e439e85271a6e1fea004c00d1e56020425f800a80073cbc0098f33001a3cac0408ed5001e001c79b800100223cf406e80750012000c79d8e7d0a4e2fbc86c87fa8027020476a800100223cf42fc86050365001600280008023003479580810986002e0088f46800b020476a800f1e6e0a247a285f90bea093c79e40018002003c79b4001800a020476a800104f609bc0318f31040a3cca000c00701ba020476a800d1e563ce40e080010c223cca000c005001a3cac79c81c101023b5402f800701ba00043c4871500123cec0098037007a3cc41028007018a030405f80811daa002c130803508260a440e84013801a3cac79c81c101023b5402f800701ba0004896400981023b5401f80608003001479c800d1e56021c00080091e6a004c798820700c61d340304063800e03140408ed504c609bc1308f3280c3001c06e808100ea3b52009cf3901023b54004800d1e56070400380dd0732004a002c0051e71004e8a0914d17c90016003800501fa3cda002c013010a3cb40048395001a3cac0e0800701023b54005800501f63cbc8a092bf0e8606140bf80ba80270e540068f2b0382001c06e80811daa017c3c491ef0eaa46ac0068f2b0382001c06e80811daa017c005800501f603f47978f370ef607647968d3103ad003e07e8006801b001c07e8f37001a3ccc17f80811daa09bc00380dd020a045c0078f3d0a823d0c29d8f411e6e001c07d8f2f037216dc08d400f81023b5479b800d1e66045c293800f1e8614e4074400f85fe020476a826f000e130400781b91a8d003e00380dd0025003679b8117000e037405f80811daa002c00281550d9a0e8c142800d0e2a171a006c00f1e7a020476a8f371a86001400581551e720c041d181170d9a149c6d38da50bde0034352853d1e85003e002800b02aa0e8c08b8da71b4a14fc0a5400d898245b400380dd01023b5402f844b001a03ec07f8788800f01940038f3d00da01840318f3305fe020476a826f00e60014264800f00fa245406d83191e6a3444003809b1e79003e0038f3d0136003c79f80891e72019403080631e660bfc0408ed504de01cc005800510520e541d08d4a81373ce42648005038207140db8f2b1e863cbc2a08462801f3d1c79c80071e7a1cf4032806100e6018c79982ff0a4e003c67f8f2a80cb01840318f3305fe01cc0408ed504de01940598f3880cb001c79e80811daa002c00281570a7615047a08f43098a3d1c234807c800f002c002800701720192003c00b000a001c1ca8d4b000e018c08c400780c63ccc0408ed500c209bc17f825122f21c543b687bd013601cc22f8f410016001403a80071a1e112c797852702ae3cac0e18f430996205a04dc00b000a01960328aed015e12ec2608f3f01363d0a057c06100c63ccc17f80811daa09bc03980128137132c0408ed508b634cc68384e880cb01840318f33010203aa031c063062e3cd418d8f4700c201cc0408ed500ca3d14144865d01363cc408486371e7e16b4192409b80ca3d1410280811daa018c065806b0016119c79d805d006a104c14140658dfe018c18d83171e720bec065806b00c2020476a85f704b2097c12e81071e8e130c79a8087063e020476a863700ca2bc422d8f3b01363cc417882cd15a1026e03980811daa017c0058da71b4a017464b823f047a0d9c1658afb07e644ca032c081050a3b52031c06b00c2020476a800523623cfc0328f3d050a018a032c06b000a132406d89150e89018e0358061000a018c7a184cb090a036c79a891500fa3d1c31b80650996020476a8d3309dd019648a8f451e6a01cc32d81091e620a4445d406381023b54230807d00ca3d1a030cf3700c601b40308f4501023b540028da71b4a01f433b84c91e8e4db404d84ef1e6a0c242fc8f3303f602dc131829b049a3cc48bc803d0e2a39d479785d11e82119405740b7800a01847a28063099217e479980e500da4db479a81fb0cee01f47a38349059604743b29207016e353208ec08102823b52072c0611e8a19dc03184c909de06746d28da702ba01f47a3800500da4db479a83090136207c24981fb01ca0d2c0a98f39094612b479f8f3b097e18dc20584810f921f2c91f92ed1c0e0fd415d40e5800a098c19886f1011a3cb40b28f3880c701847a280811daa369c6d28f3d00c601f433b8f4701ca0474799830d09d6026c277815d033a053c0b6834b1e62098c01e81f7049a05248bc8f2f0e2a39d20a7c0811daa054c256814e82a70c4479a8f3901023b5400580051b4a37dc0bd827302a50576275809b21850476030807d1e8e018c002806b26b24db40488f351e7e18dc44b40e580c23d1433b80e51e660a545cf40e580c23d1433b80631e7a020476a80e51e7e04740a7c45b1e75047624f84ea81cb3cf40308f450cee018c0408ed5023a0394797814981023b5422f84ef0ba23d0208ec08900c2) (ReplayFast.packedGroup 6 0x8e03486c3007601a4012806b00ce008c00b91070ad604ec43488810182033c430841d1dbe0e1477940cf9d6601a2060c5a1110900ee43a840100d200ec01290e70b7e165420581750726033c0608e3d0ade0ef40f5403b80d2086436c806901a6030401d863109dd00ee03485bf0b2a0f5c01d402580d200940f788a7110107be0f78023004a090400b80690b7e165417d840b071e04dc034874701a60304277891114810bee5cb8068848301a41ea888083df07bc0348eb31c5107be034910f1c6a1b1c1d281ef05f609020f7c0691c6a16fc0f7803a804b00942938069036a15ac5cb41b590d601a2012c1b500d20f3c1c6806907e61ac43a380d30182005c012815d04790fce03488750db20f4614d83fe871b0e3443a8023002e1a5c1c7871f026d0e36293806900760bec361824085f701a443a8747002e14342c681e5240a293c7178c2c848301a488380170d621d1c06980c1004a11741f983d102ba09020dac069116a16fa036c2fb17723eb2034c0690896034c43a83fb06860b32034c0690e3e21d2034c89b07f621d41c681b5171221b435d844b066e219442e83ef068622643a38069042e223c336887d00da22242b285890506390c39b406d8ac623e2034c3fb10ea0e340da8b8910da1aec2258343113201b40348023002e0e4c87381370d2e102c41785950db622221c6c43b113506d60358069074e226c42e845f08aa0e3441a844b10ea0fec19b88650d5206d222fc44b10ea0fec1a188990c2e223a22ec0cf018217440f543fb87f6218222bc58b0e6d11562ad888088970ffc43a443b887601ac03483a710d910ee1da886883df16540f743fb913601ac03483a707f505b627a816c885704c423b86a31815108609884770d46147a1c6c38d0da9107613f8273200d102e03680691cbd10261f481cc87f70edc43643f98c861cda1f9c017004a08fa1f8c13707210f860d0844887af07bc71443cf879e2184315887500d6019c00b80250c7e38b405b43d1a5fe21d21e7c875018201ac1a186310b090f363518e8e878304c41944075814201d20f7c06d00d601a40f78774877b04c44658c0a87771ab455f43a58ad60f5401d43a38c8a1cda1d0c399072e3ef2171c2e3205d0e763428b4107de294a1cac7fd100e488c3bf879100250e3635c86bb11e90dde2188c5e86e701740a2436fa04209cc78243638d421a5c34e86a30c1e3e54657432b8522184a006c43100190ca62c88524864b41d4836863720910c8e5168b2686333ae417943179556358430c8d6486231acc68c8ec681e703cc20242df8efe0b7a187cb330c3a3a2c3138b2c851f0a3c934430d8d561ab468f430b886a36f2184ca031595040e2af8a5e80830104081430788422062182c64d20e50c0e5eb83ed14f90c062ad89fe85ff08c41c942fd8aaa27ca17dc39b10cd0b8e1cd8fca85bb0f9451b42d7876a264a16ac9510242267a0c6c1c9080223aa081c103031a1c8a166c0fd09dd0b1635184ff0a02154423b42c38d2e1a8430542c18142191c538427784ee20ca104c209047d077630e81dc857700645f542b78b4e33aa14ac61d16090a4e1498a68845708ac119803485270fd452e427da16609f2144c9eb0242265a141c4fd027d09f627e90aa84ef1f5c6e4427193ea254c09089a084d70a5475c82f0834f069c1c442658d2e1a3c34e86a30395097e77283e507da29e212ec5631779095e35086970d3a1a8c1098eb91806182a129ca7314a229cc1f48bcc84a30f94386409d8d660272127c6230e0d09361d9898e84971acc666415b9976056a056c0fd015901f6364807c84870b2c5e342298b1e1a2a113c33f172508963648986841f191447040e5833e0392106c4fd1821081e34886990c1e133c0244203805a2dea0fec6af073907ee00d88a083f30b742a141f786de1e8a0fac413083a148a0f7c6951d5507763548847222a1f3c33d8dea83b7158c2dc87f50fee1ffc41a86a71bd507662ce8798808b1b1402241d78c8a01e205cc645067e02e447041d1820210c43e241cd82ce1f8a0e3c64700f1070e26c865880f713dc6e48581023e01ea0e0c065088106fe2c68c52837b191c6fb41bb89ea3d320dbc6a91dd106d61f78846815b133405641b38d9215220d8c3ef012e425c17141a58c9a2c82013c0270cbd068e3438ef113d906662c7851c830b3b3c2e9417f81f207c20bdc54902160492030c6e106da018470c41758bce439a0b9c56b0dbd05c62d08b5282db0d6c413416b84461ffc3c589290bc902e611d823f0c8a4b8a05bc0b9016d059630f83b71361054e33486ec829f155c2cb91128293214c3cd87e9094e0f4a0a0ca3907ce29a208ec06d1145046e3568848822f042408b8b108233010c22a401d803a00bc09b4117885e2c2a087c12d024e1b8a084c4331615041e3178e3081db03b4054410582222a3207fc63d0f3a0f4207dc3e90c0103ae086817c81d3014c60340e581da037602980a48177187421885d71bb102e613a8cd4816f335413982671de90036006861d0bb902ce01982c6815f00bc00d823c8137190c848408989fa13fc55c4087887639b2042cb99081d02061b290e70ee608dc0a8803480fb1764228860880eb191c17c407386ca103c88883ff075201646c040658062007c09a40638772267a030c6b10d8e38c48878e9d0756)) (q (ReplayFast.packedGroup 6 0x1b3c0d9878086030f6c199860285fb176c31341b38efe1dec27e86c90a9e19e41b381b281ff158c4d7400f8a7203fc007830105fa1dea180c00f01fe275c65b837f093d003e07f86b702ca003c1809114801f1e1c65b80ff06fe1adc0b286a9222a21041ea856324462e946ac8c6b001e327a3c3c9d701ff14e407f477d88a2184a238c3650d96096c1d686b502a212241eb40ff8efa1e1c07f877b06ce1f340b286cf0a9e07e42ad858913f627f42eb864d0fd6277428090e7071e04fc29f822d025611c207fc6b702ca44542ad89bd135625f44fd89fd06b60fd4159864d0bae03fa3c3c77d0eff227c3bd477d8efa1aa41ea877f093f05943548841244606dc2b086410c6a26a400789ba87ab1b24124856509fa237c106813f025605ec228845307aa30743c2885f10de21cc24f88868f0b1ad408e845c87ab1ad43e683d48f0732dc08e80688f0333dc3bd477f8f9a0dfa3bec7750ef705940db47758ac6260450782d314191db628183d707251da622886da8ecb0da4281808708151d8682a890720791d7635d86d50eb720e438789348eab193445c46798d52210491186788cf71aa442387cf0e1a20cc36a867b0d761d544d488ab134d1d5635d89b08e9b121c6e545018d4614043a3c4ff00d11d1657383e515f914ce2998a2507de2b0a3a1cad907d62b12222c1e50b1a11140ce474187ca25d238ec71d19051cee4c183e713811ce612c81c39602070c53d47238e4629e41f38a448e470fa41f78b628e2f191c38b471d87d22a1a38dc71b13690d4617583508e370edc4b647178d6a08c419b8b4316aa095c17942fd85fa27fa334c66914660f9c524471598d6157c6274713977a157c5db470b87d2127a30bc61708591c161f68a668dff1a5434f8dca8df71a8c34b8e1105850c667008a4a854b0c6415246f585ca10a21b1c68f06c5077e1ff840103be0e92308c611150d1bc637883ed07d62882378ca2307de2b021f8c0330062007c11e83f08cf319e44d246e38d4e08d411686868db71a8c1b581248d4f439c1c9812d081518063008bcf07ce2d02345c0c3018e078c1f94687881600941c7468598560f9c5a4424399ca090c59c467993aa25dc00789b887b70d9c39f840707b519b6873838f015e33ca184c369061119a61f783e9166d126e3e3849a80cb237c032853a83670f7447385470366073c22985ae8cc3191c04c464f978a26d231ec5a7030918e64ac83b512ad18a620586278a060e3a30fc8df0a7611440bd461187de2dc2307c139000104861f6812089bf035426f460b87de0fac524453387d20f9c51041658a0a14cc6ed81648c0f0a641554603818a09642c2460187ca0fac5af45fd8ac227ba2fdc45f0c15059614a81651741138e27181368bd7015402c81ae8bc3104c62245dd871a14722e4c3372409171e2b089f28b7f2fcc4ce8479182516de06a80c3069516c66468c66856f13f42b282b6839b07344fd45ad929a278404b89828b2f2dc41f38c82828305041f483ef16b51606019801f0479152e48283a68a6f13f42a642958a6e141436582951d7e152c2aac365081e2e6c1d4455183be10022a5c61d0a9331544cd4203803e080a1d8c3650762241475345438ab6258a281c1330a050d761b6835d07b90a5629b82948a831a7c2ff854c8a77083429d453f981e147a14ac627052914f610685650a77110414142e785ce0a9229bc5050a6e14ca29cc25b0a571b2c29545378c2a0d0c5fe8cad0a6b104497f45338c3a274a297c3fb075114ae1b283a88a0b1874282452589f21684204452386da18e470c45058c46285a281c12b006907362aa89ee834f13e42d081cc824313d409081a70a1d0dfe3bc836721ce08b411a86b50dc204141bf845d021e04ac262437f820a0dfa274c3d709af140c22e44d183ce131e1a08404898b0d9c873823507ba1de4261c10d026d13061c6803a897f109c08f8c0a82930fa41fa8b0d0b36059c0a4419391be047c0c9418589fa16240c244bd8aca0a0a0c2c8df0aca061225dc3ef16b1064e953819289730f9c5ac44a78c863932252c2b31fe504ee326813a893f059c389926c8917162c701421384260b1a242c6ab1b6901c60b384f900e1075e0eb8014890701741c6407180e21f7a240c7fd0f6a3fa20d6c33901b5019e03381ac88eb0d3c1784471887200d2234c2a716ba0a8a233c2a7199e0a8a232c8e71739118e09888ca81131a7c0444309803a0e42077c0ef0151005e00b8308858b005c162422b802e08aa040c0170101041600b810488bf005c371445d802e1c5a087c017021d115600b8c968897005c45b4255802e095221dc01716ad107600b88e48817005c42a43fb802e1fb21f9c01721ed0f5e00b855087ab005c5664203802e080a1e7c0171aed0e9600b90f481b7005c06d4035802e00d21c6c0172111034e6f78db3084e085c069435d920a0eaa17dc09f05ed01ae0358b8485bf06f409742418c8e23b210cc7b91da1033e0678db283df443c7cd9110836b175c48c41578c8e028417b413b8e1e1bec33040d388fe01d407e8a9e819f0b7c40340c184620cdc1c982ab238a1012035c11f0ef101a600b835c80cf29540d7403b88720662012c017025a216a011c10b02ad005e00b887500d2009401d8023072605d42b5871f1759008e01d8069114e00ec01185c50369) (ReplayFast.packedGroup 6 0x29b20b6c0790a9e01ac0698cb706fe0294007826b1bb61c8c3ba8cb70a02237c106828302560992069c06b00f2029400780d302da1c7c44f407981a6029403c800f02ca05e40d984b10e7506ce4bd83e7137505e64c283e7138501e60bc80a500d604c465d81b3071e1a746ed864900f10a9602d8bac84cb1b240bd84510f0506465c88b4d02b105e600780a501a605b2075c0eb07de0f9c53b416d82da0fbc1f3894282db24f41f4897481d72d841f48a4281a70294035847d014a1de41b3873f07ba137c07540a580d60cdc11880a500ea2d0c30380c0814b2d0c19b82ff046202941ea8099175902965a1833716aa08c435a87170601026617f813316860cdc31a8265014a3ae42fe406b801e1b3c035809901a605e42a78191028209ac422816d07ce157c640426b8262399a0c8c54f18a20d9c3e686e109fa092c2ec85db0a061e542908e4917760f5a0bcc0d30132003c0b28179002a0b3c0c8816d04d6103c8888597042e047c6d98359100a19f46d0426b801e02640698179002a1a1435d800f0132034c0bc801502ca0b3c0c8816d182a165a0c8c8d50262118c3428c0b0d76109c643859682f302641d840d380d6034c0bc8249085505e6069809900d6003c0a086e10f9a0d9c22e86410ac21c72069c09900d6003c0b280d302820b3c124816d02f2085c2cb8db306b2201433e86bb0fba143c7be868482f3003c04c80d300d60504124816d02ca103c34286bb0daa20cc6ee859682db2da41f38c7a81a701ac35a86e10f9a0d9c0b680d302ef1cfc11a83dd02f213a20b6c7cd0dc211c420740d3801e0264135806b0f9a1b841b3845d02ca1cfc10b861106b219f435d819113510266367809902ee33dc4e9817702da02645a1823102ca0a9477381650ffe37746608c9901a632aa0bbc32d02d90266035809902ee10ae2b089ca82ef01ac5a1809904620a944e981650b463b9c6ee81651982197c661416d801e2d0c12c40998b4608c436488df09fa2484099856502f60a0c2288453088230743238ca10f0901ae0078165013201ac0a082cf0a7205b42a7817706eb04c423183748763003c170c94507de25da0b6c597186e1b5441888330d0a05043548c8706b2175c2138217085605b41f38c7b05c231f20b6c6a916d22dac0b68b5a85c313d438482e0859f2dcc1f38c8480d7189c1d8809902ca111c38382cf025e30dc65f8ccb09ea01aa383c44706ce1f34167846308ee04c411483dd02f20f5a167c099001e05941358611076230dc1674447876202640b28707088e020c6708c370daa20cc3f48367196232fc1ee815f1e16334a223c00f076205943088447186e08645b4871d87de29fa1d8c6cb04b60ec2383cdc30132003c2238611001e02641358165186e10c4643444794fa0fbc5b3426b96e60fbc544409984622d0c152809884b326e41f4894481332d0c2d1809902ee0b2435b81650daa20c4845844704d6096466182191969096632f821904b1197e3ae8c34888f059435b89e313e20864670426b84d6338a04cc099065b08c415c426b987a230a04cc6b71686003c0b2871d13aa026460a8e9881332d0c11882a5013209aa152c62d054909ae0078b4304d6156c74b89bc84d7059435b800f0daa20cc3ff8b43151608c438e832d16aa32cc350869702ca1b5441c870f10661ec4218865f0e0e127432584470126184c1358cae865b2a2c38e85a3193209663ae8c328203096419682a0801f003c118873f02010b9e00f809f00b629c2080c00f04620b9c08082ff066e0f5431a860784620bfc19b83d5115a029421e860717590f56029804d04d60a82052c33705fe08c415c813304ca09ac8b780a48203003c08083d505911dee36486a10efa102a164c64704620bfc5aa83690cf22eb404f82f905920bda33cc15700ea0b2619682c88c6b08c42948eb904c90f5600781010133191c5aa869d013104061ea81650d52211c3e78101036d181e5aa86a10d460bfc11886e3025a0994316826b0bf203c421243d5801e2d5417f85a3026619e41ea877b16aa0dac1b486970b46153c55186db08a21db21eac5890aca0dac34b869d0d46147436d82bb0f0909965aa823105420a6486388a5018a099217dc6a10d2e1a8c2128ab30c250b9e00782310d6a0b9c17f90e7066e1c5c12b88a501ca1012173c2e7001e08c435a83d50c8e328417f8b5504ae0bec0ab801f17590bee32386b504ae0bec20543d582ca003c2d182e7087a0f540db4339886610c44ed42e7801e08c436786b505ce191c65082ff16aa04cc351869d04ae102c29484390332172c2ba80ad00f90a96322833b054a0a6417c42e7801e08c4173842b0d6a0bfc5aa81330d46095c2fe8339014a0bdc375851d0a9e1dea173c00f0462181c639833b1d720b9a303c00f11de0aec118892116aa1db434b86a10826372c2668cae8bfb08c430388a4893f1ad40058fb886030aac12b804b1149003e29c800e83670b1411486e2801f003c6ed800f060206ca080c1650c6a17f42b085d70202276a180c62d060106ce0d9849e87ab17f42b0800513b610c483141b383660f5437087cd06ce117433cc165036e189e2ad89cc88bb1ad427e88df041a04ac22e43d58366003c1ea877b0d52156c4fe89ab000a25f410a89bc87ab1ad436484fd11be15940bd84cf08a2012404d853a8367))))) (q (q (q (ReplayFast.packedGroup 6 0x1c17981cb03d60ff2003d0e706d20e4c099808b0c521a7475f840f01320cbc19e876f18f2001c05882410c6503b62a1896e814b003c05280ed1d7e08dc11780910c521ad420a838d027e15ac04c8541061e0c9c462826185da0ffa076c0a5001e08bc11b80910c5210541ff833f065e08bc11b8091071a1cf404c80ed22220e3c736876f05f6123a076c33d045e02442818d5f09cd02d621c8d910a0502961ff822f001e026435a833f05da0cbc0528de9061e0c9c46280ed016a44441c782610d2e1a842f08362816b0bb435a80b481db003c95780ed09cd09ee44f8684844f232c29040ed8b1e12da052d2af001e0cfc176833d013218cc36191070ad6139c277858f096e0334347400f801e0294076822725fe09a68e28392844f18f4076c00f1bb6029439f83ff001e02942078309062e2e2c161822704f60b1c0fc85730ede09840f584e101da0b44134853315a62b1c6e68ace84d309a431081651755089e1138c0317010b0e052873f001e029418b8b8b03f215cc18e427b814a0c5c5c5800f03f215cc39786b50cde08e413d88bd05860fc218ec30908920b1c207840317160de43bf80b70ec205944b74317814a0c5c0ba81f906fe1dfc1ff8175081e185431a831c862f0dfc200800f1bca0c5a201c76f0805016e02d84e2814b003c052853524d10fc61f88756814b003c6ed800f014a19d41ff40a5880202941bf84570dbe07e4397800f0d6a09bc06a83ff0cde07e439786b50cda0d9437d4457801e15cc36c86971bb619b21bfcebf001d09be85d8836814b0ffc30a8401001e0d0c19f8673014a1dfc1d3831704de07e418ec0eb136e25044b983ef036d09be1379106862f15cc2b785cd0cda1a74476427b895610f2070c0e111fd04f65da839909da18dc7d940eb81d60e6c1cb8fc681d7242481540c19a4610bc67e400f801e0c741bf84db01821314075827b062e27f409e8a1c86ff003c3c28a1d04f73acc18e42699e4e406c134827b0ede417218ec00f09b61c8c18e86df062e1b7c50e89fd13e225ac27a86b9076e2e147be89b2863b1cec319426f8d2e19b20a5c531088503f675183fe801f1ad418e86cf02ca15cc0fc800f01fa1dfc0a590e707261a7434b86a1009a138a0a5c26306f20a3c14e822d04621314163876081fb18f4007c31d001e16ac18e86cf0ae607e439780fd087a12b422b40fd8f0e0c7436781f90ae603f445e87570062007c71540fd8b560c74367857303f21cbc07e805d087a110c245853081fb16ac18e86cf03f205942b987871e4e1cbc35a907b02960d9c261837f117a40f43ab84c907e2122c0ae811701fa09bc82e44c3a22202142618e1882970c74367857302ca07e43c3907b0b561cbc0a588bd0eae00cc00f823d09160ce43058e8c8297085c042814a8b570c7436781f902ca15cc3c385b1054a16aa3bec031003e04da2d8c7870b620d9c3c4805d088600c4209813722220dfc3be4789863a1b3c2b981f90f0e0e3c02c813700621c6e3ab88bc8b630c74367878703f215cc0b285b100ba16aa2d8c217029516ae45e81630b6216ac416414b863a059438d81570062110c3c3814b06391c6e36781f90d6e1c6c1ac860b936227bc30589fa82971b3c0fc85730e5e1ad4888836502ae14ac088814b117907ae06280d503d51e1e18e87858d9e003c31947619fa640f41cd876081630b0c058844f0cb11e0e06c831512551e062088da8863b1cec18e477f83220d940f9431d83f20c723bec5b10c19082e11e834b0066082c0638c8d12551dd626482cc8ecb1d5c309475d8d960ea218eca1f063a27d238ec0f903d603541a541198086435408c47098ae607e4397436f86de1c2413a871c86df0a2c139836f207e18dc81c473b8d86441c391c6bb0add1c766518efc8e2f016c02e83928e133c8478286371e511c1e4798e52817b03f405e46db8ca2431c0998392831f063c013c64d004d1aee2e884008d1f1464223c439088d1a1650985571401197e2738d910a03163c28081990a3e10e40958069858a01a231ed25524d20e4a31acea30ede439c704839289bf1ad43e683670ef20bf426f461f8d42109217ec6a10bb20bf2308cb1508f22c9218eca01063a2862305c4f50d5a1f644a6884f1381181e64782b3170d17fe2198bcb1be117f61598b8c86f70b341bd84048bc72d3c33145ab89aa16aa0f9d0e7071e01640f945db8bfe0eb22cbc4331f423c8a2a0c0990c6513a686e837a89bf145435242a5854a0e4a258c6ad0f5a1edc21985e30cfe362a23ec55b1105112e64a845f089511c604580bf01960d3c17a42f7811e022c17b446397ba0fb45414447858a0e3a194c427023e0ca2196c55b13b901ae4d2806b06591086228857702490f5634b85770db50ec67df825886ff2ea42144373857204c41b983bc865b0edc4ae42d585aa27ca186c6c909fa159430f4301884e01e216fc6b510b10b3e322823106760be45f8914300910b16351876483af1b840eb42b78d261502141c59305bd095e347825682d70fac0b541db8c3a076a052c33f0149099615b863c84530f9c30541b38b2210820bcccbb058905b6354830c82d313fc114415786ca33d2089c28b185d034e3548b02814b0a6c089407982ae05a423f406b89e6003e29c8079014a01ac0078cb701a60dfc0b6864118a20fbc1f3871f0ac2) (q (ReplayFast.packedGroup 6 0xe2c336417b818e0b32010c17b0d6a02fc06687cd004231840ae417b800e0814125838f21ce016400e817a84970f54003411d823a31d20bdc6c9020a15dc0bd42058342001c2c783f9040a364422882fd058a092a102c1a1040a163c1fc80070c660d8c1258d9105f908160d08cb70a021a3c2c783f9000e13f410282fd084a09be243837a84d70d9435a84e303e6176a134c39b12b1098609b810d07b9089e36286d90b3203e4200420b8e4a1532102c2fd04960dac1b4876c83d7439c05b83690edd06860d084e6837f07cc1d541b38c4225ba0d1c18d08020f3c2a641a187fe0d1448988f683231c9c5a6815482a70c3c193413f84d633dc397413d8e521c8422c8c5b064d03ce2678125006214b2023c0470062123a06cc3131c21031e06c80c7069502963648137020a138c08585ed0a99027645e88f31cba1c1a013c6bf004d003e2088268800f001c00787810725001e0078007025a471492a84c7218d003e003871f000e0274007856f077a029415c83d10b2204c41c7869d0e6e0ae41308372813b003c003871f0ae9003e435800f000e027438f827b0e5e0392078ccbb0262111a072c4ad1c9902760078007027e10f415d88ef026206cc241851e80af058c273803101e2121c87683c4801f001c38f800f000e0f040fc8057117a13241bd4057800e015c1e081f90e5e39342c98e03001e18cc29c81190dc61764319837b01ca132426686950d460cac8734057800e003c02b81e5037e132c55084ea80af139c007c00f000e027402b813d027e32ec09880a505721a3c1c786310d061a746484057800e15cc2ba805719761a3a02bc1e51552015c224868280af04c40ce805703ca11dc34e844917e203cc6bf409d801e001c04e91070d221a5c488838f026210f204ec00f000e054c0c881310366027428f4191801e07e421e872f07f1054e0078007027f16442c9843c801f003c00383bd027b1c7c2b740f3985a31ba007cebf027e003c29c8204801f054c007800701e61b7c1de81f90e5e1cdc75f871f0232190c09e415381e6001c36f83bd03f222f209fc00f000e03cc36f83bd03f21cbc39b86b50e3e103c87388bd04720aac32189030cce031437d413d8d16240a079c00f000e0ef438f81a30e5e379439b400f800e16442c6856f000e16342c986eb001e203c0078ebf01e6001c2c8858d0346082a007c0f3000e164c09e9111071e03f434b86a10cd619dc0078613080a113c2e7413d800e068445440f3800e1ba437586b5160e0e4a04ec69b09fe017404e8440801f19ac3b24007801e001c36d863d068203ca05ec7170122105431440b1a1ba1002052c6d90dbe1a5c28c838e800f003c00380a50b1202c420790e70726046434e836902661cdc31480bd087219246ed80b1081e0e4c00780070232439c05e80a50b121a7439b813306d218a421c864908261a8434b80d106c61994309411d9ac22af465381eb1a9d034631a83fe817b003c05280b121ce1a8c35d813e816302c46ed80070162029405e84e10d0502f6052822701fa02c400785890d6a02f409f86950d361a7c27f8901188902f605880a5000e003c11381910d6a0ffc2c084e1091e0cd420380fd0ad613842c481ff17e2054c339811d12d625640688611027a05941cb83248163001c1138119001e0294058805d017a1624137822d0a0218a4324841500921cda137c0bd0b121ad434190bf02e60c3c19384ad0e6d089e29c8007040b2e6c29540bd8b121464888838f02321a7434782268163003c0528007017a02c208cc7cd004102c609f84ff0d2a1a7c88385890d361cdc058811901fa311208cc6330c9232dc28040b1827e1a54883869b0b1223741c5812b02661ad41d48205071a046405888bd08fa227208ec36f13660edc50e40bd8d760292058c633052214aa052c00f0d6a029487383930d3a047404e80bd0a3608e405840bd814a439c34e800f023a0274003840f0e7e008435186b5058605d428e827b0dd602f445e8913099209bc1f940bd814a439c08e800f0d3a027435a80bc8587003c1c990e70d3a15d428b8b8b1bca23b208ec00f014a439c1b483930266001c207873f004218a434e811d0a3610e4113c6490e6d047605290e70d46003c08e81998332139a08ec00f014a439c1b483930266001c207873f004218a4350869d0d461ad428b86ed01cb139c1bd84a309921092052c0a51bb6029400780e50aea09ec397809d000e1a0c08e80e50aea09ec003820b8b021c6a08ec0e50d6a003c052857504f61cbc04e80bd8ce202f2072d103014902f633b891304de1012058c40521ba1ea2052c00f014a197c052886b04f6001c05880e500ba21ac1bc830f0c660d1c742852b0c7e02f2072c0b1014a001c0078227026621ac1bc830f0c660d1c742863f0a5603b405ec1910ec102c6052886b000e003c05e82fd01620174319823d068e00cc3c1820a817b02fc065834a81630294007800710d6089c09980bd03321a5434f84ff0c660d1c62240a587fe001c2ba8eb301331c742004007801e02941c9813321ce0da434e8ebf0e7e103c04c80070b12122c08e856b0a82095c058840501ca0bc2058c6a10d2e0cbc3b780b118890476351840f02ea147431982bb023a0d8a003c0a51d7e003c003864709cd07ae355870a800f439c1b486970d3a1a8c39f86b51662) (ReplayFast.packedGroup 6 0x1de41ed812b01aa036206bc6e102a6137a039c00700e62c8c09f407381ae0074039822d046a18a4147829d191a054c01885fa81af01cc11682350c52035c1168235071a052e0cc843909cd035e039822d046a18a4018800701ae052c0a9c6c30ddd052e039838b000e08b411a838d00d6001c35a82fd0d4a0f2475987e480e7001c873869700e6441c09fc06b13b101ce873836912421db41c9813300e600746468d2b0ef60a5c03e4073a1ce0da4490876d0726439c28b851900e6439c350869d0d461ad415084250af2139a039c6a30a321a84273877500e60b3209eceb30aed04663168b6c818b1ad400e829901ea031400740fd8ade15dc3628d2081e718c474440f18bce0e3a06ec6ab241d036e6cd894481b305f41ee40d782d202ac00281ed030236144a240d18b521b5c83740b182aa16bc29b4071943a254c5008a0b138e28644f380711311021608282550d921ce403e4073890e109201cc4f51f3900865d88d65195231dc0c38d24803b1944863804d0725003e0e582f0800f00740038245001e101200ec00707264714202800700720e4a003c01d0e3e001c010801d11aa02c40398e3107fe19dc010840f000e007446a80b100e638c488883ff024e021414d80d1045e035c86a847281af114460c86e90d321b8402b8a0881a3031c2c0872a816300740109111016203441f083a281631ad406880b100420d94003801d0d6a034424480ae81a30634010c01d0e3e001c00e80210d3a0e3c09880731c76439c6e980d1015e03f434c86910d36114454c92f724b2082a068c007003a008434e838f026201cc09690e70dd21a44373869b01a234840a585810802067c0248a71008d0346003801d00421a741c7813100e638ec87383ff053605ea039c577027d00860108ebf00e502c605f80cd02b902be353822f046e1a1a039c021003a1ad465c84e6807b1ad40568632806f1fcc4f8402187fe0074003803700e600841a18345015e0e3c096814b007a38ec2bb86b5013a240c2c98238807b008400e80af071e1ad401e40af806e00841a180af003a04640ef80d702aa001c351869700e63e64881857680430464010817b003a0e3c0968127000e1ad4056c4d70dc5008601b811900e600840bd40a583c61002010c36b0d2e007400386e305361b640104073803a164409883bd1b860e3c38b80f106d60d44033403d8ce62c1a01bc01d21ce1a5c3518393025a049c08c86a70572001c35a8021006e0364113877a806f0074873800702320ae43538393024e3acc010c6970d46108200ec007003a229c0108037007a168c039403d806e008434e90e7003a001c45380b107fe00f404f403780421a748738007003a229c01b823100e73afc04f405b8e4e17c201bc01d00421a741c783ff000e1a4402484cf006e0084267869d21ce0e3c02c8007003a229c02d8ddb029604f202dc4cf0d321a4404f833105362acc304403784ca1c94417402187fe001c01086cd06ca007420081e1006e01cc25e848b093d00de3668365010a444420786b502ae138c0f98029075a0a3415b80ad0b4a10ea010c3ff003a00840038343067e046420081e1074a16940c281910cda1a8c34b84530be1008600e8007114e008401b848b046203f4319830f00b6101431f81e10322029421e8117206a09a47e740a58aca09f202dc01d004200dc17684010d6a42ea01bc3ff023200dc02d838f0d42008400e80071d46029202dc007003a0e3c268833100420dac1eb86970d4610040f080db032211342f84037806e00841c58119003a001c22e866c806f0464198801d09a2001c200872703c2036c2d284530ba21512010c3ff003a439c34b84010d46001c1c987270be21cfc0b080d109160cf406e86b50042036435088a70c660c3c0f580f309c6016c08b80371ee63fb47e78f1520c640d41cb80df0af903ce2b284bd082614ea068c3ff21ce1ad401086970d460364350801d000e0296453840101f20d2c18a839e80430ffc198839321ce00742688cb70d2e1a8c00384010e4e07842f8845301b50076003801d0d3a00840528211016b07cc3b940a5804200740528ebf0163376c3488554814b007404f8021003a1a7487383ff007b1a6414681ff0536133c52c4021803a1a741c790e700b2001c0ff8021042202c449381368043007400380211bb6374c348869b0092011c26784dd0079008600e869d21ce0084118809f8c66054a010c01d1ba61a741c790e700b21a4434d8007016a08b4024804701e615dc1378628803b001c35a80210d8a084400e9111010a0d9427181f3153500760109103003900f60d183fe803b001c01086c50db2084435a81bf013e0e3c873801d046e3644052803d09d2101204fc1a1004206fc323836706d2034411b809f166103460038eb301a206fc6c8836b0d461b14205877b08a2070c19783fe837f3acc05ac09907fd00861028ebf0042001c3668365037e00842078205045e0684323800706ca44442c78895016a2b5417e42058042063600386cd00e502b61b2866c80430ffc15d833f02320cd41a18021040a001c3648453074a0634056838f0d4610042bb83cf0a8d02b615d8343067e0084102824b000e114422986c906861ad487386a30d42036433b80ad12550aee15d83fe85430aac2fc82a085771dd401041a3866a0cfc0d183a48497))) (q (ReplayFast.packedGroup 6 0xaa4302806b00ad014e36486a300060dac03e8451044a0c6c0e14003800e0084453800f0006014c371400380e2008400783690d421a8c364858d08a202ac195839300b601cc33c80030b8a1532001c8e70356000c2578a0880e717145ec820a80e31b24010800f0be6027400f802d06d61a7435186c9049201cc05985f10a9a169c72690ed184a12d4254807081670dac5808154813b0da4351858d0dc600640458d970be21072039c43d024a0472010c00f00420d9c5aa801480af2454048808f126e1f941924031811e24dc469890b12721f945e04021801e001c01086e305b601ac2c9815b1d6624dc496891b125e3c7448e402180e600840188b5504ae31ca018c007001e008407e803100e601ac3f28033058e015c20a8413083201f430481530d0a052450e405780660b1c003806b077a03cc3f280db00fa34642b6906100ae411a039c62d0041015e2198d230bfa324a010c03100ae01f4273800f000e01ac75987e500e60274209847f077a34642b6802101b6186483840738c1a32bc873838f051a1a142ba811f0262416483990710cba01ca02bc4e7001e001c018806b0c5e1f9402b809d0826114423f83bd1a3215b405980db029241842198d2280af001c00784e700d618bc3f28057082a012407240578c5e17641de80571412046202bc59300ad0476351861e8063001c0078031023a164c16d86e308260ef4003806b08a23acc3f28118823b003c018809d000e0474371808f1b2e181416d86eb194201ac7598937125a246c469890b1b8a23ea08ec00f0062104c1de84e702fa001c03587e508a2046204ec09108361b8a018c00f013a047402484a70061036e6528c711756036c68f40d18f5a046c6c587b70a1100c67598007023a0124007809d0b2639340358c8d16021f9406884b5001e02742c9800705b607c437181ab006243b2068c00f077a001c16d86e30bb228242b88d1901a1047604e800f023a04f448886911a4104f60078007013a0244371806b082a0ef43f2811d0c8615dc67b8e9f1c990476007800701221b8c035803109a619646468b010636050409e862f0d86047209ec0070fca04f47264141a1da12a40f88c24827b1a7410383c9053a439a07ecbf71a421a5c1c7813101f9027604e800f027a050421e8131119d05061de8e88827b18bc04e40b1877a109408086e3122a418a04ec00f0162139c3358375087a03dc04e40b1800e003c02986e3016208c415c85768163001c018800f0aee054c2ba8131077a16440bc8f5108ca153426c81cf01610496269848c823315b468c85a90ee241ba080c1010232347a06cc06b0fca036208ec5d9099e1d3206ccca518e235841ad80d88183418482380c10202181c08cc42f086633ea080c431086633ba06dc1871ac103666528dad175503160a08b8c814707ec0ac40739a4a357447e8d3c801f03dc00740698a0a3122007c00f06ce1de439f823500d20982038c45f084901a6007877902560d9c5aa80d901aa0f6a007c073000e003c00c8029017e032406681e9014604dc2c480690ad6229c2d985d280d3003c003805380d62272007c00700e61ad40348071018a2d5411882ff02321a8c34e869706d60a940ba877d001e001402981f9115e169c09284d5020206b41504053a0c23c3422d89d320ce0ce43ab86470279003e0ba8bad00a61ad4473811d0e4a0354007831f000a096406d814b1892188c2e3414b82da052c4288a1e829721442e34149a0d2411c31b90728283348c6d68c92827b170c855407180d203147598b550d3a046400380730916153c12c813d00e2286209ec13d0c3a312209ec25900e212c44fa411d83920642062ceb30189035e25889e9137627ac0d38946818b001c034816d00d61f9450e8cf1131101c6282867a80d301a4118807102ea001c0398069059e01c45aa86a30b12147412c842700d62f42038c073000e15ac2b2806b04b228644a989c714021aac0d38a0a80d301cc0628069079a0e3a034c0c500e61624003812b0266035c28e806908821054024830d00e223b45fb864881af1a8c3a34069887201a2062c0730b12001c2b2856b018a23743478070818b01cc2b58565018a001c03984e100e301ac03840c580e615942b580070282031410b806b023a287c624818f1f4a30f2062c0730ad6159428c85150266439c20590e70d3a1ad4003806b0d4204742e58a1f0c92128c624842505420c7c331881b031e0a4c67684bb187901ce03987cd10de222c439885f0292221a051c08b011a00146c2885e80e701cc11880a316aa1a7435183670d2e031408c82c909cd028e0398b550d3a08c435183670d2e031408c836905fe140c05186a3029502ae34b8768814701cc17f8b550d3a08c435183670d2e031408c851716aa1a7470184e680e701cc26280730146001c0358005164633dc4c489c7136e287474d8214814704f4039c00700d601cc05180d717ee2762051c00700e6028c5fb806b138e26dc1ad80aa8147001c03980a3071e0d4c34b8d21015503de07b801c815701ac0028989138e286450e86ab1b59028e0b0823500e605a405584e5014505a60b0838b045a08d43148073000e07b435a882502d205ec2ba817d8d8634820bdc03109ad05a61e48be30e0212440c4829282c3001c039806b21ce1a5c690815d800e2762039c07306ce) (q (ReplayFast.packedGroup 6 0xe72029c00100a603160a986d30336054c0018001018a054c2b1800113be1aa442387cf0002061c0ad8980830f00040a98003018a158c00180010d521ecc3e98bed12962cfc04b8bed086212720adc4311c81054e0b282bf0002378441c870f02a60fb44a58ddb02b62a4449a8a8e82b7378441d87f110721f0c41987b10ffe05220a9cde110721c3c001815302b62fcc0bdc9351339056e6f088330006056a0a9cebf057e000c06c4141844623c2029ca6f036d00060a0805300020a543548153077224ec4b683ed0e1a1d5479241538282103c00080530a920a54354899f133a1d54406870d02a605a2000c19b0282103c06c80010153162414a80a9036d03b6292897e8153153c0bd80658d2a1a8c93c40018002050414a840f01b201940e681b680cb0504207829501b203b2000c141081e019409c81871bf216b400084d10151061e0a0840f01b205042078065052a03b60768339036e2aec32040ed98b206da029c1411d7e103c6ed818701da014c09240ed830e03b20ccc7ff0b3d03b62a486cf03320ee44af80ed03b9066614a899d1fea06dc218832c830f0a5403280d9150a2c72032c56500c905060038141030e185c32741418282064600381808283050400181908283061c0cf81410d520ed40cc89b28283050400181b70a9e01943cf419f8006193a0ccc70d0ea9050600181410323066c06c4141800606441da89a7028206320c8c19b000631640c4415f82be35f20c7c3b5134d063616b89a8831303640db4187816606166ed818082fb37840be883283033b344c5863882430d5c090417d81b606da0bdc51f0a7e070428e403b89fe00ea0bcc6ad061505de358831082eb1af40ec416d91820bbc42c4169927e0fa44c6416187da0f94512415f87da0f9453a415b8ffe32644ce4153933a2bac1568ff30b7e0ac20a5cab7126a2ad20a4c5630b7210c464c859b0b3a125c206846a81b7377406d414795ca0fac56741418ac210bc354870d10663c2436a413d8a2639ac144894880e7354c1dc807282673c944ce41278dc20db471b80530d262252029c36d15d61d9c02941258cd208a41f682dc823b3ae41d44119963a157c62b8bf880c7018c4b641058ac62662080c99d07ca2bea07ec3ed07ca296a079c3ed07d628d2072c0f505f1038e07283b9076a038a072c979076e0972071c56315dd036e06d83ed07d628ea06dcb3b07de293206cc0d907da0fac49e40d992e20fbc49f40c58ac6031451f83eb14a103161f783ed167d030670d899c816b1ec424b40b3800e026a012c12706ca1ad4117802508aa0c1c23f40b1811e0b6c3758470815b33e423f40ab811e022c05f80cb08e9029e505847913cd028e2408db280ab01541a8409d93620edc4b4409b9f1e000c4ae408589ee038a005c00b21ce08bc31440838df2259a03ec563130101ce4b3855912c501c630c84b0800714e400140678ad6443a02dc365016900d601a81050216151a023c019008d015e09984c10a05014e2a583dc808f00b42218ad4801f04ac09986b5006a105c007403d852a06da018c435153a22aa010c75f143900762a7814704f5003e09985dc80071ad400780210b1a000c00e8a3d07b6163435a83330dc22404301401d8042000c270801d046200840078003007a16344748235045a001c035862d1d661f940188131197618a40fa838f1e2232bc1a9815f0c96271c50e8a19036a262201ec021000613840038021114e0074007800300d61f941248235087a040401e838f024e3a4c35a862d20c62454056403d846a08c42c6836b07163c440298066803b001c00780210d6a000c03590e705721a8c34e86971ca2026c69082130fca0074018c43d0ae607e4060401d801e008400190e70d3a0ae434b8d2102da001c35a806b0fca026c72883530d46011c06c80c521ce1a8c34b8d210d420ae4003806b087a10cc31680b120c6114448a86e28007003c00380031d6600741b38dc316aa01ac0fc8083143100760038eb3001e00c400e838f0262000c01e401d801e00c41c7813100062d5487380a3000e3acc14881f90ae60072018c0311d66003c003805b0dc60334065806b0cb2015a02dc00300620084759800f0b1a001c038805b03ea00f202dc0710062016c65740718062003c0988003000e3acc01ec1f90ae6001403490708063003c010858d000e18bc01e86e3003202fc06580cd1976110c27582c100d61964018403d8c5e0dac0038003001e056401e84130bf217cc1de81f90ae603ac03587e518ea0c1463b403d8d421a5c01e83930656016e580800f05fe0dac00f869d0042163435a90ed00ce06a43448f1080a7029c06190ec807b000c003862f0c2a1a8434b800f026207e42b9803d0c260a5c03587e520ce3c3422d8a1d13a6069450f403d8c5e000c00781310ae607e41b58159000e17d400ec0eb00d626da001c00f0d6a000c37087cd06ce05da001c021001e229c2c6800700062d54873838f045a08d4093801d007a1b8c86a8a07011602fc06581ab069a016c2c2860500a5016e36486ff00b500f60168451010900760078003071e049c8738235045a2d543648021114e1634003829d003a00b404580cb019a107401e85f300a701ac018403d80b61a7c32c832a803b00f403587e50791000e00780210d92000c453800700a61b8c04e80bf003a) (ReplayFast.packedGroup 6 0x21c05e40e384b6089423483fb021a08aa05ec6cf117e008c4e8829504b6158c05a84e680b71b3c45f8023052a096c313805b139615cc219907b08ce08cc37e884b0bb2296202dc2950046189c36788bf04b602f4044805b08ce0a9c234804d0ca502f636788bf00460a54664825b016a275c2ba81771d92139c65c80e2816b1b3c45f833b0546016e4ea821709e1008e05a8365004603a4088864500b600b404884e10ee6012429e82df03e5016e01180b501d20444207822f046e444405e805b0d0e043c22884e1087a3bac50440bd8c8a103c11784bd17e202f402440e9816a1b3c35a80230222191407b80e911aa1c2442c40e9816a1b3c207911101d215cc0fc80fe81d302d43658111004644441b286b50b1228f408e84e10c8a03a433b82f482af0d9401480c91979052e06d82f6808f0d64388814b1981008e05a800700461b3405a836521ce085c88886cf0222191414a86b702ae33dc2bb80f702fa03fc39789c90b26011c012417d86b208644f8415b86ca439c11791110efa02020abc36521ce085c14a88d5128a03dc0ab88950bde00220abc1ed17c61c044ea818b1f49008e05a80070d9e02d401181570ae234641b290e7042e444435b86cb01fe03dc3978025001a2722011c3652222032401183a70bee0eaa0abc0b5000e02d41b290e722220164117862911aa1ad43678cc9040615d407b872e829737246628cc6816b044405a86cf1d7e22fa088c0b50d9e18ca07fc3650d6a1b2c0f981571d2204442f7828f0e5e1a9206dc02b003208fa05ac62d0336096c05a80ff052a275c081814b01b6272a0a5c8790d9a1594106803b0a5d04360a88e9082070a544e4843102b502d60cd862d016a191c4e88563052a275c6f088390276275205ac9d1139218b414a80ff0a4e275c21881db0ac61adc6f0859b034a093c419840d016903fe07f81030b9218b431382951bc220e438789d7126a2752081c103113e03fc0a5810d0d9e15d439789d1038e272c316829513ae377c41986d513aa19f43ec414b81fe052c2e489c90c5a10c414a89d702b706944ea414b8296040e19b8102829727244e886d703b5043614f829d00e9040e12d86cb07fa1ccc259874881ff066c001825b0d96189c14a83a906da0c640db40e38006189c14a89d101a611ec2ce80e2815302842c98a6b015206aa07ec0070183187406040fb908e24cc06e40c180d6061438f864f0182063c2b18c38815304343f0409b8de61f84538406b8c3a01ac04d84f300d7001c03580fb076a03f4082406b81f60ed44ce80a900d606dc0a580ff0942193a07fc25f1d7e049207dc0fb01fe03f600380fd076a267403580a90b1e1acc3558997127e1c2c081898c81fb01ac054858f0d661aac4d980fd020712840de864f01b2040a07ec0fd135a1b943a98941134614940b38193135503ee03580a90b1e1acc0ad81bd031102a6054819081c31ecc3f786e50f421d4c386885302ce102407d83d30b0e06540e283f701c103ce51583e915ed036e2b08802815302a40018186815305f406d80a9076a03ca06dcde11066000c0db8ebf01b505f66f08839000601ac0c6817d0c8e193c09d80c0831b138403541878ac206320adc6b701fa44520a5c75b1bc1040e32686ab1b7d03ce001899d1bc220e438789350006267435b8c7f17fd02a600180a90e2a1c4c079814b07da040c53140f38d6e03cc0ad8b4b1cf62d42054c0030d6e01ac3558de1030e445441c8647015204ec4ce83ed14c9063e5bf8128830f000c35b8de1222a20cc0798a4718ca2cd20a5c06b0c8e1adc35581b70f5a1c5409d814a82b71adc169814b98d239ec62640fd81fa052a054c705178501ae03580070151054e3ff875482930e546d940a9829202a40c74149932202a630e80a8817723bc5c740a989e602a400082170176267400082171b663e943ff87550302036475f819e81770fb490040a9927e0ed44a0403f942a429450240018002274c000803f015202ec2078302817700fc20780ba81c72f6c1f68a80817700040548931017611e423140a9800202a44e440b384ee3782054c0010152068c4e840a98152103c01f40a980021b3c45f80b3015200fa059c001007e0a5421581b680a7059c5f1403f80d6000602980010166103c2a4400180a6038c059840f000200fc1dc8990807f2b6c1f68a26800300fc0598295081e014c0ad83b900022bac156899d02a6018a000c0e30166103c0ad8295000200fc0c381a11036207441187ff0f621f043f881488343097c49a841e830f0ee414a840f04a6306c57582ad133a3fcc326880d0146206c13c83d882b700fc059829501c6014c0ad83ed070228c43f98a2e82b7103c5118ae707d22b5c57582ad133a054e5498ff2807f02cc20780e300023afc0928e19007e1002071c0e3052a054c0ad83b901c6103c000899882b7014c00080e3081e061c0d0815b01a62c4a0d0c1a10347158c0ee41a18002014c4b341879d7e038c14a800100a6103c0a9832302f73e94594415b97da0ee458740e3800e0594029800101c5054e2b181b681c7038c0db40b380a602cc0c0414b97660fa452340c580062662029c053052a0314001842c80a7014c0a58001000603142b18aad07da305a0a5c0c50006014c6f088390e1e054c0a5817b1841052e1f6814a82a7031400180531d7e)))) (q (q (ReplayFast.packedGroup 6 0x1f4661862100ca10cc2f48805193a444203ec61b12ee272c1908433184d01ce004801d12b9017e0048057003a257446a86ab13ae25dc17086251db1015e004805d00be274403280571f8a263a032c55d1395015e35580571395017e004821113a2263c4bb83eb0d5627340a789ce80bb085c207805c80af10cc06840438d56210a004d1030802017c2a8801d1c62443c363804307fe078c06393590012015a024c0490801018e4b6804d12d5017e1ff801d00b6100202ec01d0069016e9b391030b6d016680782851ddd01262a881e307fe0124063935880af078c1d3859925d1010e02b85510092015c2a8801d07fe031c0529358806b00d4021405787fe007404c404392aa087c4b8401d8086000c000801d020e015c46b8c8880af0f945f3404d8c321fca00ec19b00863acc001800111ae0072021c04d0086066c75980010d562abc42087b5143a271c50f84a5131101366ed80428093154c70540178006005a023c9d513a2273430c859d0d7a0af2021c1070002276201ec22302910036219800c803b00745a383e717a900761f583e516c9003e355811b070a0342006c61906be377c7ec855d0f7e1fd440d8b9508da1704331805f01ce06e45534001801a001c024801d18b2003c00680490e3e007400080d90da20a5435587b3108e1f74021897f19d225ec27b803d0a220df42ef87f880870a541118fa9129e00f200ec00d001e000414a801d0e3e011c06c80351f4a04ca00ec00d001e0004024854f0e3e005c09381250b120a54355801d008625d44be80ed12790126007800d00020a540db871f01b100d61118fe4803b26344ca893f0a4a265a007c00d000e0074628800f133200740078001052a264c4cb80491bc213dc2cd8034809325c44c683e7036d003e00e8001052a003c4bd897f036e0e0c059404384462c6c21b803c803b010c0828043003a000406c807d0a9e0a541118b1b007a109c08f85210ec61a5435183a904b601ca021c01d00020a540c4401d803a010c000807c80870074082854f052a0fac1118b1b065200f200ec001052a00740238de11066005402183eb036d00760068001052a007435b8de110761fc40248b3f167a20fc2cd81d525fe1daa024c1b7002a1d0200ec8d7003a0a546f080431065007614a8de11066019400e404792e20ee44aa40438972263201ec6ab01f500d61b68656804b156c01e4023868e0ea2006c00d00060d9400090e7222201641a3875c802f1b3410688df026a0dc40a8825b0759003600082950d5625dc00689cb002e263c1f58223108e037486990f90d02142c1c4400d804600044bb800d052a12f42138b1b131d008e3138016803b1ffc0b584bf1c81005e0008977052a003c4c7400d93a2158c4e789d1052a0032007c3eb028100362cd847a80030004003800d011e003c0008003002e0004006840f000600a414a80232222016405f9177064e0334045808d001e1ad400e81370b1a39440c181aa803b0004007800d0d96055c016853c802f191c2708470801b00040118295003a003400b840f045e444402c83650d9a056c35a8687104a0c9c49280ac802f0004006801d081e444402c83650d6a008c14a86cf01ee15cc0fc83271e4e1b2c012892504d623ca006c001000e0074000840f045e085c888805906ca1ad4011829513921adc07b8327001a005c2ea85e50f6e20e42158de0801b1b3c0fc800c803b0004207822f222201641b286b500460a54095838d01ee0c9c225400f8002001c000840f042e1adc00e86471392011c000801d0c8e1bac373840f045e085c8888365008600d42a78cc90d9a003a00ec001081e444402c80030d6a00740478029012202242388049009a08e42c78e26809b0074000840f0d6e085c4e480479546003200ec0010d6e103c10b911106ca000c35a8023052a007446a80430b26011c3668e4d037a0c9c08e8c5c808f1b3c08f8d19008d010e00086b7081e085c14a804d1391007600086b7081e08bc10b9111052a010c02b877d01021b3c68c801c80af103c117821722220a5402b854f0039010e00086b7081e085c14a89c900860136628817c80870004207822f042e444402c83650d6a008c14a8629025600d42a78cc90d9a03dc193804308aa1c1a01ac6b7052a00761ac89d48003013400e871f016a000458e804d1d7e018c14a81330ac2063a000c023009a3afc05a8063003a0a5409980350c8e000410b803b82a636ca01ac6b3118a0c9c20081e700fd0076026805b066e007408c8ebf00c60c7c14a80bc803b013402d8337006a164475f8063063e0a5436781330bae193409483d9003a066440d4035809a016c19b803b006a046458e8295100500ee32382ed000100d6026805b066e052c3598023009a3afc02d833700c60cf436582950d6e038c27e805d0002163c03f832703ee04cc0c7813b0c9a153c42b86f71c9200ec29f85950069017618f86cb052a202402e854f0179038e0268ebf00b60cdc031831f052a01cc05ec129026502d60cd804c8113023c04582f480bb1acc3a7876309fa1ba402e820880b70ffc026c023052a1b3c45f887900b6013412d80e3041a08cc4e58c9b08ce158421989d71d5e3ac483d81030c8e172a026c05b0d9e21e445f8023052a27442b1825b016a275c0718233054e0a8c026831f0cc6206c6ef89cb0112) (q (ReplayFast.packedGroup 6 0x1c012801700020024453801c8013005c00080091c620072004c017000200743658025001a00043588067001e441c4f789fb00c2153c00486e7005248142a8816c8013000403389ef13f613d42a7800f00c200243588a050b4200ac286920503ca15444608e2100460bac4f08703007e0e044cd402b93de00a66fc815f0775009600089d3002e000400e8001141a38c488786150a9e440c50b80250b362812012cb7f0bc5008e32380a10b26247a00ec5491431005e00089d30336003600089d3000200742a48017003a003438f80010d6e141c35485b5073a37e401189fb0d9a266c4468891129a281429184f713820d5c0704017803a003400089ef0e3e0004011801713f5008e000839d004900760068001003a229c50c401d801e000450c800d0e3e0034000806713de0184300910f0a9e37e41dd89fa803349440778d3f05550036006801d001e376c00c8001142d0036006800114310066011801904c60072011c0190c4a003400088d918463b745d5401980320004506401d8002152200cc0010032007414a8563028e06da00ec019001a00045974019801a000446b860101a62862007c00113a5003600089d300020034004910300c21804506910f0a9e38c430a88e3142d0036006910f0ace440c7598048801b3acc200805b07fd002635686af17f50006004800113b2001c006800900022682006c01d001200040d9801d001222fc0068ebf001200040088988801b000400489a1000200240068a1f0c36007445f800f143900467d48a1c801b002400e800112dd002600480c900521b1c00e800d06ca00444538cbc8023004401480190056103c11e9111026e38c4003862b0161004610886c702ad0036004801d003200b4363800d0022441c36c856b088621fc01184330c56036c05f801922ee032c055834f12ee22cc02c402380221b1c88380091b8200342b5805510fd00468818d9100110036004801d10c5002636386d90c561b1c00486d90c2a441c2b5854f003a0044011800d06ca444408f9255081e085c1d485f5006e010c2198512806f001c4f885d713e619346368735091632aa006c0090022008c36391070ad6153c36c88a70d6200dc02e89d700c200342a89205118205b471080a1087a2794390400d80ae0b5428787d50fce003402f8c12801b087c006405f98122f4c0b88a5680bb00244538011004600dc02b86c7220e153c02e87d913a901760048011004600dc36391070ad61b64358806100aa154490288c102da3884050843d08661c8202bc4f709ea27da02ac6c70db21854883854f0962018436386d90c2a441c2b5854f086604f43ed87b70bd2087c0b4403780121b1c883856b0db2229c35886ab1396018401b8551240a23040b68e2101420154381843d043e125439040238d8e441c00e856b00ae0d9401140578d8e1b6430a91070ad6153c35880570e3e25dc4e7821d13963e8c4e48283048612c202bc6c7220e1b6430a856b0a9e229c03081250d56035a01bc9eb1376251c29289e88023002436391070db2007430a856b114e0044003840f042e00dc04281ef00871f6c3db8eca806f007457f4023804619b2008c0090d8e441c2b5854f003a00dc008804313ae273c4b084f70fb225aa021c6c7220e15ac36c86b100c2154490288c102da38840508117087a1c82008c0090d8e1b6430a91070ad6153c453801d00c21aac00886ab096205840798adf1446149456b40378d8e1b6430a91070ad6153c00e80370e3e25843a184b0806f007436386d90c2a441c2b5854f0de212c44b04011963228a458b852515e9003e3aa87ff1e9d002e0d280110c7500266dc86b100124444005800f0d8e1b644f6811f003a185485f854f0bfe283a007cdb90012002c00786c70db21ac42079111003a085c08f8615217e153c01b80430bfe286a021c615007500de01b89f2801f36e4004801d081e085c031400d93fe27140908950801336e4005801d001227444eb895d0c42019401d89ca8013002c004910f0a9e0184006899900fe27b4219800e801b00747188615221e153c030800d0086267c7188615221e153c01d8992808f362c33f84848087087c02189f3138a10cc1f290d28087010c1f289bb007710cc6ef87bf022611b2006c967059600ec56e8ae71162003201dc96112b625b41f28070801700ec46a8007001203dc3588365001613fc3639111081e085c1018aa517c6047436c821113aa1c6430a85a91f4a0f1c32a873080771b1c6f680090076084402389d6807700ec508803b003a38c430a910f0a9e1b1c108835d00ae267c10f805d07ca271201dc01d1c621854887854f0d8e08441ae805700be01cc03e807f0076267203fc3e5137d01f67d28a0e80e71aac10b821f04fe01cc129899d0bae1d540e887ff101a2fb41808dee80e71c343aa899c80bf1b1c108835d003a38c430a910f0a9e015c039805d00fa2dfc02f407d87ca01344e1405d84221aac7d2805d13f901ce10f827900bf36242f1405784221aac02b8b2b163e1d1402e405780ae017c5718af907ca05ea02fc6ab11c60134080405da54e236a02bc6ab00ae2b8c57c82510eaa2ca202bc21100860e0456f8ad715c205d41e1872c80871aac02181d5080a0c7c428402386ca008a004cdb90011008e2079111025a008a004c05700ba002402f807313a2) (ReplayFast.packedGroup 6 0xf2c70e804b091e00cc59840119432282c4fa84f700fa0574138800313ce16d450e85d7002200c2011c9e71416019c24d8a948007018c4ec85b5143a057402280030046262450c812f00b1008e0f2858b00ea191c0508a6b067e0cdc0a68445013e071c04d40038b16018c4ec8a1d02ba0114357895307da00f401f80230dc228642eb80030c8e06f433089f50272375410f896f152e000404989b706aa205450581d50d7e13dc3a881968007287450c803d02ba01144a983ed0b6a26240048002807f00f401f898912a628640ae804507da1abc1118080807f00f42c5815d0c8e00fc09c89d9077e254c031815d008a282c0b380430dda28646ea8dcf043e45644b781e11029010e24c8dd0807f191c01e895300c6198424c8a0b02ce37441e58065008500f64a980630b6a28740ae8045023e09c450c803f006a00f44c48647212a19840438a0b0086014a01fca1d023e05741388a190bae237c50086b30b1606f42508009143e01a42f287fd211600fc505406380fe27640ae819b00c502063c6806a80ff057403f8a1f0476376c4ec407f82ba01144c483eb143a286410b85b50cb601fc001c06b0f1e1edc008800280ff05744c48a1913b22874022811f00fe09c446f8a01000226dc3608069040213e4505403d802200f203fc11f0b6a067403f8059806a004402c407f825e307a03ec71f13b101e64ec8ddb00e705740314071931200d400b83e7213101962c782e680870a6407290c6806f155c0ba4025804a010c01b405580aa09b41398ee280ab3b841428fb480930f9c3d94035809200644dc8007008a000401a40499d66008a001cdb31882006400182230089008e4e380010046268a01ac3b31345008e1da83b7008a000c00cc0190a9e01cc4358062803301f4361807d00ca25a4355801912be211c3e7803500e601141c280230db100d600c8969006a04244b08065023500d6024803512c50126039821100c500d603980630d863af44b480650d560122011c9690c2a3ab200cc07300e201e44b7801900e6011403289690d56008c01a86e50f2200044ac83550712335c108896310d6153c2b5804993f2259a011c019127601944b486ab12ca25ac2eb8847004600044ac402380e601144b486ab0e1607f44ad84f70dc219844b0401980e6011403289690d5625ac0118955025e256c1598fa90dca18543d08c0d0031008e4b4896b0bae01cc03280a100aa259c024896d0c32008a02ac96912d6175c03280230c8e25a42c980650d5618540b2896f1c6233744ac896500aa256a03ec96f00f325a4012c001004901960328073800e2572032c04507da0f9449d895b00f201944b389690d620a0c4af896b00e6075c03e407380e625a203ec96505d2258203cc04507da24ec2c683e512b61b841f5895512d201941208c9112be25ac039c96d0bae469c63640718002160a012c6cf0049015e02b8c28805300a47878273205d004630a801080d70e240008355136d009607e802480c31b3c0314045808a018c038821113362674030899f008a255c30d89950d7a1d6415e404580c2267c0398045132a2ebc35e899b087e2672022c06b0c5e0114038407380d601c4361862f0db901c60388995132615fc4cd843300e620143ee8e3880e701844cf899b13263b0c4ce407180d6264c4cd807100c2267c110835e80e3229c4cc40378d9e00da035c9a1006f00dc0124067814e2872032c025000e018a02dc9e71792254a01ac03500b5002e326800a80a300044db4011802237a40008a130106337c0624037800203f421640199bd2009400089b701fa26c2008c001006e00446f489b6802300dc03380111bd2254a008cde9004a001c0128063033600dc00c89e709c226844c48a1900d2004200cc0191bd200dc0128ebf143e28640348431034a287200cc037003237a44c44019892600dc033809700ca000c00c8de9004a01ac0388a1f00e628641a18097092610c403c84d1218e19440288f5a80f3000c15580bb056a12f47b98ed708c21d5c7b84073800600dc004407180ca000c01b8de90012196c04b8037143201a41bb406587de00dc039806512de01c40b987dd12c21ab43d94065842e0ecc03c85690dbe05cc36c80650a9e1d2c0dd899280f300dc0128007134101ce04b849300e600dc03386ad00f225bc0b9896080f3000403c807d01de371c6d7827505163a8c1228d8680fb36dc69f8e4480f30a1c1428dc700963672039c09707de124c01b806703621ecc18f87dd00e20a1c142826d00e601e40258d3f1de901e67b0828f1db501ce31f87771ec901c64b7856902e6258c0918960806f1b3c0128007006d01ae138860e806f019c000806b006d019e38f8de90049019601680031329018e000818105b2268202bcc2100ae275a030c98f220600044d080c11335010e001804280bf0bac0a2405d90d6009202dc9831336086c4b4400b8bae002a02cc22316fe033a02bc0010181015635f83f5156101260f2858d041e17ac05c40438002027201fc6bd0c9a2e8a016c001135600b400389cc806f0004216402d92c60ecc4ca402b87420b8a014c27505163bea012c001027d008e3558ff51f4a1eb421382170fa201e200ec6af07da1eb200bc9890566271a007c0d501860d3a006c17f01aa03e41a74009988e2622000c0090002224a004c00113a6))) (q (q (ReplayFast.packedGroup 5 0x2c1318001004602dc7d88ba707260112011c011003a0e5c13682750052091482d401d8022002c000801d00de0a2c66a863f005600c47fb87271f26008c16582eb1eca037c02088e71fc5008e00e806f04c6335411d8007004500c60ea8401004700740378cd50c7e098c00b8349001600a40118044803b002c0228021003a3bfc131800100622e9c3bc8005205d00c600e802b002100860038014803b005c00883b7001600846f4801d050200441318031180203d40368077072500c602783ae804337a4010402385ca00042148004804300a4131863f19aa005c00883b700160004010834917ce1bd43f24021800e005c00883b7001600765308056802f00441db91030005002e1dc800a802b098c00a401184c60044003801580c2002c02240138d861b8426f805c802300044d2400b8016440c1d98001136a26c410f804d1365002e1d98050801318942ae803a8007000c5098079143e00244f38a1d19b6282a004ca1902ba011400889d90012128401a83e506ae190c2c78a1d0d5e175c005868d108e0f7c1238989042e0cfc03a400b943a0574022801113b20024250803507ca1abc4a9801d0dca0f8c3c887a100263afc4c4400982ba01143578a1f004201a4004814312a5002650c8021143e000c50e815d00160054004801701450046008815d008a008c4a983ed04e21abc01880330c8e27640ae80450046254c1f68271143a1abc50c86e50f2201ac10f896f066e0bcc15684fb0c9600843168b808063085c0404023806228740018015002e00d44c4815d008a008c4fa86af009238cc3ee87ef0066164c505857b007a075467b807a807b05740228003143a00c44c48015006a005c5098e3300461abc505857b00921fc467b85ba8063008c4fa80031426287450c8031143e00f431b8fd8807b00cc0ae80a10b26008c237816f015207540188a1f1432000c5098a1d14163fcc6ba85bc8067019c01140319d7e2762011c023055a000c4fa8a13143a286415888130fde379c505402393b200444fa815d008a00c410b8a19043e25bc19b852905e2279c049843502f20e1c011403193b200444fa8a1d02ba011450c85d700e60cdc01983ed12a6232401889e70c8a10d417a80931a9100ce50e89f502ba011435786e506c21e444f3806b119209c2018ca1f143a000c50988d1141500460ae800902ba01140088a1d13b21abc5bf8070802326240ae804507d6000c357801504e20202001c15d000601f4008805b00ce279c50e8a190012175c21140118006019c50589e700fa254c03189d9143a004450c85d70062191403484311bb100c62c486b317e237dc24c803502ce) (ReplayFast.packedGroup 3 0x8400f89d300121b0c78f801104c60084000824d003603ac00985670ad60014016803713a1002600b89d70022093413189cb001210cc4e888a703a600b402383b10b2d007e00e8263003600440108023002e093443c80f7012a00ac1a480af003e00bc15c85910262017c0d7402f84c6005c1a48011049a007430a89cb005e229c24581d3005a27544e98039139100be00b89d713a200244e9402b8036004402a839b073200aa00dc029003600040aa8159114e005c0b1402b9df60a148114029803a008e00b82630c65006e00581150216006c1c880448037042c08a801b005e098c157401d802200741cd826704ea)) (q (ReplayFast.packedGroup 2 0x5c00889d7000a1afc005800d06c6185401389d4801b1b0c2fc86d88017439c10b89d30c36243c4ea400980160114014800d01e2002413191b3005603e400b8021001e004400d8095005207a4098802e801b00a400480210036098c00b80111cee0254015800d0ad600ba004c01d002e098c319801d0c2a) (ReplayFast.packedGroup 1 0x18eb30001000e01280028003006400a800700220edc0018001001200541318ba90852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43912 : (runProg 6 (evenMask 217) (s43912,get4 s43912 0) p43912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,Z7490,(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R (R Z4874 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5380,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2656 115),Z6212,(R u115 Z2656 115),(R u115 Z2656 115)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4014 u12 12) u76 76),Z7828,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z985 28),(R Z4982 u32 32),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1894,(R Z5514 u32 32),Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z6500 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4390 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R (R Z5119 u32 32) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5754,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6817,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4777 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1299 28),Z5266,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5968,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7055,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,Z7576,(R u65 Z24 65)⟩,⟨Z880,Z4904,Z880,Z880⟩,⟨(R u65 Z1703 65),(R Z5405 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2682 36),Z6284,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z293,(R Z4069 u32 32),Z293,Z293⟩,⟨(R Z1017 u92 92),Z5027,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z1952 104),(R (R Z5573 u114 114) u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2962 121),(R Z6592 u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,Z4596,Z459,Z459⟩,⟨Z1195,(R (R Z5166 u109 109) u114 114),Z1195,Z1195⟩,⟨Z2186,(R Z5783 u117 117),Z2186,Z2186⟩,⟨Z3373,Z6872,Z3373,Z3373⟩⟩,⟨⟨Z691,(R (R Z4797 u12 12) u76 76),Z691,Z691⟩,⟨Z1358,(R Z5292 u114 114),Z1358,Z1358⟩,⟨(R u63 Z2413 63),Z6028,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3596,Z7174,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,Z7637,(R u1 Z40 1)⟩,⟨(R Z915 u114 114),(R Z4931 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5441 u32 32),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6352,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4197,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,Z5057,Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R (R Z5613 u32 32) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z6664,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,(R (R Z4736 u12 12) u76 76),Z493,Z493⟩,⟨Z1225,(R Z5202 u114 114),Z1225,Z1225⟩,⟨Z2233,(R (R Z5819 u109 109) u117 117),Z2233,Z2233⟩,⟨Z3427,Z6897,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1449,(R Z5323 u117 117),Z1449,Z1449⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6080,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3654,Z7232,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3978 u12 12) u76 76),(R Z7772 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,(R Z4958 u109 109),Z964,Z964⟩,⟨(R u36 Z1828 36),(R (R Z5484 u109 109) u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6428,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1101 u54 54),(R Z5080 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u104 Z2070 104),(R (R (R Z5639 u32 32) u114 114) u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6751,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z602,(R (R Z4758 u12 12) u76 76),Z602,Z602⟩,⟨(R u57 Z1253 57),(R Z5231 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u36 Z2256 36),(R (R Z5858 u114 114) u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3495,Z6957,Z3495,Z3495⟩⟩,⟨⟨Z794,(R (R (R Z4853 u12 12) u76 76) u114 114),Z794,Z794⟩,⟨(R Z1498 u94 94),(R (R Z5346 u32 32) u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2576,Z6144,Z2576,Z2576⟩,⟨Z3718,Z7329,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,Z7499,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5387,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2660 115),Z6236,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4022 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z989,(R (R Z4987 u32 32) u117 117),Z989,Z989⟩,⟨(R Z1919 u109 109),(R Z5519 u32 32),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2950 121),Z6518,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4408 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),(R Z5124 u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R Z5761 u109 109),Z2145,Z2145⟩,⟨Z3325,Z6837,Z3325,Z3325⟩⟩,⟨⟨Z654,(R (R Z4782 u12 12) u76 76),Z654,Z654⟩,⟨Z1313,(R Z5273 u117 117),Z1313,Z1313⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,Z7070,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,(R Z7599 u95 95),(R u65 Z28 65)⟩,⟨Z888,Z4911,Z888,Z888⟩,⟨(R u36 Z1715 36),Z5415,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2688 u51 51),Z6300,(R Z2688 u51 51),(R Z2688 u51 51)⟩⟩,⟨⟨Z297,Z4096,Z297,Z297⟩,⟨(R Z1021 u92 92),(R Z5033 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1960,Z5584,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6614,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,(R (R Z4636 u109 109) u117 117),Z473,Z473⟩,⟨(R Z1206 u32 32),(R Z5174 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,(R (R Z5790 u109 109) u114 114),Z2196,Z2196⟩,⟨Z3382,Z6883,Z3382,Z3382⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4803 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5299 u114 114) u117 117),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6036,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3609,Z7196,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R Z7658 u95 95),(R u1 Z45 1)⟩,⟨Z922,Z4938,Z922,Z922⟩,⟨Z1776,(R Z5465 u109 109),Z1776,Z1776⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6368 u95 95),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4224 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1075 u117 117),Z5064,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5618 u32 32),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z6696,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1230,(R Z5209 u32 32),Z1230,Z1230⟩,⟨Z2239,(R (R Z5825 u109 109) u114 114),Z2239,Z2239⟩,⟨Z3443,Z6901,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4827 u12 12) u32 32) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1458,Z5330,Z1458,Z1458⟩,⟨(R u104 Z2489 104),Z6096,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3665,(R Z7262 u95 95),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3986 u12 12) u76 76),(R Z7783 u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z4966 u32 32),Z973,Z973⟩,⟨(R u36 Z1838 36),(R Z5490 u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2908,Z6448,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z342 7),Z4306,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5088,Z1108,Z1108⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R Z5648 u32 32) u117 117),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u126 Z3198 126),Z6773,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z611,(R (R (R Z4762 u12 12) u76 76) u114 114),Z611,Z611⟩,⟨(R u121 Z1270 121),(R Z5237 u32 32),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z5878,Z2274,Z2274⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4859 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u62 Z1510 62),Z5363,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2586 u54 54),Z6160,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3735,(R Z7364 u95 95),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7518,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4886 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1678 1),(R (R Z5393 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u115 Z2664 115),Z6248,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4027 u12 12) u76 76) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1000,Z5009,Z1000,Z1000⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5547 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6532,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4455 u32 32) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5142 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),(R Z5766 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩,⟨⟨Z663,(R (R Z4788 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1339 u94 94),Z5278,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2393 126),Z6000,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z7101,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7604 u95 95),(R u65 Z32 65)⟩,⟨Z901,Z4918,Z901,Z901⟩,⟨(R u36 Z1724 36),Z5428,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2710,Z6320,Z2710,Z2710⟩⟩,⟨⟨(R u7 Z305 7),Z4127,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1027,Z5039,Z1027,Z1027⟩,⟨(R u104 Z1965 104),(R (R Z5602 u32 32) u114 114),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6624,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z485,(R (R Z4679 u114 114) u117 117),Z485,Z485⟩,⟨Z1213,(R Z5188 u117 117),Z1213,Z1213⟩,⟨Z2212,Z5799,Z2212,Z2212⟩,⟨Z3388,Z6887,Z3388,Z3388⟩⟩,⟨⟨Z705,(R (R (R Z4807 u12 12) u76 76) u114 114),Z705,Z705⟩,⟨(R Z1393 u95 95),Z5310,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2452 u127 127),Z6048,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3620,Z7213,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z7674,(R u65 Z65 65)⟩,⟨(R Z942 u51 51),Z4945,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u115 Z1805 115),Z5471,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2829,Z6396,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z328 71),Z4243,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,(R Z5069 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5623 u32 32),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u28 Z3081 28),Z6708,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z535,(R (R Z4748 u12 12) u76 76),Z535,Z535⟩,⟨Z1234,Z5215,Z1234,Z1234⟩,⟨Z2243,(R Z5835 u109 109),Z2243,Z2243⟩,⟨Z3456,(R Z6923 u95 95),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4831 u12 12) u32 32) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1469 u61 61),(R Z5336 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u104 Z2498 104),Z6108,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3675,Z7287,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z3994 u12 12) u76 76),(R Z7792 u95 95),(R u36 Z157 36)⟩,⟨Z977,(R Z4971 u109 109),Z977,Z977⟩,⟨Z1873,(R Z5497 u114 114),Z1873,Z1873⟩,⟨(R u104 Z2916 104),Z6468,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4318 u32 32),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1123 u94 94),(R Z5098 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5717 u109 109),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u63 Z3229 63),Z6800,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z621,(R (R Z4768 u12 12) u76 76),Z621,Z621⟩,⟨(R u121 Z1277 121),(R (R Z5241 u32 32) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u76 76),Z5906,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3519,Z7009,Z3519,Z3519⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1521 u32 32),(R Z5369 u117 117),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u115 Z2644 115),Z6180,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3756,Z7392,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,Z7554,(R u65 Z20 65)⟩,⟨Z868,(R (R (R Z4892 u12 12) u76 76) u114 114),Z868,Z868⟩,⟨(R u65 Z1695 65),(R Z5399 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u36 Z2678 36),Z6268,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z268,(R (R Z4038 u12 12) u76 76),Z268,Z268⟩,⟨Z1008,(R Z5017 u117 117),Z1008,Z1008⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5562 u109 109) u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z6580 u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4543,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R Z5149 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩,⟨⟨Z679,(R (R Z4792 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 Z1347 28),(R (R Z5286 u109 109) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2403,Z6016,Z2403,Z2403⟩,⟨Z3589,Z7149,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7621,(R u1 Z36 1)⟩,⟨Z911,(R Z4924 u32 32),Z911,Z911⟩,⟨Z1743,(R (R Z5435 u32 32) u109 109),Z1743,Z1743⟩,⟨Z2738,Z6336,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z4168 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,(R Z5045 u114 114),Z1047,Z1047⟩,⟨Z1977,(R Z5608 u32 32),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6644,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4724,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1220,(R Z5195 u32 32),Z1220,Z1220⟩,⟨Z2222,(R Z5811 u117 117),Z2222,Z2222⟩,⟨Z3417,(R Z6892 u95 95),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4813 u12 12) u32 32) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1409 28),Z5318,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6060,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R Z7701 u95 95),(R u65 Z69 65)⟩,⟨(R u115 Z950 115),Z4950,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u36 Z1821 36),Z5478,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6416 u95 95),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4274,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1087,(R Z5075 u32 32),Z1087,Z1087⟩,⟨(R u71 Z2023 71),(R (R Z5630 u32 32) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6725,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4753 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1245 57),Z5220,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,(R Z5847 u117 117),Z2248,Z2248⟩,⟨Z3471,Z6940,Z3471,Z3471⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4836 u12 12) u32 32) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1490,(R Z5342 u32 32),Z1490,Z1490⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6120,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3710,(R Z7298 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4000 u12 12) u32 32) u76 76),Z7801,(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z981 28),Z4976,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1879,(R Z5510 u32 32),Z1879,Z1879⟩,⟨(R Z2926 u128 128),Z6480,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4358,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5108,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5739 u114 114) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6807,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4773 u12 12) u76 76),Z631,Z631⟩,⟨Z1288,Z5258,Z1288,Z1288⟩,⟨Z2306,Z5950,Z2306,Z2306⟩,⟨Z3527,Z7031,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4869 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u63 Z1569 63),Z5375,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u115 Z2649 115),Z6192,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7492 u95 95),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5382 u109 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2657 115),Z6224,(R u115 Z2657 115),(R u115 Z2657 115)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4016 u12 12) u76 76),Z7849,(R u7 (R u1 Z195 1) 7)⟩,⟨Z986,(R (R Z4983 u32 32) u109 109),Z986,Z986⟩,⟨Z1895,(R (R Z5515 u32 32) u114 114),Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6504,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4392 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5120 u32 32),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5757 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z6823,Z3321,Z3321⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1300 28),Z5268,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5972,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z7056,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,(R Z7579 u95 95),(R u65 Z25 65)⟩,⟨Z882,Z4905,Z882,Z882⟩,⟨(R u65 Z1704 65),(R Z5406 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2683 36),Z6288,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z294,Z4084,Z294,Z294⟩,⟨(R Z1018 u92 92),(R Z5029 u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u104 Z1953 104),(R Z5574 u114 114),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2963 121),(R Z6596 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4627 u109 109) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1203 u32 32),(R (R Z5168 u109 109) u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2187,(R Z5784 u117 117),Z2187,Z2187⟩,⟨Z3375,Z6873,Z3375,Z3375⟩⟩,⟨⟨Z693,(R (R Z4799 u12 12) u76 76),Z693,Z693⟩,⟨Z1381,(R Z5294 u117 117),Z1381,Z1381⟩,⟨(R u63 Z2415 63),Z6029,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3603,Z7175,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,Z7639,(R u1 Z41 1)⟩,⟨(R Z916 u114 114),(R Z4933 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5456 u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u126 Z2812 126),Z6356,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4200,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),Z5059,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5614 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6668,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z509,(R (R Z4737 u12 12) u76 76),Z509,Z509⟩,⟨Z1226,(R Z5204 u117 117),Z1226,Z1226⟩,⟨Z2236,(R Z5820 u109 109),Z2236,Z2236⟩,⟨Z3428,Z6898,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1450,Z5324,Z1450,Z1450⟩,⟨(R u104 Z2482 104),Z6086,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3656,Z7242,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3980 u12 12) u76 76),(R Z7774 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z4959,Z970,Z970⟩,⟨(R u36 Z1832 36),(R Z5485 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6438,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4303,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1102 u54 54),Z5081,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u104 Z2071 104),(R (R Z5640 u32 32) u114 114),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 Z3190 62),Z6753,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z605,(R (R Z4759 u12 12) u76 76),Z605,Z605⟩,⟨(R u57 Z1254 57),Z5232,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2259 36),(R Z5860 u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3498,Z6965,Z3498,Z3498⟩⟩,⟨⟨Z798,(R (R (R Z4855 u12 12) u76 76) u117 117),Z798,Z798⟩,⟨(R Z1499 u95 95),(R (R Z5348 u32 32) u117 117),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2581 u54 54),Z6146,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3719,Z7330,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7506,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5388,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u115 Z2661 115),Z6240,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4024 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z990 28),(R Z4988 u32 32),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1920 u117 117),(R Z5534 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),Z6520,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5138,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R (R Z5762 u109 109) u114 114),Z2151,Z2151⟩,⟨Z3326,(R Z6850 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z655,(R (R Z4784 u12 12) u76 76),Z655,Z655⟩,⟨Z1322,Z5274,Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z5984,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,(R Z7073 u95 95),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R Z7601 u95 95),(R u65 Z29 65)⟩,⟨Z891,(R Z4913 u109 109),Z891,Z891⟩,⟨Z1717,(R Z5418 u32 32),Z1717,Z1717⟩,⟨(R u115 Z2697 115),Z6304,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨Z298,(R Z4100 u114 114),Z298,Z298⟩,⟨(R Z1022 u92 92),(R Z5034 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z1961 104),(R Z5598 u32 32),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6616,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z476,(R Z4642 u109 109),Z476,Z476⟩,⟨(R Z1207 u32 32),Z5175,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,(R (R Z5792 u109 109) u117 117),Z2198,Z2198⟩,⟨Z3384,Z6884,Z3384,Z3384⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4804 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5301 u114 114),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2449 u109 109),Z6040,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3610,Z7202,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R Z7659 u95 95),(R u65 Z62 65)⟩,⟨Z938,(R Z4939 u32 32),Z938,Z938⟩,⟨(R Z1791 u51 51),(R Z5467 u114 114),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2825,Z6376,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4231 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5065 u109 109),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5619 u32 32) u114 114),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6700,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4744 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1231,Z5212,Z1231,Z1231⟩,⟨Z2240,(R (R Z5826 u109 109) u114 114),Z2240,Z2240⟩,⟨Z3445,Z6911,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1459,(R Z5332 u109 109),Z1459,Z1459⟩,⟨(R u104 Z2491 104),Z6100,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3668,(R Z7263 u95 95),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3988 u12 12) u76 76),(R Z7784 u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z4968,Z974,Z974⟩,⟨(R (R u36 Z1839 36) u40 40),Z5491,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u104 Z2910 104),Z6452,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u71 Z361 71),Z4307,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R Z5089 u32 32),Z1114,Z1114⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5650 u32 32),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u126 Z3207 126),Z6787,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,(R (R (R Z4764 u12 12) u76 76) u117 117),Z615,Z615⟩,⟨(R u121 Z1271 121),(R Z5238 u32 32),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,Z5890,Z2280,Z2280⟩,⟨Z3505,Z6988,Z3505,Z3505⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4860 u12 12) u76 76) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u62 Z1518 62),(R Z5365 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u115 Z2640 115),Z6168,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3737,(R Z7366 u95 95),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,Z7520,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4887 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R Z5394 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2665 115),Z6252,(R u115 Z2665 115),(R u115 Z2665 115)⟩⟩,⟨⟨Z247,(R (R (R Z4028 u12 12) u76 76) u114 114),Z247,Z247⟩,⟨Z1002,(R Z5013 u109 109),Z1002,Z1002⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6572 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4457 u32 32),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),Z5145,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2162 u46 46),(R Z5768 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3341,Z6859,Z3341,Z3341⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4789 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5281 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6004,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3581,Z7105,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7606,(R u65 Z33 65)⟩,⟨Z902,Z4921,Z902,Z902⟩,⟨(R u36 Z1726 36),(R Z5432 u32 32),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6324,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨(R u104 Z1966 104),(R (R Z5604 u32 32) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z486,(R Z4683 u114 114),Z486,Z486⟩,⟨Z1215,Z5190,Z1215,Z1215⟩,⟨Z2217,Z5800,Z2217,Z2217⟩,⟨Z3412,Z6888,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1396 28),Z5313,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6052,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3642,Z7215,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z7675,(R u65 Z66 65)⟩,⟨(R Z943 u51 51),(R Z4946 u114 114),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u115 Z1808 115),(R Z5473 u109 109),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u63 Z2833 63),Z6400,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4248,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1081,Z5071,Z1081,Z1081⟩,⟨(R u71 Z2019 71),(R (R (R Z5626 u32 32) u109 109) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u28 Z3091 28),Z6712,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z538,(R (R Z4749 u12 12) u76 76),Z538,Z538⟩,⟨Z1235,(R Z5216 u114 114),Z1235,Z1235⟩,⟨(R u36 Z2244 36),(R (R Z5839 u114 114) u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3458,Z6926,Z3458,Z3458⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R Z1470 u61 61),Z5337,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2503 u128 128),Z6112,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3677,Z7288,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z3996 u12 12) u76 76),(R Z7793 u95 95),(R u36 Z160 36)⟩,⟨(R u28 Z978 28),Z4972,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1874,(R Z5503 u117 117),Z1874,Z1874⟩,⟨Z2917,Z6469,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z365 71),(R Z4319 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),(R Z5102 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u63 Z3230 63),Z6803,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z623,(R (R Z4769 u12 12) u76 76),Z623,Z623⟩,⟨(R u121 Z1279 121),(R (R Z5243 u32 32) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5910,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3521,Z7014,Z3521,Z3521⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4865 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1565,Z5370,Z1565,Z1565⟩,⟨(R u115 Z2645 115),Z6182,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3758,Z7405,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,Z7562,(R u65 Z21 65)⟩,⟨Z875,(R (R (R Z4898 u12 12) u76 76) u117 117),Z875,Z875⟩,⟨(R u65 Z1698 65),Z5400,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2679,Z6270,Z2679,Z2679⟩⟩,⟨⟨Z269,(R (R Z4042 u12 12) u76 76),Z269,Z269⟩,⟨Z1009,Z5018,Z1009,Z1009⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5566 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6585 u95 95),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4548,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5151 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R (R Z5775 u114 114) u117 117),Z2180,Z2180⟩,⟨Z3355,Z6866,Z3355,Z3355⟩⟩,⟨⟨Z680,(R (R (R Z4793 u12 12) u76 76) u114 114),Z680,Z680⟩,⟨(R u28 Z1349 28),(R (R Z5288 u109 109) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2404 63),Z6020,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3591,Z7155,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7627,(R u1 Z37 1)⟩,⟨(R Z912 u114 114),Z4927,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1756,(R Z5436 u32 32),Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z6340,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4176 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,(R Z5051 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z5609 u32 32) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),Z6648,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4733 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1221,Z5198,Z1221,Z1221⟩,⟨Z2224,(R Z5812 u117 117),Z2224,Z2224⟩,⟨Z3418,Z6893,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4816 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z5319 u109 109),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6068 u95 95),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z7703 u95 95),(R u65 Z70 65)⟩,⟨(R u115 Z952 115),Z4952,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u36 Z1822 36),Z5479,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2878,Z6420,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R Z4282 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5077,Z1088,Z1088⟩,⟨(R u104 Z2058 104),(R (R Z5632 u32 32) u114 114),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6729,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4754 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1248 57),(R Z5222 u32 32),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2250 36),(R Z5848 u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3472,Z6951,Z3472,Z3472⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4849 u12 12) u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5343 u32 32),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6124,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3712,Z7301,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4008 u12 12) u76 76),Z7813,(R Z190 u100 100)⟩,⟨Z982,Z4977,Z982,Z982⟩,⟨Z1885,(R Z5511 u32 32),Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4364,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1129,(R Z5111 u117 117),Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R Z5741 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6809 u95 95),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z646,(R (R Z4774 u12 12) u76 76),Z646,Z646⟩,⟨(R u28 Z1289 28),Z5259,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3531,Z7037,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1574 u32 32),(R Z5376 u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u115 Z2651 115),(R Z6200 u95 95),(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3763,(R Z7455 u95 95),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,Z7495,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5383,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u115 Z2658 115),Z6228,(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7851,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),(R Z4984 u32 32),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1897,(R (R Z5517 u32 32) u117 117),Z1897,Z1897⟩,⟨(R (R u57 Z2948 57) u61 61),Z6508,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4405 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5121 u32 32) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z5758,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z6827,Z3322,Z3322⟩⟩,⟨⟨Z652,(R (R (R Z4780 u12 12) u76 76) u117 117),Z652,Z652⟩,⟨(R u28 Z1302 28),(R Z5269 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5976,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R Z7059 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7582,(R u65 Z26 65)⟩,⟨Z885,Z4907,Z885,Z885⟩,⟨Z1706,(R Z5412 u117 117),Z1706,Z1706⟩,⟨(R u36 Z2685 36),Z6292,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z295,Z4088,Z295,Z295⟩,⟨Z1019,(R (R Z5030 u109 109) u114 114),Z1019,Z1019⟩,⟨(R u104 Z1954 104),(R Z5575 u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2964 121),(R Z6600 u95 95),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4633 u109 109) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1204 u32 32),(R Z5170 u109 109),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2188,Z5786,Z2188,Z2188⟩,⟨Z3376,Z6878,Z3376,Z3376⟩⟩,⟨⟨Z696,(R (R (R Z4800 u12 12) u32 32) u76 76),Z696,Z696⟩,⟨Z1387,Z5295,Z1387,Z1387⟩,⟨Z2432,Z6030,Z2432,Z2432⟩,⟨Z3606,Z7182,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7654 u95 95),(R u1 Z43 1)⟩,⟨Z917,Z4934,Z917,Z917⟩,⟨(R (R Z1764 u100 100) u114 114),Z5457,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z2813 126),Z6357,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4201 u32 32),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1073 u117 117),(R Z5060 u32 32),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5615 u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),Z6672,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4738 u12 12) u32 32) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1228,Z5205,Z1228,Z1228⟩,⟨Z2237,(R Z5821 u109 109),Z2237,Z2237⟩,⟨Z3430,Z6899,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4823 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1453,Z5325,Z1453,Z1453⟩,⟨(R u104 Z2485 104),Z6092,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3658,(R Z7259 u95 95),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3982 u12 12) u76 76),(R Z7776 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z4962 u117 117),Z971,Z971⟩,⟨(R u36 Z1833 36),(R Z5486 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2905,Z6440,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z339 7),Z4304,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R Z5082 u114 114),Z1103,Z1103⟩,⟨(R u104 Z2072 104),(R (R Z5641 u32 32) u114 114),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6758,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z606,(R (R (R Z4760 u12 12) u76 76) u109 109),Z606,Z606⟩,⟨(R u121 Z1265 121),Z5233,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,(R Z5869 u117 117),Z2269,Z2269⟩,⟨Z3500,Z6969,Z3500,Z3500⟩⟩,⟨⟨Z800,(R (R Z4856 u12 12) u76 76),Z800,Z800⟩,⟨(R u62 Z1507 62),(R Z5349 u32 32),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2582 u54 54),Z6148,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3722,Z7337,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z7508,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5390 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2662 115),Z6244,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4025 u12 12) u76 76) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z997,(R Z4989 u32 32),Z997,Z997⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5538 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2952 121),Z6524,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4440 u32 32) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5140 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u46 46),(R (R Z5764 u109 109) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3331,(R Z6852 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z657,(R (R Z4785 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1336 u92 92) u94 94),Z5275,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),Z5988,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,Z7076,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R Z7602 u95 95),(R u65 Z30 65)⟩,⟨Z892,(R Z4915 u114 114),Z892,Z892⟩,⟨Z1720,(R Z5423 u109 109),Z1720,Z1720⟩,⟨(R u115 Z2699 115),Z6308,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨(R u7 Z302 7),Z4112,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5036 u114 114),Z1023,Z1023⟩,⟨(R u104 Z1962 104),(R Z5599 u32 32),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6620,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z483,(R Z4644 u109 109),Z483,Z483⟩,⟨Z1209,(R Z5180 u114 114),Z1209,Z1209⟩,⟨Z2204,(R Z5793 u109 109),Z2204,Z2204⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1391 u92 92),(R Z5307 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6044,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3611,(R Z7206 u95 95),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z7661,(R u65 Z63 65)⟩,⟨(R Z940 u51 51),Z4942,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1802,(R Z5469 u117 117),Z1802,Z1802⟩,⟨(R u63 Z2827 63),Z6380,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4239 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,Z5066,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5621 u32 32) u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3060 121),Z6704,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R (R (R Z4745 u12 12) u76 76) u114 114),Z519,Z519⟩,⟨Z1232,Z5213,Z1232,Z1232⟩,⟨Z2241,(R (R Z5832 u109 109) u117 117),Z2241,Z2241⟩,⟨Z3446,Z6919,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1461,Z5333,Z1461,Z1461⟩,⟨Z2493,Z6104,Z2493,Z2493⟩,⟨Z3671,(R Z7264 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3990 u12 12) u76 76),(R Z7785 u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),Z4969,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5492,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2911,(R Z6460 u95 95),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z362 71),Z4313,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1115,(R Z5094 u109 109),Z1115,Z1115⟩,⟨(R u104 Z2080 104),(R Z5711 u114 114),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6793,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z618,(R (R Z4765 u12 12) u76 76),Z618,Z618⟩,⟨(R u121 Z1274 121),(R (R Z5239 u32 32) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2289 u100 100),Z5894,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3506,(R Z7003 u95 95),Z3506,Z3506⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4861 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u62 Z1519 62),Z5366,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u115 Z2642 115),Z6172,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3738,Z7375,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,(R Z7533 u95 95),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5395 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6260 u95 95),Z2666,Z2666⟩⟩,⟨⟨Z259,(R (R (R Z4035 u12 12) u76 76) u117 117),Z259,Z259⟩,⟨Z1003,Z5014,Z1003,Z1003⟩,⟨Z1931,(R Z5551 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6576 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4531 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5146,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R Z5770 u117 117),Z2166,Z2166⟩,⟨Z3351,Z6861,Z3351,Z3351⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4790 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1341,Z5283,Z1341,Z1341⟩,⟨Z2401,Z6005,Z2401,Z2401⟩,⟨Z3583,Z7112,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7610,(R u65 Z34 65)⟩,⟨Z904,Z4922,Z904,Z904⟩,⟨Z1729,(R Z5433 u32 32),Z1729,Z1729⟩,⟨Z2731,Z6328,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),Z4130,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1044,(R (R Z5043 u114 114) u117 117),Z1044,Z1044⟩,⟨Z1969,(R Z5605 u32 32),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6632,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4711 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1217,Z5193,Z1217,Z1217⟩,⟨Z2219,(R (R Z5803 u114 114) u117 117),Z2219,Z2219⟩,⟨Z3413,Z6889,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4810 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1398 28),Z5316,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2454,Z6056,Z2454,Z2454⟩,⟨Z3644,Z7216,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z7683,(R u65 Z67 65)⟩,⟨(R u115 Z947 115),(R Z4948 u117 117),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R Z1813 u100 100),Z5474,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2839 63),Z6404,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4262 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5073,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),Z6713,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4751 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5218 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5840 u114 114),Z2245,Z2245⟩,⟨Z3469,Z6934,Z3469,Z3469⟩⟩,⟨⟨Z758,(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),Z758,Z758⟩,⟨(R Z1471 u61 61),Z5338,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2507,Z6114,Z2507,Z2507⟩,⟨Z3707,Z7294,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z3998 u12 12) u32 32) u76 76),(R Z7796 u95 95),(R Z162 u12 12)⟩,⟨(R u28 Z979 28),(R Z4973 u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1876,(R Z5504 u117 117),Z1876,Z1876⟩,⟨(R u104 Z2920 104),Z6470,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z366 71),Z4334,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),Z5105,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5719 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z3231 63),Z6804,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z625,(R (R Z4770 u12 12) u76 76),Z625,Z625⟩,⟨(R u121 Z1280 121),(R Z5244 u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5918 u95 95),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3522,Z7024,Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z4866 u12 12) u76 76),Z811,Z811⟩,⟨(R u63 Z1566 63),Z5371,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u115 Z2646 115),Z6184,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3759,Z7417,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R Z7569 u95 95),(R u65 Z22 65)⟩,⟨Z877,(R (R (R Z4899 u12 12) u76 76) u117 117),Z877,Z877⟩,⟨(R u65 Z1700 65),Z5401,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2680 36),Z6272,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z270,(R (R Z4044 u12 12) u76 76),Z270,Z270⟩,⟨Z1012,Z5019,Z1012,Z1012⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5568 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z6586 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4584,Z436,Z436⟩,⟨(R Z1177 u95 95),(R Z5157 u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2183,(R Z5776 u114 114),Z2183,Z2183⟩,⟨Z3357,Z6867,Z3357,Z3357⟩⟩,⟨⟨Z683,(R (R (R Z4795 u12 12) u76 76) u117 117),Z683,Z683⟩,⟨Z1352,(R Z5289 u109 109),Z1352,Z1352⟩,⟨(R u63 Z2407 63),Z6021,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3594,Z7167,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,Z7628,(R u1 Z38 1)⟩,⟨(R Z913 u114 114),(R Z4929 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5437 u32 32) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6344,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4189,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,(R Z5052 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z5610 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6652,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z491,(R (R Z4734 u12 12) u76 76),Z491,Z491⟩,⟨Z1222,(R Z5200 u109 109),Z1222,Z1222⟩,⟨Z2228,Z5814,Z2228,Z2228⟩,⟨Z3422,Z6894,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4817 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z5320,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6072,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3651,Z7225,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3974 u12 12) u76 76),Z7728,(R u65 Z71 65)⟩,⟨(R u115 Z956 115),(R Z4953 u32 32),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u36 Z1826 36),(R Z5481 u109 109),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2885,Z6424,Z2885,Z2885⟩⟩,⟨⟨Z334,(R Z4291 u114 114),Z334,Z334⟩,⟨Z1093,Z5078,Z1093,Z1093⟩,⟨(R u104 Z2059 104),(R (R Z5634 u32 32) u117 117),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3121 u92 92),Z6742,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z545,(R (R (R Z4755 u12 12) u32 32) u76 76),Z545,Z545⟩,⟨(R u57 Z1250 57),(R Z5227 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2253 36),Z5850,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3489,Z6953,Z3489,Z3489⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4850 u12 12) u76 76),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5344 u32 32) u109 109),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2563,Z6128,Z2563,Z2563⟩,⟨Z3713,Z7314,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4010 u12 12) u76 76),Z7815,(R (R Z191 u76 76) u100 100)⟩,⟨Z983,(R Z4980 u32 32),Z983,Z983⟩,⟨Z1888,(R Z5512 u32 32),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6488,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4369 u32 32),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1132 7),Z5112,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z5748 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3317,Z6812,Z3317,Z3317⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4775 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1290 28),Z5261,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2313,Z5960,Z2313,Z2313⟩,⟨Z3533,Z7047,Z3533,Z3533⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5378 u117 117),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u115 Z2652 115),Z6204,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3775,(R Z7457 u95 95),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z7498,(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5386 u117 117),Z1659,Z1659⟩,⟨(R u115 Z2659 115),Z6232,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z988 28),(R (R Z4985 u32 32) u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1898,(R Z5518 u32 32),Z1898,Z1898⟩,⟨(R u121 Z2949 121),Z6512,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4406 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1143 7),(R (R Z5123 u32 32) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩,⟨⟨Z653,(R (R Z4781 u12 12) u76 76),Z653,Z653⟩,⟨Z1305,(R Z5271 u114 114),Z1305,Z1305⟩,⟨(R Z2321 u61 61),Z5977,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3548,Z7062,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7586,(R u65 Z27 65)⟩,⟨Z887,Z4910,Z887,Z887⟩,⟨Z1712,(R Z5413 u117 117),Z1712,Z1712⟩,⟨(R u36 Z2686 36),Z6296,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z296,(R Z4092 u109 109),Z296,Z296⟩,⟨(R Z1020 u92 92),(R (R Z5032 u109 109) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1959,(R Z5582 u117 117),Z1959,Z1959⟩,⟨Z2965,Z6604,Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z4634 u109 109) u117 117),Z472,Z472⟩,⟨Z1205,(R Z5172 u114 114),Z1205,Z1205⟩,⟨Z2189,(R Z5789 u109 109),Z2189,Z2189⟩,⟨Z3378,Z6879,Z3378,Z3378⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4802 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5296,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2434,Z6032,Z2434,Z2434⟩,⟨Z3608,Z7185,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7656 u95 95),(R u1 Z44 1)⟩,⟨Z919,Z4937,Z919,Z919⟩,⟨Z1765,(R Z5460 u117 117),Z1765,Z1765⟩,⟨(R u126 Z2818 126),Z6360,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4211,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1074 u117 117),Z5063,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5617 u32 32) u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z3048 121),Z6694,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4741 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1229,Z5206,Z1229,Z1229⟩,⟨Z2238,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2238,Z2238⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4824 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1455,(R Z5327 u32 32),Z1455,Z1455⟩,⟨Z2487,Z6093,Z2487,Z2487⟩,⟨Z3663,(R Z7261 u95 95),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3984 u12 12) u76 76),(R Z7778 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z4963,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1834 36),(R Z5488 u114 114),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u104 Z2907 104),Z6444,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4305,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5085,Z1105,Z1105⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z5647 u32 32) u117 117),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u126 Z3197 126),Z6761,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,(R (R Z4761 u12 12) u76 76),Z609,Z609⟩,⟨(R u121 Z1268 121),(R Z5236 u32 32),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2271,Z5874,Z2271,Z2271⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩,⟨⟨Z804,(R (R Z4857 u12 12) u76 76),Z804,Z804⟩,⟨(R u62 Z1509 62),(R Z5350 u32 32),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2585 u54 54),Z6154,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3733,Z7347,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7514,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),(R (R Z5391 u109 109) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u115 Z2663 115),Z6245,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z999,(R Z5008 u117 117),Z999,Z999⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5545 u114 114),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6528,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4453 u32 32) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5141,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u46 46),(R Z5765 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,(R Z6854 u95 95),Z3335,Z3335⟩⟩,⟨⟨Z658,(R (R (R Z4786 u12 12) u32 32) u76 76),Z658,Z658⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5277 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),(R Z5996 u95 95),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3568,Z7089,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7603 u95 95),(R u65 Z31 65)⟩,⟨Z895,(R Z4917 u117 117),Z895,Z895⟩,⟨(R u36 Z1723 36),(R Z5427 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u115 Z2701 115),(R Z6316 u95 95),(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1025,(R Z5038 u117 117),Z1025,Z1025⟩,⟨(R u104 Z1963 104),(R (R Z5600 u32 32) u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6622,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,Z4668,Z484,Z484⟩,⟨Z1210,(R Z5181 u114 114),Z1210,Z1210⟩,⟨Z2207,(R Z5794 u109 109),Z2207,Z2207⟩,⟨Z3386,Z6886,Z3386,Z3386⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4806 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5308 u117 117),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6045,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3613,Z7209,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z7667,(R u65 Z64 65)⟩,⟨(R Z941 u51 51),(R Z4944 u109 109),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u115 Z1803 115),Z5470,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2828,Z6392,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),(R Z4240 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1078,(R Z5067 u114 114),Z1078,Z1078⟩,⟨(R u71 Z2016 71),(R Z5622 u32 32),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨Z531,(R (R (R Z4747 u12 12) u76 76) u117 117),Z531,Z531⟩,⟨Z1233,(R Z5214 u109 109),Z1233,Z1233⟩,⟨Z2242,(R (R Z5833 u109 109) u117 117),Z2242,Z2242⟩,⟨Z3447,Z6920,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1464,(R Z5334 u114 114),Z1464,Z1464⟩,⟨(R u104 Z2495 104),Z6106,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3672,Z7270,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3992 u12 12) u76 76),(R Z7791 u95 95),Z141⟩,⟨Z976,Z4970,Z976,Z976⟩,⟨Z1871,(R (R Z5495 u114 114) u117 117),Z1871,Z1871⟩,⟨(R u104 Z2914 104),Z6464,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z363 71),Z4316,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,Z5095,Z1118,Z1118⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5715,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3228 63),Z6798,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z620,(R (R Z4766 u12 12) u76 76),Z620,Z620⟩,⟨(R u121 Z1276 121),(R Z5240 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5898,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3517,(R Z7005 u95 95),Z3517,Z3517⟩⟩,⟨⟨Z808,(R (R (R Z4862 u12 12) u76 76) u114 114),Z808,Z808⟩,⟨(R u62 Z1520 62),(R Z5367 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u115 Z2643 115),Z6176,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3739,Z7386,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7544,(R u65 Z19 65)⟩,⟨Z864,(R (R (R Z4891 u12 12) u76 76) u114 114),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5397 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2677,Z6264,Z2677,Z2677⟩⟩,⟨⟨Z267,(R (R (R Z4036 u12 12) u76 76) u117 117),Z267,Z267⟩,⟨Z1006,(R Z5015 u114 114),Z1006,Z1006⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5559 u109 109),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6578 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4539 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5148,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z5771,Z2175,Z2175⟩,⟨Z3352,Z6863,Z3352,Z3352⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4791 u12 12) u76 76) u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1346 28),(R Z5285 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2402,Z6008,Z2402,Z2402⟩,⟨Z3585,(R Z7139 u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7620,Z35⟩,⟨Z907,Z4923,Z907,Z907⟩,⟨Z1732,(R Z5434 u32 32),Z1732,Z1732⟩,⟨Z2735,Z6334,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),Z4134,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,(R Z5044 u114 114),Z1046,Z1046⟩,⟨Z1975,(R Z5606 u32 32),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6640,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4716 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1219,Z5194,Z1219,Z1219⟩,⟨Z2220,(R Z5804 u114 114),Z2220,Z2220⟩,⟨Z3415,Z6890,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4811 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1403 28),Z5317,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2461,Z6057,Z2461,Z2461⟩,⟨Z3645,Z7221,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R Z7699 u95 95),(R u65 Z68 65)⟩,⟨Z948,Z4949,Z948,Z948⟩,⟨(R u36 Z1820 36),(R Z5475 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2840 63),Z6408,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4271,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1084,Z5074,Z1084,Z1084⟩,⟨(R u71 Z2022 71),(R (R Z5629 u32 32) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u128 128),Z6723,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4752 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1242 57),Z5219,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2247 36),(R Z5841 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3470,(R Z6937 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R (R Z4835 u12 12) u32 32) u76 76),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R Z1472 u61 61),(R Z5341 u32 32),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 Z2512 57),Z6116,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z7295,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z3999 u12 12) u32 32) u76 76),Z7799,(R Z188 u76 76)⟩,⟨Z980,(R Z4975 u117 117),Z980,Z980⟩,⟨Z1877,Z5506,Z1877,Z1877⟩,⟨(R u104 Z2923 104),Z6472,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4340 u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1127 u94 94),(R Z5107 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5730 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6806,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,(R (R (R Z4771 u12 12) u32 32) u76 76),Z628,Z628⟩,⟨Z1282,(R Z5245 u32 32),Z1282,Z1282⟩,⟨(R (R Z2294 u76 76) u100 100),Z5942,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3524,Z7026,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u63 Z1568 63),(R Z5374 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u115 Z2648 115),Z6188,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3760,Z7421,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7572,(R u65 Z23 65)⟩,⟨Z879,(R (R Z4901 u12 12) u76 76),Z879,Z879⟩,⟨(R u65 Z1701 65),(R (R Z5404 u114 114) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z6280,Z2681,Z2681⟩⟩,⟨⟨Z292,Z4052,Z292,Z292⟩,⟨Z1015,(R Z5025 u117 117),Z1015,Z1015⟩,⟨(R u104 Z1951 104),Z5569,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),(R Z6588 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4592 u109 109),Z440,Z440⟩,⟨Z1182,Z5162,Z1182,Z1182⟩,⟨Z2185,(R Z5777 u114 114),Z2185,Z2185⟩,⟨Z3372,Z6871,Z3372,Z3372⟩⟩,⟨⟨Z689,(R (R Z4796 u12 12) u76 76),Z689,Z689⟩,⟨Z1353,(R Z5290 u109 109),Z1353,Z1353⟩,⟨(R u63 Z2409 63),Z6024,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3595,Z7173,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7632,(R u1 Z39 1)⟩,⟨(R Z914 u114 114),Z4930,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1760 u100 100),(R (R Z5439 u32 32) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6348,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4191,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,Z5054,Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R Z5611 u32 32) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6660,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4735 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1223,Z5201,Z1223,Z1223⟩,⟨Z2230,(R (R Z5817 u109 109) u114 114),Z2230,Z2230⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4819 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,(R Z5321 u114 114),Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u64 64),Z6076,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3653,Z7226,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3976 u12 12) u76 76),(R Z7770 u95 95),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z961 115),Z4956,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u36 Z1827 36),(R (R Z5482 u109 109) u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6426,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4292 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1098 u54 54),Z5079,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u104 Z2064 104),(R Z5636 u32 32),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6745,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4757 u12 12) u76 76),Z599,Z599⟩,⟨(R u57 Z1251 57),(R Z5229 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2254,(R (R Z5857 u114 114) u117 117),Z2254,Z2254⟩,⟨Z3491,Z6955,Z3491,Z3491⟩⟩,⟨⟨Z787,(R (R Z4852 u12 12) u76 76),Z787,Z787⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5345 u32 32),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2570,(R Z6136 u95 95),Z2570,Z2570⟩,⟨Z3715,Z7326,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4012 u12 12) u76 76),Z7827,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z984 28),(R Z4981 u32 32),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1893,(R (R Z5513 u32 32) u109 109),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6492,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,(R Z4371 u32 32),Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z5117 u32 32),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5753 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z6816,Z3318,Z3318⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1291 28),(R Z5264 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5964,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z7050,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4873 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5379,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2655 115),Z6208,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3776,Z7483,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43912 ok43912)
