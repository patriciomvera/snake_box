import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 882782497342226444) (lf 90117)) (node (lf 1400875) (lf 1116976278525247512) (lf 8191327237512327004198) (lf 1400875)) (node (lf 129756332376204) (lf 1117015860944044090) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856897071) (lf 16845832224) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1417357) (lf 1116976278524854283) (lf 8191093040436098662420) (lf 1417357)) (node (lf 1369155863667154990) (lf 963864884029227052) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 47834326425623) (lf 1080981565829988424) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 1130517867491098672) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965458) (lf 105562176553024) (lf 972867685371379734) (lf 10256777044239291965458)) (node (lf 16711622837) (lf 981883680853655604) (lf 16711622837) (lf 16711622837)) (node (lf 6510338135) (lf 8486529217773582450784) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 693635708220506120) (lf 3195149) (lf 3195149))) (node (node (lf 3422855203) (lf 1117021358502264843) (lf 111063023042592) (lf 3422855203)) (node (lf 11953868501719538221060) (lf 8486466144289054965814) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 1130514566540247052) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 972868784883023880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138823) (lf 3408249) (lf 828759097855049740) (lf 1138823)) (node (lf 26941055131685) (lf 8486511163792654336024) (lf 7305793455477668479024) (lf 26941055131685)) (node (lf 14966989007) (lf 1053947873035092032) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317913600174) (lf 1130500274499485732) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1433759) (lf 1116987274648551468) (lf 7453277320681902964756) (lf 1433759)) (node (lf 3691421747) (lf 8486466138791496826924) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1008923970718318676) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130745) (lf 134706147819630) (lf 16712130745) (lf 16712130745))) (node (node (lf 14496768148) (lf 117656804573256) (lf 114361557975062) (lf 14496768148)) (node (lf 4362559519) (lf 8855419039062914973748) (lf 4362559519) (lf 4362559519)) (node (lf 1004422578034032798) (lf 134699569741832) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211543) (lf 90162369576968) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275619) (lf 810731499703140376) (lf 972891874627551264) (lf 55528894275619)) (node (lf 12027736550504854511682) (lf 8855464076158700388406) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 1071953475719790600) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 94567060045835) (lf 738671705165316116) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 819749695013699628) (lf 999906881764573252) (lf 6936768500368374268044)) (node (lf 12396716473473078771784) (lf 9150548936441364922432) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9445818464107209818288) (lf 1130500274633703462) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5570256915) (lf 100064618414134) (lf 7453376399873705295892) (lf 5570256915)) (node (lf 101716973740181) (lf 7084369478396991160372) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 1053967664244621396) (lf 66526963769417) (lf 66526963769417)) (node (lf 1941693) (lf 1103500669249847366) (lf 1941693) (lf 1941693))) (node (node (lf 10403094669) (lf 981902375571374166) (lf 999913472794427414) (lf 10403094669)) (node (lf 106115557171377) (lf 1035927976698921014) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958062288) (lf 138000520839176) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326241) (lf 101165404733448) (lf 3326241) (lf 3326241))) (node (node (lf 11611185285) (lf 8264961083723387158552) (lf 972878685588357156) (lf 11611185285)) (node (lf 48933166948361) (lf 1080969471201902650) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 16845832214) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342673) (lf 972886377069330440) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 83566776221707) (lf 747678904554356756) (lf 106507)) (node (lf 909359) (lf 1026915279751823404) (lf 7969903274725300846660) (lf 909359)) (node (lf 14430134467) (lf 8634112159970596012096) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1130500274902138922) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 5637619723) (lf 972862187813158934) (lf 12147925139)) (node (lf 1107986675685277862) (lf 1035926877187293236) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6107521051) (lf 8634112172065223917654) (lf 6107521051) (lf 6107521051)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 972867685371379744) (lf 6375596059)) (node (lf 13356277955) (lf 1008906378532159542) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 134699569823756) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 792723697592205320) (lf 3440941) (lf 3440941))) (node (node (lf 1324114369164197927) (lf 1116976278525132824) (lf 882806693175001126) (lf 1324114369164197927)) (node (lf 15772246211) (lf 131948912214074) (lf 15772246211) (lf 15772246211)) (node (lf 16175177963) (lf 138001058578458) (lf 16175177963) (lf 16175177963)) (node (lf 3440993) (lf 7231790286609372577804) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 972854491231813644) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1026904284635758616) (lf 8191147095726255112234) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 1117018059967332410) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 138001997414432) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1216014783430770698) (lf 94567060160556) (lf 7231871355800711905300) (lf 1216014783430770698)) (node (lf 132504104607919) (lf 1053936877918814252) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511405016791359471638) (lf 1117012562409111624) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 1103512762401538096) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 963875882433953856) (lf 936839987327189014) (lf 48929945346069)) (node (lf 16711622809) (lf 1116991671688036404) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 8634112177562782056544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326221) (lf 765693303332175880) (lf 3326221) (lf 3326221))) (node (node (lf 6644097059) (lf 6715389545532692463640) (lf 130854232637472) (lf 6644097059)) (node (lf 125357547602052) (lf 8265123229802647207990) (lf 125357547602052) (lf 125357547602052)) (node (lf 56631493189671) (lf 1130534357749841932) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277119) (lf 882798990016725000) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3506553) (lf 882806691430170636) (lf 1597579)) (node (lf 1351106279510458404) (lf 8855464059666025971736) (lf 7453376415266868084784) (lf 1351106279510458404)) (node (lf 16040714443) (lf 981890277923520576) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 1103490771363348516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 864790088797028363) (lf 882806691967041556) (lf 11879456909)) (node (lf 12282405043) (lf 8412697176895033917484) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 1117010363385823316) (lf 53332287348809) (lf 53332287348809)) (node (lf 16711884985) (lf 1103496271069052996) (lf 16711884985) (lf 16711884985))) (node (node (lf 1269787) (lf 136348502523976) (lf 891820483057057814) (lf 1269787)) (node (lf 532527) (lf 8634085131775761973300) (lf 532527) (lf 532527)) (node (lf 53332690018337) (lf 16441851912) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 12348211208) (lf 3326231) (lf 3326231))) (node (node (lf 55528894275589) (lf 7896017195049270280216) (lf 6272640672762163413028) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 9150620988537844842550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175128805) (lf 1103500665894404116) (lf 16175128805) (lf 16175128805)) (node (lf 3424585) (lf 114361557975048) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221601413) (lf 119855827861515) (lf 101165002047508) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 8264961094718503436332) (lf 972886383511928902) (lf 8707709974640019669132)) (node (lf 15101206673) (lf 8634058116775067467840) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 1130511269750145062) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1008906381149601846) (lf 8781541973183208931348) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 8043600170231632674868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930391) (lf 1080990361923141716) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018097) (lf 1130534361642156102) (lf 17249018097) (lf 17249018097))) (node (node (lf 10335977612) (lf 1035945571099918422) (lf 101165404782618) (lf 10335977612)) (node (lf 140750441906360) (lf 864791188845625398) (lf 140750441906360) (lf 140750441906360)) (node (lf 1859683) (lf 134703462531080) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 91262015504392) (lf 3162407) (lf 3162407))) (node (node (lf 15369281669) (lf 8855256894083166552088) (lf 8191237164420267802660) (lf 15369281669)) (node (lf 12101460473106039095304) (lf 119852807815226) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630363545428901930) (lf 138002265882646) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3490133) (lf 999910174259494920) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155211) (lf 83567715745803) (lf 882786895388737556) (lf 1155211)) (node (lf 11745452199) (lf 1116987273641410604) (lf 8781623064364780814404) (lf 11745452199)) (node (lf 5704933445) (lf 9150639008433912496192) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056518695862450) (lf 1130514568553513002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 125351036928011) (lf 12348293142) (lf 810731505810817156)) (node (lf 12416639157) (lf 864790089333997620) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 8486511200076538052698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 738667307118723080) (lf 3326211) (lf 3326211))) (node (node (lf 14966579355) (lf 1035953265466703883) (lf 891803990382395424) (lf 14966579355)) (node (lf 13624729795) (lf 1080963973643829302) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 137998104789004) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 909817289648668680) (lf 3211569) (lf 3211569))) (node (node (lf 15503646887) (lf 8043645190834743672856) (lf 972878685722574886) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 1026938369496236090) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 1130514567479771162) (lf 16175177957) (lf 16175177957)) (node (lf 3391845) (lf 8191020978444014092300) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 7969732107153134878732) (lf 548883)) (node (lf 129204227498147) (lf 1116976278525345816) (lf 972878685991010346) (lf 129204227498147)) (node (lf 5302214727) (lf 1080992560946430010) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 134704670638112) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 94567060275244) (lf 8191102047635353419796) (lf 1433745)) (node (lf 106114751766673) (lf 981879282807242796) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653084887) (lf 1080987063388209224) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 138001998348358) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 1035933474257109003) (lf 972870983906312214) (lf 18143619751945)) (node (lf 12953559221) (lf 1026919677798547508) (lf 12953559221) (lf 12953559221)) (node (lf 123710025162911) (lf 9150639026026098540640) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260687) (lf 891794094777597960) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 774702704428941336) (lf 972885277557686304) (lf 15235063971)) (node (lf 47834058006599) (lf 9150566945342316298294) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012121219142) (lf 1103472078591655956) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440961) (lf 1071950177184858120) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 972878683977744396) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 7084360466799689891884) (lf 7969903263730184568880) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1053947873035190336) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723467824) (lf 1103496268921569316) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1204243) (lf 981883680853491723) (lf 972878684514615316) (lf 1204243)) (node (lf 12282388627) (lf 8486511174787770613804) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 1080983764853276756) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105595) (lf 1103503967650562116) (lf 2105595) (lf 2105595))) (node (node (lf 10404368998033136959498) (lf 125351037141003) (lf 1071964470836232214) (lf 10404368998033136959498)) (node (lf 483375) (lf 9150666023434607001652) (lf 483375) (lf 483375)) (node (lf 6510223393) (lf 16844587016) (lf 6510223393) (lf 6510223393)) (node (lf 3244315) (lf 114354578178056) (lf 3244315) (lf 3244315))) (node (node (lf 10773348927598900822020) (lf 8486313005409049673752) (lf 828755800930730020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 105557948629050) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974503) (lf 16844587030) (lf 1974503) (lf 1974503)) (node (lf 3195211) (lf 891820483057057800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 882795696851353733) (lf 128651921014795) (lf 936830091722407956) (lf 882795696851353733)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 972888582535184458) (lf 3288719399)) (node (lf 5839167571) (lf 8486511185782886891584) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 1103496269055787046) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029715) (lf 1080963975187660854) (lf 7969930269934786052116) (lf 29138736029715)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 136354476007638) (lf 1117024657037197396) (lf 136354476007638) (lf 136354476007638)) (node (lf 17248952513) (lf 1130522267282505802) (lf 17248952513) (lf 17248952513))) (node (node (lf 12617678988) (lf 1117010364392734806) (lf 936849887898239002) (lf 12617678988)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 6778806307) (lf 134704133701640) (lf 6778806307) (lf 6778806307)) (node (lf 3309863) (lf 108856349032456) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 83568521330712) (lf 7969930278730879074340) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 128649974579258) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962027) (lf 138003205521430) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424599) (lf 1071975465952673800) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 1008889888475185176) (lf 972858889278324756) (lf 1155085)) (node (lf 1450033) (lf 8043645201829859950636) (lf 8781623065464292442182) (lf 1450033)) (node (lf 5973385237) (lf 125351037141064) (lf 5973385237) (lf 5973385237)) (node (lf 2023543) (lf 1130534359763107882) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 128649974464523) (lf 114354578259990) (lf 47830836387863)) (node (lf 136902151184567) (lf 8265006135112823734324) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020317460381850) (lf 8634103167064992415834) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3383707) (lf 101164465094664) (lf 3383707) (lf 3383707))) (node (node (lf 1297071879269629976) (lf 1117018060974129252) (lf 891806189405683744) (lf 1297071879269629976)) (node (lf 15235375299) (lf 1008906378532257846) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 1130494775330652172) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375413) (lf 1071946878649925640) (lf 3375413) (lf 3375413))) (node (node (lf 12416589991) (lf 8633941001194523066392) (lf 7674728331454972461094) (lf 12416589991)) (node (lf 13624713357) (lf 1035947767908483130) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 1130534358689366042) (lf 15906676909) (lf 15906676909)) (node (lf 3539301) (lf 747674506507763724) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 7453232280287582666764) (lf 1138821)) (node (lf 1053937981860438154) (lf 8855401009271242670104) (lf 891813893100847152) (lf 1053937981860438154)) (node (lf 7449731143) (lf 963875879145504832) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 1103473179177041956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695883) (lf 1008900883591462956) (lf 7231889370199221420052) (lf 1695883)) (node (lf 16174817457) (lf 1053936877918912556) (lf 16174817457) (lf 16174817457)) (node (lf 1108004270019068102) (lf 1053968763756265544) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 25233924214) (lf 138002669437008) (lf 25233924214) (lf 25233924214))) (node (node (lf 10330573015638421454868) (lf 1080969471201902603) (lf 972874282441244694) (lf 10330573015638421454868)) (node (lf 1548469) (lf 1116991671688134708) (lf 1548469) (lf 1548469)) (node (lf 8265145767599913156766) (lf 8855491123045232099428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195157) (lf 999880487445102600) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 8486276976612030644248) (lf 936857579513495584) (lf 8338730055520019054755)) (node (lf 12027664488512367419458) (lf 8855446061760190873654) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16040911075) (lf 1103478675661520916) (lf 16040911075) (lf 16040911075)) (node (lf 3195205) (lf 909823886718533640) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 7969885229540465754124) (lf 4630585349)) (node (lf 103915460059277) (lf 8412526040109193527340) (lf 891820490707484740) (lf 103915460059277)) (node (lf 62128917192777) (lf 8412679173491640680512) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 1103512761596231716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 7674728321559367811092) (lf 1812127763)) (node (lf 169328347856932) (lf 8486529189186280128556) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287332377) (lf 1053965465221333076) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105581) (lf 1103492972668338246) (lf 2105581) (lf 2105581))) (node (node (lf 14698143899) (lf 128649974677515) (lf 999907975236206614) (lf 14698143899)) (node (lf 11732417493144888000542) (lf 963870381587251254) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 141302345490649) (lf 137999849668616) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178785) (lf 84664543035400) (lf 3178785) (lf 3178785))) (node (node (lf 99517413499043) (lf 7084369463003828371480) (lf 7969786163542802956324) (lf 99517413499043)) (node (lf 44535120453641) (lf 1008911876090232890) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 138000118136854) (lf 2040037) (lf 2040037)) (node (lf 3342667) (lf 999906875724562440) (lf 3342667) (lf 3342667)))) (node (node (node (lf 145137145552900) (lf 774702701744422923) (lf 828747003763834900) (lf 145137145552900)) (node (lf 385067) (lf 94563637608492) (lf 999917876880851032) (lf 385067)) (node (lf 6107619411) (lf 8486529200181396406336) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1103503965637296166) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 105562176487482) (lf 101165404733462) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 98961684119604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007576) (lf 8486511197877514797142) (lf 136354476007576) (lf 136354476007576)) (node (lf 3187075) (lf 1130525566220091472) (lf 3187075) (lf 3187075))) (node (node (lf 270367) (lf 1117012563415990362) (lf 101166075904032) (lf 270367)) (node (lf 6644342851) (lf 8855301946572114755638) (lf 6644342851) (lf 6644342851)) (node (lf 7181459491) (lf 134705073340424) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 122052099178504) (lf 3260715) (lf 3260715))) (node (node (lf 56628540203047) (lf 1026904284635545624) (lf 828755801064947750) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 123151745450042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234498218) (lf 1130493676758532122) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3244383) (lf 6124985642184786214924) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1187981) (lf 1053925882802143243) (lf 6493992585651732906004) (lf 1187981)) (node (lf 62126769446957) (lf 8633941012189639344172) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1008923970718318664) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1103490772168654896) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856673923090) (lf 131950724382778) (lf 765702099425329174) (lf 10256632915856673923090)) (node (lf 12953526453) (lf 8855301945472603127860) (lf 12953526453) (lf 12953526453)) (node (lf 191321466421332) (lf 8855473103149164445786) (lf 191321466421332) (lf 191321466421332)) (node (lf 3260681) (lf 936825693675814920) (lf 3260681) (lf 3260681))) (node (node (lf 1297089473536073752) (lf 1117019160485757030) (lf 936845484885409824) (lf 1297089473536073752)) (node (lf 55530236715075) (lf 1080963973643927606) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848296484) (lf 1103489670241091596) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522869) (lf 882796790993436680) (lf 3522869) (lf 3522869))) (node (node (lf 1450149) (lf 1008889885857742872) (lf 7969885243834116915238) (lf 1450149)) (node (lf 15906513037) (lf 1026943867054456890) (lf 15906513037) (lf 15906513037)) (node (lf 7584211051) (lf 138000118136864) (lf 7584211051) (lf 7584211051)) (node (lf 3457383) (lf 972854491231731724) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 891789696731185164) (lf 155653)) (node (lf 58827831877675) (lf 963853888913047576) (lf 8781623047872106397734) (lf 58827831877675)) (node (lf 129755929673868) (lf 1035953265466703930) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211023) (lf 134703328296992) (lf 7584211023) (lf 7584211023))) (node (node (lf 385055) (lf 810742499986800684) (lf 6272640663966070390804) (lf 385055)) (node (lf 11879702701) (lf 981879282807144492) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 1117010363385823304) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 1103500667773452336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 105557948629003) (lf 101166210138134) (lf 1253401)) (node (lf 12953526425) (lf 1008905279020531764) (lf 12953526425) (lf 12953526425)) (node (lf 6376087639) (lf 8634103170363527299168) (lf 6376087639) (lf 6376087639)) (node (lf 3244301) (lf 81366008102920) (lf 3244301) (lf 3244301))) (node (node (lf 6644080675) (lf 1117024658043895920) (lf 114361557975072) (lf 6644080675)) (node (lf 11953940565910645915652) (lf 8634040096878999814198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 1103496267310956556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 999890383049900040) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204359) (lf 3424633) (lf 7305703363693911605260) (lf 1204359)) (node (lf 26941055131661) (lf 8634085116382599184408) (lf 7674728336952530599984) (lf 26941055131661)) (node (lf 16040730831) (lf 1080969471201968192) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317645164718) (lf 134702523777060) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 7674638249566820237332) (lf 1695903)) (node (lf 3959857203) (lf 8855401020266358947884) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 1035945568885194836) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018073) (lf 138004682702958) (lf 17249018073) (lf 17249018073))) (node (node (lf 118759605084308) (lf 117653516124171) (lf 118759604551702) (lf 118759605084308)) (node (lf 532539) (lf 9150566944242804670516) (lf 532539) (lf 532539)) (node (lf 1843297) (lf 137998104625160) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 91262015422472) (lf 3227927) (lf 3227927))) (node (node (lf 29140078338053) (lf 7084360455804573614104) (lf 999913472794427424) (lf 29140078338053)) (node (lf 127008023044291) (lf 9150611981338590085174) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 1130514567077117972) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 107764488110088) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 105562176487435) (lf 747678904554274836) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 819749695819005996) (lf 1071964475802632260) (lf 8707709976289488486564)) (node (lf 15101206735) (lf 8265123235300205346880) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 134702523793446) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 100064618512438) (lf 7674737328758622568468) (lf 10403094675)) (node (lf 103916265447589) (lf 819754093060210740) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287234073) (lf 1080989262411497556) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058959936815292) (lf 1103503967784779846) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12684845205) (lf 1008923973335646294) (lf 999917870841004054) (lf 12684845205)) (node (lf 141300197695665) (lf 1053942375476838454) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668568) (lf 16443179016) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178789) (lf 882790193923571720) (lf 3178789) (lf 3178789))) (node (node (lf 15369347237) (lf 8412535036313332006936) (lf 1071957877390688292) (lf 15369347237)) (node (lf 48933703852041) (lf 1116998268757737530) (lf 48933703852041) (lf 48933703852041)) (node (lf 58830516477995) (lf 134703328296982) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375445) (lf 999907975236206600) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 864774700399067160) (lf 765693303332274196) (lf 221195)) (node (lf 11879702699) (lf 1035922479140782124) (lf 7969930296323065118788) (lf 11879702699)) (node (lf 14430134419) (lf 8855473088855513284672) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 138001058709546) (lf 1859795) (lf 1859795))) (node (node (lf 10268876933) (lf 117653516009483) (lf 90162369658902) (lf 10268876933)) (node (lf 135252279746726) (lf 1053941275965210676) (lf 135252279746726) (lf 135252279746726)) (node (lf 52232909905995) (lf 8855473100950141190230) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 666609712007053320) (lf 3260675) (lf 3260675))) (node (node (lf 253975) (lf 1035951066443415563) (lf 792724797103849504) (lf 253975)) (node (lf 13624713411) (lf 1026920777310076982) (lf 13624713411) (lf 13624713411)) (node (lf 15772475619) (lf 137998104707084) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 101166075904008) (lf 3457325) (lf 3457325))) (node (node (lf 10847144912193109418018) (lf 864774696171208728) (lf 891813892429758502) (lf 10847144912193109418018)) (node (lf 15772377291) (lf 136347495596090) (lf 15772377291) (lf 15772377291)) (node (lf 15906726117) (lf 1103489671180615706) (lf 15906726117) (lf 15906726117)) (node (lf 3490145) (lf 7305577262904345001996) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 1071933684510359564) (lf 286731)) (node (lf 90068884532267570048622602) (lf 1035911484024717336) (lf 882806693443436586) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1053968763756265530) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 138002265882656) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187979) (lf 94561892663307) (lf 7305658332095684329492) (lf 1187979)) (node (lf 12953460909) (lf 1080958476085690412) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215052822) (lf 1026943867054456904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768329) (lf 963875879145439243) (lf 972868784883023894) (lf 18143619768329)) (node (lf 9150449853405433594008) (lf 963869282075836468) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123710025195735) (lf 8855473106447699329120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 792714901499052040) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 774702702684110872) (lf 891820483057057824) (lf 11208532131)) (node (lf 1630279) (lf 8486484158687564480566) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 134700106694676) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309887) (lf 891806189405683720) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3539321) (lf 891813890684928012) (lf 1335443)) (node (lf 1351106279510458380) (lf 8634112137980363456536) (lf 7674737344151785357360) (lf 1351106279510458380)) (node (lf 14966972615) (lf 1008911876090396736) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713616) (lf 1130512369127571492) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940557) (lf 98965106786356) (lf 891813891221798932) (lf 14026940557)) (node (lf 12148170915) (lf 8855419034664868462636) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1026940568519524436) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 1130517868833275972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738740763) (lf 117656804573268) (lf 936856480001851414) (lf 50031738740763)) (node (lf 532511) (lf 8855446060660679245876) (lf 532511) (lf 532511)) (node (lf 53332689952801) (lf 16844505096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490073) (lf 107756703105032) (lf 3490073) (lf 3490073))) (node (node (lf 10773132750418740527108) (lf 8043591147639215128600) (lf 828753601907441700) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 8855491097756464660534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16711999717) (lf 1130525562193559572) (lf 16711999717) (lf 16711999717)) (node (lf 3457353) (lf 118759604551688) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 882786895388655636) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 8412535047308448284716) (lf 999907981276201030) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 8855419045659984740416) (lf 16174948497) (lf 16174948497)) (node (lf 1666396739890462770) (lf 1103490771497566246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 7674755343157132083220) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 8264961099116549947444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 1117019159478976596) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249018081) (lf 1103496271471706186) (lf 17249018081) (lf 17249018081))) (node (node (lf 12617728148) (lf 1035945568885194763) (lf 882790193923620890) (lf 12617728148)) (node (lf 140750441906352) (lf 864791189650931766) (lf 140750441906352) (lf 140750441906352)) (node (lf 6913040483) (lf 138001997414408) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 96760244731912) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 9150404799263056248856) (lf 7674737337554715590692) (lf 99517413499013)) (node (lf 12101460473106039078920) (lf 123151745351738) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630361895557480490) (lf 134704133701654) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539285) (lf 972891874627551240) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1269899) (lf 83571944095768) (lf 891794094777696276) (lf 1269899)) (node (lf 16040452267) (lf 864785691287486508) (lf 7969903275824812474438) (lf 16040452267)) (node (lf 5704933397) (lf 9150666030031676768320) (lf 5704933397) (lf 5704933397)) (node (lf 2040053) (lf 1130517867088445482) (lf 2040053) (lf 2040053))) (node (node (lf 30238247673875) (lf 126452897726522) (lf 107756703186966) (lf 30238247673875)) (node (lf 136901614297269) (lf 864790090139303988) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 8634085152666482901082) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 747674506507681800) (lf 3350935) (lf 3350935))) (node (node (lf 14899470490) (lf 1053967666190827620) (lf 936839987327189024) (lf 14899470490)) (node (lf 14161600707) (lf 1116992771199664182) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 1103472078054785036) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 936838887815544840) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 999900283486847014) (lf 8486322024707295297670)) (node (lf 14027415749) (lf 1035945568885194810) (lf 14027415749) (lf 14027415749)) (node (lf 1974509) (lf 1130517866014703642) (lf 1974509) (lf 1974509)) (node (lf 3424613) (lf 8781316788803793485836) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 6272640659568023879692) (lf 548899)) (node (lf 129204361715875) (lf 8265105198911463276568) (lf 1071957877793341482) (lf 129204361715875)) (node (lf 6375989323) (lf 1117021358502264890) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090831) (lf 138003205521440) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 94567060373548) (lf 8781397857995132813332) (lf 1695889)) (node (lf 132504104607917) (lf 1008900880974118956) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415303) (lf 1117015860944044104) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117028512710705334) (lf 134703731900490) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48930482233365) (lf 1053947874981527616) (lf 882802288551657494) (lf 48930482233365)) (node (lf 12953559213) (lf 1035926877187506228) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099727) (lf 9150666047623862812768) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293455) (lf 909808493555515400) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 7895981166252251250712) (lf 999906875724562464) (lf 11476983971)) (node (lf 56630151028807) (lf 8412724203990356328502) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 1103473178103300116) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473729) (lf 101166881308680) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3359103) (lf 999900281742016524) (lf 872488965)) (node (lf 97318390292621) (lf 810742495758942252) (lf 7969930285327948841008) (lf 97318390292621)) (node (lf 1712209) (lf 1080969471202066496) (lf 1712209) (lf 1712209)) (node (lf 17248952559) (lf 1103500666968145956) (lf 17248952559) (lf 17248952559))) (node (node (lf 1543675923) (lf 1008905281637974068) (lf 1071957876316946452) (lf 1543675923)) (node (lf 819754100241744018) (lf 8634085127377715462188) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882073) (lf 1117012562409111636) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056429) (lf 1130525565414785092) (lf 2056429) (lf 2056429))) (node (node (lf 10404369013426501148682) (lf 126452897726548) (lf 909835981346619414) (lf 10404369013426501148682)) (node (lf 483359) (lf 864791188308705334) (lf 483359) (lf 483359)) (node (lf 53332287299617) (lf 134701180551176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 118753161560072) (lf 3277083) (lf 3277083))) (node (node (lf 11611185315) (lf 8855247886883911794712) (lf 7305676355290286866468) (lf 11611185315)) (node (lf 48933166964805) (lf 105558753935418) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 134701180551190) (lf 2040039) (lf 2040039)) (node (lf 3244363) (lf 909834881834975240) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 131950455947275) (lf 972858889278242836) (lf 1368199)) (node (lf 401455) (lf 9150404810258172526636) (lf 972891881070067792) (lf 401455)) (node (lf 6107603027) (lf 8634085138372831739968) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1130517866820010022) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074131) (lf 1080963973643681803) (lf 8191291198819703324692) (lf 46730922074131)) (node (lf 30239992635415) (lf 9150404814656219037748) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687640) (lf 8486484176279750525014) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248821441) (lf 1130525565817438282) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 1035947770123173978) (lf 7969876230037792391194) (lf 1302559)) (node (lf 4765294659) (lf 8412580088802280210486) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 138002668584968) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 111055640723464) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 963853888912834584) (lf 8191291207615796346916) (lf 1368103)) (node (lf 12175256455500754599946) (lf 131948912115770) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411765419) (lf 138003608223766) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490135) (lf 666609712141336588) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1206988890263601156) (lf 1026904286984699928) (lf 999880487445200916) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 8191327257303536304202) (lf 35737416622125)) (node (lf 48933972254741) (lf 128649974677576) (lf 48933972254741) (lf 48933972254741)) (node (lf 991351) (lf 134702523875376) (lf 991351) (lf 991351))) (node (node (lf 47832447000599) (lf 128652189450298) (lf 118753161642006) (lf 47832447000599)) (node (lf 12416639129) (lf 8412580087702768582708) (lf 12416639129) (lf 12416639129)) (node (lf 794715) (lf 8855464095949909688410) (lf 794715) (lf 794715)) (node (lf 3178761) (lf 882782497342062600) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455674392) (lf 1117018059967332363) (lf 972870983906312224) (lf 1297089471455674392)) (node (lf 8338874188302428700867) (lf 1026920777310175286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 1130496974353940492) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391797) (lf 765703198936973320) (lf 3391797) (lf 3391797))) (node (node (lf 1450151) (lf 8855301930079440338968) (lf 7969876236634862157862) (lf 1450151)) (node (lf 15906463885) (lf 1053962166686400570) (lf 15906463885) (lf 15906463885)) (node (lf 1941677) (lf 134701180551200) (lf 1941677) (lf 1941677)) (node (lf 3359079) (lf 882782497342144524) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 7969741114352389636108) (lf 1204357)) (node (lf 1053936882281627786) (lf 9150548914451132366872) (lf 936849889374634032) (lf 1053936882281627786)) (node (lf 7449862223) (lf 1008911876090298432) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796814) (lf 1130494776941264932) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1302663) (lf 1026915282100977708) (lf 828759098391920660) (lf 1302663)) (node (lf 132504104607889) (lf 1080958476085788716) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568621101254) (lf 1080990361923141704) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 206716307161176) (lf 134704671424600) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573011789929414664) (lf 1116998269764829248) (lf 107764488110102) (lf 10330573011789929414664)) (node (lf 1548461) (lf 8486466143189543338036) (lf 1548461) (lf 1548461)) (node (lf 1008928926708973726) (lf 9150639029324633423974) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227925) (lf 1071938082556772360) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 8633850929201975492632) (lf 972886377069330464) (lf 1351717)) (node (lf 12027736546106405347394) (lf 9150593966940080570422) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16577847527) (lf 1130500273425743892) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 936845484885409800) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 7969903243938975268876) (lf 1409392645)) (node (lf 130303739125901) (lf 8855247897879028072492) (lf 909834889216999492) (lf 130303739125901)) (node (lf 1513262256791076936) (lf 8486466149786613104704) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16175177937) (lf 1130534359360454692) (lf 16175177937) (lf 16175177937))) (node (node (lf 3422740499) (lf 1116991671687872523) (lf 7969876226739257507860) (lf 3422740499)) (node (lf 169328347856916) (lf 8855464070661142249516) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426865737) (lf 1080987063388209236) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105533) (lf 1130514570432561222) (lf 2105533) (lf 2105533))) (node (node (lf 14698111123) (lf 131950455947348) (lf 936859778536783894) (lf 14698111123)) (node (lf 1581121) (lf 981884780365168694) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 134701583253512) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211553) (lf 738675003700232200) (lf 3211553) (lf 3211553))) (node (node (lf 125905692565667) (lf 819738699897421848) (lf 882806693040783396) (lf 125905692565667)) (node (lf 48933166964745) (lf 1026926274868150330) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040049) (lf 134701985955862) (lf 2040049) (lf 2040049)) (node (lf 3178833) (lf 1071964470836232200) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188989885655097348) (lf 810731504870522904) (lf 7674539170375017906196) (lf 1188989885655097348)) (node (lf 7449468971) (lf 963864884029112364) (lf 1071975470918910040) (lf 7449468971)) (node (lf 5839151171) (lf 8634103152771341254720) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 1130525563401519142) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 105557411708939) (lf 882790193923571734) (lf 46732801122309)) (node (lf 101167352135846) (lf 981883680853540916) (lf 101167352135846) (lf 101167352135846)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1130534362313244752) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 882795691481792544) (lf 6375612447)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 138003608223752) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 130849265942536) (lf 3309867) (lf 3309867))) (node (node (lf 1324087980348203042) (lf 1035911484024504344) (lf 828759099599880230) (lf 1324087980348203042)) (node (lf 14698537163) (lf 125351037141050) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234301610) (lf 1130494776270176282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277151) (lf 6272559594774731063308) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11611021453) (lf 1080947482513244184) (lf 828752501322055700) (lf 11611021453)) (node (lf 1369129474381430828) (lf 8855301941074556616748) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232775721031) (lf 1026938369496236104) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 1130512369932877872) (lf 974951) (lf 974951))) (node (node (lf 10256777031044749778962) (lf 136348502523962) (lf 882795691481792534) (lf 10256777031044749778962)) (node (lf 106115288703129) (lf 9150449850652492824628) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 8855491117547673960538) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 972854491231649800) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1117019159478976523) (lf 972874282441244704) (lf 1335331)) (node (lf 55531042021443) (lf 1116992771199762486) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676963) (lf 1103490769752735756) (lf 15906676963) (lf 15906676963)) (node (lf 3359031) (lf 891803990382395400) (lf 3359031) (lf 3359031))) (node (node (lf 1515685) (lf 1035911484024619032) (lf 8191246172719034187814) (lf 1515685)) (node (lf 15906414733) (lf 1035951066443415610) (lf 15906414733) (lf 15906414733)) (node (lf 62129856929871) (lf 134701985955872) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359083) (lf 1071933684510277644) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 909804095509102604) (lf 286725)) (node (lf 58827831894059) (lf 981868287690965016) (lf 828759099868315690) (lf 58827831894059)) (node (lf 129756332327052) (lf 1053967664244621370) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449960551) (lf 138001863180320) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 810742494416699403) (lf 6494001592850987663380) (lf 647199)) (node (lf 106114751783085) (lf 1008900880974020652) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 1053962166686400584) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1130522265537675312) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 105562176651328) (lf 882796790993436694) (lf 18143619768341)) (node (lf 16711688377) (lf 1035926877187407924) (lf 16711688377) (lf 16711688377)) (node (lf 6376054863) (lf 8855464099248444571744) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 738671705165299720) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 1117024657037197323) (lf 118759604551712) (lf 2886000675)) (node (lf 15369543875) (lf 8855401025763917086774) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1103500665357533196) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 1071947978161569800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7969786150348663422988) (lf 1335431)) (node (lf 24741897609229) (lf 9150593950447406153752) (lf 7969876242132420296752) (lf 24741897609229)) (node (lf 13893198023) (lf 1116998268757803072) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 1103489671851704356) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695919) (lf 98959939239947) (lf 7969786154746709934100) (lf 1695919)) (node (lf 3557187603) (lf 9150548925446248644652) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 1053959967663112276) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018041) (lf 1103490773510832196) (lf 17249018041) (lf 17249018041))) (node (node (lf 14497022105) (lf 119855827861576) (lf 122058139484182) (lf 14497022105)) (node (lf 4362526767) (lf 8412724202890844700724) (lf 4362526767) (lf 4362526767)) (node (lf 6510338129) (lf 134700106678280) (lf 6510338129) (lf 6510338129)) (node (lf 3277079) (lf 93461307113480) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 810731500642664472) (lf 999917870841004064) (lf 55528894341157)) (node (lf 127008023109831) (lf 8634112154473037873206) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1103496267847827476) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 108863999754248) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 9060384779) (lf 765693303332192276) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 7896026213243641315372) (lf 909835988728627270) (lf 8707655931444491223180)) (node (lf 16174948559) (lf 8412697187890150195264) (lf 16174948559) (lf 16174948559)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 100061195714571) (lf 7969885233938512265236) (lf 12013707411)) (node (lf 103916265447573) (lf 819754093865517108) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769369) (lf 1117018059967332436) (lf 66526963769369) (lf 66526963769369)) (node (lf 909407) (lf 1130525565549002822) (lf 909407) (lf 909407))) (node (node (lf 12684845197) (lf 1008923970718318603) (lf 1071975465952673814) (lf 12684845197)) (node (lf 106115490054320) (lf 1080963973643714614) (lf 106115490054320) (lf 106115490054320)) (node (lf 140752589668560) (lf 16845832200) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195173) (lf 909811792090447880) (lf 3195173) (lf 3195173))) (node (node (lf 12148056197) (lf 8486322012608304431128) (lf 7305793448880598712356) (lf 12148056197)) (node (lf 12101460473106039095364) (lf 5637734458) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545429098570) (lf 134703462531094) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391829) (lf 936859778536783880) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 864774695634010123) (lf 792714901499150356) (lf 352267)) (node (lf 11879702695) (lf 1053936877918699564) (lf 8191291225207982391364) (lf 11879702695)) (node (lf 14698569923) (lf 9150620994035402981440) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1130511270018580522) (lf 1859763) (lf 1859763))) (node (node (lf 12147957909) (lf 119852807700491) (lf 91262015504406) (lf 12147957909)) (node (lf 135252212596902) (lf 1080962874132086836) (lf 135252212596902) (lf 135252212596902)) (node (lf 52232909840411) (lf 9150621006130030886998) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 76967290437640) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 1080987064931844192) (lf 101166210138144) (lf 6375596055)) (node (lf 14161584323) (lf 1035927976699035702) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130488178260787212) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 882795691481792520) (lf 3522861) (lf 3522861))) (node (node (lf 12282290339) (lf 864774696976515096) (lf 909828290939273254) (lf 12282290339)) (node (lf 129207314800843) (lf 981902372551442490) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 1130511268944838682) (lf 1941739) (lf 1941739)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 6125057699778824273932) (lf 548875)) (node (lf 90068884532267569981440010) (lf 1053925882802634776) (lf 891813892698193962) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1080990361923141690) (lf 6376005711) (lf 6376005711)) (node (lf 7449927759) (lf 134704133701664) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187975) (lf 864785695515344940) (lf 7453232284685629177876) (lf 1187975)) (node (lf 11879686289) (lf 1116987273641525292) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1035951066443415624) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 134703329247300) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233367) (lf 1026926274868150283) (lf 882798990016725014) (lf 48930482233367)) (node (lf 3959775259) (lf 981883680853753908) (lf 3959775259) (lf 3959775259)) (node (lf 123710025195727) (lf 9150621011627589025888) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211535) (lf 101165002031112) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 7084324427007554584600) (lf 909834881834975264) (lf 11476967587)) (node (lf 47833655337027) (lf 8634058111277509328950) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 137998641578004) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 936842186350477320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3187075) (lf 909828289194442764) (lf 1597587)) (node (lf 1351104630041640972) (lf 8855491081263790243864) (lf 7969885249331675054128) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1026926274868314176) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713584) (lf 1103492970386636836) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14027202705) (lf 98965106884660) (lf 909828289731313684) (lf 14027202705)) (node (lf 12148170899) (lf 9150566939844758159404) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 1035947767908483156) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 1103500669115629636) (lf 2056427) (lf 2056427))) (node (node (lf 50031738707987) (lf 119855827861588) (lf 972885277557686294) (lf 50031738707987)) (node (lf 3959873583) (lf 9150593965840568942644) (lf 3959873583) (lf 3959873583)) (node (lf 6510288977) (lf 137999044263944) (lf 6510288977) (lf 6510288977)) (node (lf 3162395) (lf 108856348950536) (lf 3162395) (lf 3162395))) (node (node (lf 10773348927599370608674) (lf 8264952076524132401176) (lf 7305658340891777351716) (lf 10773348927599370608674)) (node (lf 1035945575865442438) (lf 9150639002936354357302) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892581) (lf 1130534358286712852) (lf 1892581) (lf 1892581)) (node (lf 3490121) (lf 122058139484168) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221666949) (lf 125353386082315) (lf 891794094777614356) (lf 13221666949)) (node (lf 1433647) (lf 8486322023603420708908) (lf 1071965575314260038) (lf 1433647)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023669) (lf 1130512369261789222) (lf 2023669) (lf 2023669))) (node (node (lf 945853788618653843) (lf 1035927978913873974) (lf 8191264177221939052564) (lf 945853788618653843)) (node (lf 9002857884217955877012) (lf 8412535051706494795828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043033) (lf 1080992560946430036) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249018049) (lf 1130517869235929162) (lf 17249018049) (lf 17249018049))) (node (node (lf 12617728140) (lf 1080981567373705302) (lf 828753601236353050) (lf 12617728140)) (node (lf 140750441873584) (lf 7896071254737473241142) (lf 140750441873584) (lf 140750441873584)) (node (lf 7181475939) (lf 134703730999304) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 12348293128) (lf 3227943) (lf 3227943))) (node (node (lf 125905692565637) (lf 864774695634288664) (lf 7969885242734605287460) (lf 125905692565637)) (node (lf 1663051) (lf 125351037042746) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 138002668584982) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359063) (lf 999913472794427400) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1400971) (lf 963853892201398296) (lf 909808493555613716) (lf 1400971)) (node (lf 16040452263) (lf 864785692092792876) (lf 7969930297422576746566) (lf 16040452263)) (node (lf 46734814781461) (lf 117653516222536) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 1130522265135022122) (lf 2007269) (lf 2007269))) (node (node (lf 47830433718291) (lf 126450682773515) (lf 108856349032470) (lf 47830433718291)) (node (lf 12953526455) (lf 7896071253637961613364) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 8855446081551400173658) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3482023) (lf 765688905285599240) (lf 3482023) (lf 3482023))) (node (node (lf 35736342749209) (lf 1080989263955099748) (lf 972868784883023904) (lf 35736342749209)) (node (lf 15235342531) (lf 963870381587464246) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 1130493675819008012) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260721) (lf 972867685371379720) (lf 3260721) (lf 3260721))) (node (node (lf 12416508069) (lf 8412580072309605793816) (lf 1071957877524906022) (lf 12416508069)) (node (lf 15906513099) (lf 1008926169741606970) (lf 15906513099) (lf 15906513099)) (node (lf 16175177901) (lf 1130522264061280282) (lf 16175177901) (lf 16175177901)) (node (lf 3457381) (lf 76967961608204) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 9518817198302440800260) (lf 3539313) (lf 828753600296828940) (lf 9518817198302440800260)) (node (lf 783720904639398026) (lf 8412679151501408124952) (lf 7969876238833885413418) (lf 783720904639398026)) (node (lf 7449731147) (lf 1117024657037197370) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090799) (lf 138003608223776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 94563637493771) (lf 6494019607249497178132) (lf 1302667)) (node (lf 132503030833297) (lf 1026915279752036396) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917878962176198) (lf 1080989262411497544) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2039929) (lf 138002266783818) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 1053947873035026443) (lf 891809487940616214) (lf 48929945329673)) (node (lf 1581245) (lf 1053941275965423668) (lf 1581245) (lf 1581245)) (node (lf 122610245099679) (lf 8634112179761805312100) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326223) (lf 936830091722391560) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 8264916047727113371672) (lf 1071964470836232224) (lf 12013887651)) (node (lf 56630687899719) (lf 8486511180285328752694) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238163494748198) (lf 1130494775867523092) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522881) (lf 882802288551657480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 7969876222341210996748) (lf 1409359877)) (node (lf 103915460059301) (lf 810742496564248620) (lf 8191327243009885143088) (lf 103915460059301)) (node (lf 53331750412361) (lf 1116998268757901376) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194321) (lf 1103503965503078436) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812111379) (lf 1026919677798285323) (lf 7305793440084505690132) (lf 1812111379)) (node (lf 1482805) (lf 8855446056262632734764) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1026943867054456916) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056381) (lf 1103512763743715396) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 126450682986507) (lf 936857579513495574) (lf 85232590957989897410068490)) (node (lf 450607) (lf 100060390441014) (lf 450607) (lf 450607)) (node (lf 12986944728738332016672) (lf 137999715434504) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293467) (lf 122052099096584) (lf 3293467) (lf 3293467))) (node (node (lf 12148056227) (lf 9150395792063801491480) (lf 828759099465662500) (lf 12148056227)) (node (lf 40136939708425) (lf 963875879145439290) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712081637) (lf 137999715434518) (lf 16712081637) (lf 16712081637)) (node (lf 3260747) (lf 936856480001851400) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1630343) (lf 136348502523915) (lf 999880487445118996) (lf 1630343)) (node (lf 7449485359) (lf 864785690750566444) (lf 999913478834339920) (lf 7449485359)) (node (lf 5704933443) (lf 8855446067257749012544) (lf 5704933443) (lf 5704933443)) (node (lf 2056439) (lf 1103500667102363686) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 1116992771199516683) (lf 8191327227616722354196) (lf 46732801122323)) (node (lf 3691307031) (lf 864790088797077556) (lf 3691307031) (lf 3691307031)) (node (lf 136354006220952) (lf 8855419057754612645974) (lf 136354006220952) (lf 136354006220952)) (node (lf 1157561459784024256) (lf 1130534361910591562) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2214846491) (lf 1035947767908483083) (lf 7969885237237047148570) (lf 2214846491)) (node (lf 5033730115) (lf 8486367065097252634678) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 134704670638088) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 114354578259976) (lf 3195179) (lf 3195179))) (node (node (lf 30239724199971) (lf 981868287690752024) (lf 8191327236412815376420) (lf 30239724199971)) (node (lf 12175328513094792527882) (lf 136347495497786) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 138004682096662) (lf 129207851638955) (lf 129207851638955)) (node (lf 3195229) (lf 666609712812425228) (lf 3195229) (lf 3195229)))) (node (node (node (lf 147335430619140) (lf 1026904284635267083) (lf 1071938082556870676) (lf 147335430619140)) (node (lf 62125695688749) (lf 8412580083304722071596) (lf 8191327260602071187536) (lf 62125695688749)) (node (lf 5704818709) (lf 131948912214088) (lf 5704818709) (lf 5704818709)) (node (lf 8121147495) (lf 138001058758704) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 131950455947322) (lf 122052099178518) (lf 47832446984211)) (node (lf 16711622839) (lf 8486367063997741006900) (lf 16711622839) (lf 16711622839)) (node (lf 745557) (lf 9150612001129799385178) (lf 745557) (lf 745557)) (node (lf 3211529) (lf 891789696731021320) (lf 3211529) (lf 3211529))) (node (node (lf 1297089473536073758) (lf 1053968763756265483) (lf 882802288551657504) (lf 1297089473536073758)) (node (lf 1613893) (lf 1035927976699134006) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 1103478675124649996) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 792724797103849480) (lf 3424565) (lf 3424565))) (node (node (lf 1515687) (lf 83568521445400) (lf 8191237165519779430438) (lf 1515687)) (node (lf 15906513093) (lf 1080983764853276730) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 134701314785312) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 891789696731103244) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 8191102043237306908684) (lf 1335429)) (node (lf 1053937981793255562) (lf 8634058094784834912280) (lf 972878686393663536) (lf 1053937981793255562)) (node (lf 14027448523) (lf 1026926274868215872) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913796782) (lf 1130496975964553252) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433735) (lf 1035922479140667403) (lf 7231916391796985692180) (lf 1433735)) (node (lf 8855301943827497320592) (lf 1116987273641623596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951430) (lf 1080992560946430024) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25233924184) (lf 134705074077790) (lf 25233924184) (lf 25233924184))) (node (node (lf 119309428007061) (lf 1116998268757737483) (lf 108863999754262) (lf 119309428007061)) (node (lf 4362559543) (lf 8265123228703135580212) (lf 4362559543) (lf 4362559543)) (node (lf 1008928926708908190) (lf 9150666050922397696102) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277077) (lf 84664140349448) (lf 3277077) (lf 3277077))) (node (node (lf 29140078338083) (lf 8855211858086892765208) (lf 999907975236206624) (lf 29140078338083)) (node (lf 12027736550504451858498) (lf 8486529194683838267446) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 1103489670777962516) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 972874282441244680) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 8191327223218675843084) (lf 2483134469)) (node (lf 103915728511117) (lf 819749694074175532) (lf 936856486981271620) (lf 103915728511117)) (node (lf 1513271052884099144) (lf 8634040102376557953088) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17248952529) (lf 1130496976098770982) (lf 17248952529) (lf 17248952529))) (node (node (lf 5570224147) (lf 1116991672963498036) (lf 8191237155624174780436) (lf 5570224147)) (node (lf 1387137825643986964) (lf 8855473077860397006892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972287513) (lf 1117015860944044116) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007277) (lf 1103496271203270726) (lf 2007277) (lf 2007277))) (node (node (lf 120407194820755) (lf 136348502523988) (lf 972888576092618774) (lf 120407194820755)) (node (lf 4362477601) (lf 1008906378532044854) (lf 4362477601) (lf 4362477601)) (node (lf 141302345441489) (lf 138000118136840) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244321) (lf 747682203089190920) (lf 3244321) (lf 3244321))) (node (node (lf 125906229436579) (lf 819738700702728216) (lf 891813892295540772) (lf 125906229436579)) (node (lf 48933703852101) (lf 1035933474257109050) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549855972) (lf 138000520839190) (lf 136355549855972) (lf 136355549855972)) (node (lf 3244369) (lf 909835981346619400) (lf 3244369) (lf 3244369)))) (node (node (node (lf 145140366778372) (lf 819738704125280280) (lf 8191048004439824875540) (lf 145140366778372)) (node (lf 385063) (lf 981879282807029804) (lf 7674737355146901635140) (lf 385063)) (node (lf 5839151123) (lf 8855464081656258527296) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 1103512761730449446) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 9060286522) (lf 909811792090447894) (lf 10182981044251920580612)) (node (lf 1107986675685277862) (lf 1008905279020417076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6376087627) (lf 8486529212276024311894) (lf 6376087627) (lf 6376087627)) (node (lf 3219847) (lf 1103512765085892696) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 891802890870751264) (lf 2080595991)) (node (lf 5570617411) (lf 100061195862070) (lf 5570617411) (lf 5570617411)) (node (lf 15772459235) (lf 134706147213320) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 747687700647411720) (lf 3375405) (lf 3375405))) (node (node (lf 1324114368627269666) (lf 1053925882802421784) (lf 7305703377987562766374) (lf 1324114368627269666)) (node (lf 15772278987) (lf 126450682986554) (lf 15772278987) (lf 15772278987)) (node (lf 9224435015574619766954) (lf 1130496975293464602) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11610988677) (lf 1080947480969019403) (lf 7305649324896429572116) (lf 11610988677)) (node (lf 1369155862660497452) (lf 9150449846254446313516) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 52232775720983) (lf 1035945568885194824) (lf 52232775720983) (lf 52232775720983)) (node (lf 974935) (lf 1130514568956166192) (lf 974935) (lf 974935))) (node (node (lf 10256777044238889312274) (lf 136347495383051) (lf 891802890870751254) (lf 10256777044238889312274)) (node (lf 136902151184565) (lf 98961684234292) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 9150639022727563657306) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 999876089398525960) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 1080992562489983082) (lf 107764488110112) (lf 2617548835)) (node (lf 55531042054213) (lf 8265105215404137693238) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 1130512367516958732) (lf 15369789637) (lf 15369789637)) (node (lf 3359035) (lf 909818389160312840) (lf 3359035) (lf 3359035))) (node (node (lf 1515697) (lf 1053925882802536472) (lf 7969903258232626429990) (lf 1515697)) (node (lf 129756332376260) (lf 1053965465221333050) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856929839) (lf 138000520839200) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391851) (lf 738667307118886924) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 936825693675978764) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1008889885857841176) (lf 7305703380186586021930) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1080989262411497530) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 134703462531104) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 819749699241558060) (lf 828753600833699860) (lf 647215)) (node (lf 12953460911) (lf 1035922479140896812) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151174) (lf 1080983764853276744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 105558753935371) (lf 891803990382395414) (lf 13745439023113)) (node (lf 136902151184537) (lf 1080962874132201524) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376054815) (lf 9150612004428334268512) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 747678904554258440) (lf 3293453) (lf 3293453))) (node (node (lf 3422871587) (lf 6641602569237720039448) (lf 122058139484192) (lf 3422871587)) (node (lf 15369543813) (lf 9150548930943806783542) (lf 15369543813) (lf 15369543813)) (node (lf 61029808365639) (lf 1130525561656688652) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244351) (lf 792726996127137800) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 3473785) (lf 8191147079233580695564) (lf 1597575)) (node (lf 26941055082509) (lf 8634103130781108699160) (lf 8191237171017337569328) (lf 26941055082509)) (node (lf 14966972619) (lf 963875879145603136) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1130511269615927332) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 864790093561856052) (lf 8781442893991406600212) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 8265123224305089069100) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603545) (lf 1080981565829988436) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956054201) (lf 1130512371275055172) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118759605084308) (lf 123154362794056) (lf 130854232637462) (lf 118759605084308)) (node (lf 532535) (lf 8486511179185817124916) (lf 532535) (lf 532535)) (node (lf 53332690018385) (lf 137998641561608) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 96760244649992) (lf 3293463) (lf 3293463))) (node (node (lf 55528357404677) (lf 810731501447970840) (lf 1071975465952673824) (lf 55528357404677)) (node (lf 963883583311200390) (lf 8855473083357955145782) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 1130517865612050452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408201) (lf 111063023042568) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10000375941) (lf 117656804573195) (lf 792714901499068436) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 8043600165833586163756) (lf 936857586492899398) (lf 8707709976289488486540)) (node (lf 16175079633) (lf 8486484164185122619456) (lf 16175079633) (lf 16175079633)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 981884783385329718) (lf 8191246162823429537812) (lf 14161191059)) (node (lf 101716973625493) (lf 7896026217641687826484) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426767385) (lf 1053968763756265556) (lf 66526426767385) (lf 66526426767385)) (node (lf 210014640652382) (lf 1103512763877933126) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12684796045) (lf 1026938371845161046) (lf 747682203089240090) (lf 12684796045)) (node (lf 1153027620096901296) (lf 1116992771199549494) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589619408) (lf 134703328296968) (lf 140752589619408) (lf 140752589619408)) (node (lf 3227941) (lf 90162369658888) (lf 3227941) (lf 3227941))) (node (node (lf 15369412773) (lf 8633895965198249279512) (lf 7674728330355460833316) (lf 15369412773)) (node (lf 12101460469257547055112) (lf 117653516124218) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1630363545429098538) (lf 138001997414422) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473749) (lf 972888576092618760) (lf 3473749) (lf 3473749)))) (node (node (node (lf 614411) (lf 83571943997464) (lf 101165002129428) (lf 614411)) (node (lf 16040468655) (lf 1080958476085575724) (lf 8191327254005001420868) (lf 16040468655)) (node (lf 14698569875) (lf 8855491103254022799424) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1130512369530224682) (lf 1728691) (lf 1728691))) (node (node (lf 12147925125) (lf 119856096297018) (lf 96760244731926) (lf 12147925125)) (node (lf 106115288719541) (lf 1116991671687921716) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 76967961526280) (lf 3318163) (lf 3318163))) (node (node (lf 778271) (lf 1117015861950873696) (lf 882796790993436704) (lf 778271)) (node (lf 15235326147) (lf 1053942375476953142) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 134699569905676) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 891802890870751240) (lf 3178801) (lf 3178801))) (node (node (lf 12282355879) (lf 7896071238244798824472) (lf 936849888703545382) (lf 12282355879)) (node (lf 129207314768067) (lf 1008923970718318650) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 1130512368456482842) (lf 15906726061) (lf 15906726061)) (node (lf 3375461) (lf 7674512144379207122956) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 828752500785184780) (lf 286739)) (node (lf 129204361732267) (lf 1080947480969510936) (lf 936849888971980842) (lf 129204361732267)) (node (lf 7449747535) (lf 1117019159478976570) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 138002668584992) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 864785690750451723) (lf 7674593213570546450452) (lf 1302673)) (node (lf 16174686381) (lf 963864884029325356) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881991) (lf 1053965465221333064) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 134703463465030) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 1035933476472012864) (lf 936842186350477334) (lf 48929945346057)) (node (lf 1414162721943142426) (lf 1008905279020630068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195679) (lf 8855491120846208843872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244303) (lf 882786895388639240) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 774702703623634968) (lf 936856480001851424) (lf 12013838499)) (node (lf 56629748359235) (lf 8855419040162426601526) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 137998641659924) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408193) (lf 999892582073188360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3219847) (lf 936849886958714892) (lf 1597603)) (node (lf 1351106279510409228) (lf 810742494819418156) (lf 8191246178216592326704) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1035933474257272896) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 1130514568150859812) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 114361021636748) (lf 98961684070411) (lf 936849887495585812) (lf 114361021636748)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1053962166686400596) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056411) (lf 1130522266879852612) (lf 2056411) (lf 2056411))) (node (node (lf 10404224882845061103626) (lf 123154362794068) (lf 999906875724562454) (lf 10404224882845061103626)) (node (lf 483383) (lf 8855464075059188760628) (lf 483383) (lf 483383)) (node (lf 6510288929) (lf 16441933832) (lf 6510288929) (lf 6510288929)) (node (lf 3195163) (lf 111055640641544) (lf 3195163) (lf 3195163))) (node (node (lf 10773348923200854310916) (lf 8412526029114077249560) (lf 7969741127546529169444) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081639) (lf 137999044263958) (lf 16712081639) (lf 16712081639)) (node (lf 3162443) (lf 130854232637448) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 909808493555531796) (lf 13221798021)) (node (lf 3288719403) (lf 8633895976193365557292) (lf 936859785516154954) (lf 3288719403)) (node (lf 1728595) (lf 8412724209487914467392) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 1035927976698888203) (lf 8781559987581718446100) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8633895980591412068404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930329) (lf 1117021358502264916) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248952545) (lf 1103500669518282826) (lf 17248952545) (lf 17248952545))) (node (node (lf 103364428988556) (lf 1080981565829988363) (lf 891813891624452122) (lf 103364428988556)) (node (lf 1153027620096901296) (lf 8043645207327418089526) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778806339) (lf 138002265882632) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 107756703186952) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436549) (lf 83567716024344) (lf 8191246171619522560036) (lf 125906229436549)) (node (lf 58829979639883) (lf 126450682888250) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307900137643) (lf 134704670638102) (lf 130307900137643) (lf 130307900137643)) (node (lf 3408215) (lf 999917870841004040) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1663115) (lf 981868290710913048) (lf 936830091722489876) (lf 1663115)) (node (lf 1071953480082866342) (lf 7896071249239915102252) (lf 8191327255104513048646) (lf 1071953480082866342)) (node (lf 5973385285) (lf 123151745450056) (lf 5973385285) (lf 5973385285)) (node (lf 2007221) (lf 1130525563669954602) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 128651921014842) (lf 111055640723478) (lf 30238650343447)) (node (lf 106115288719513) (lf 8043645206227906461748) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331803290) (lf 9150593986731289870426) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 792710503452475400) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 1080989262411497483) (lf 1071947978161569824) (lf 53330676293657)) (node (lf 14161633475) (lf 981884780365381686) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1103473177566429196) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 999889283538255880) (lf 3309873) (lf 3309873))) (node (node (lf 1368229) (lf 8486367048604578218008) (lf 7305793449980110340134) (lf 1368229)) (node (lf 14027415693) (lf 1026940568519524410) (lf 14027415693) (lf 14027415693)) (node (lf 1941733) (lf 1130525562596212762) (lf 1941733) (lf 1941733)) (node (lf 3506533) (lf 738667307118805004) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 7305658327697637818380) (lf 1106053)) (node (lf 8633859947400709554314) (lf 8634040080386325397528) (lf 882806693846089776) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 105558754000960) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 138004682096672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433739) (lf 963864887317676076) (lf 828755799856988180) (lf 1433739)) (node (lf 12953460881) (lf 1035922479140995116) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568621101266) (lf 1117018059967332424) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 206716307161176) (lf 134704134553680) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 1080969472745799744) (lf 936845484885409814) (lf 48930482233353)) (node (lf 12685058221) (lf 1080962874132299828) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973774) (lf 8855473108646722584676) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178773) (lf 972858889278226440) (lf 3178773) (lf 3178773))) (node (node (lf 15235113123) (lf 8412490000317058220056) (lf 909835981346619424) (lf 15235113123)) (node (lf 56630687948871) (lf 8634085132875273601078) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012120989734) (lf 1130496974890811412) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3547567) (lf 891809487940616200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8191237151226128269324) (lf 2483101701)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 8781623053369664536624) (lf 95119232770189)) (node (lf 62127843434569) (lf 8043744292016778559552) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194289) (lf 1130525563267301412) (lf 16175194289) (lf 16175194289))) (node (node (lf 5570207763) (lf 1035926877187244043) (lf 7453367392674450538516) (lf 5570207763)) (node (lf 29140480991253) (lf 9150593961442522431532) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 1035951066443415636) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105589) (lf 1130534361507938372) (lf 2105589) (lf 2105589))) (node (node (lf 10671579283) (lf 128651921014868) (lf 972886377069330454) (lf 10671579283)) (node (lf 450591) (lf 100061195747382) (lf 450591) (lf 450591)) (node (lf 123710025179345) (lf 134701314785288) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 130849265860616) (lf 3326235) (lf 3326235))) (node (node (lf 15369281699) (lf 819738698957897752) (lf 7305703376888051138596) (lf 15369281699)) (node (lf 48933703852103) (lf 981890277923356730) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974501) (lf 137999849668630) (lf 1974501) (lf 1974501)) (node (lf 3293515) (lf 972885277557686280) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852209157) (lf 774702707851493400) (lf 1071938082556788756) (lf 40133852209157)) (node (lf 3154468903) (lf 94562832302124) (lf 1071971072872398928) (lf 3154468903)) (node (lf 5704933395) (lf 9150593972437638709312) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 1130522264866586662) (lf 2023651) (lf 2023651))) (node (node (lf 46730922074117) (lf 1116992772475125814) (lf 84664543035414) (lf 46730922074117)) (node (lf 65424633159703) (lf 98960878813236) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454570648) (lf 9150566962934502342742) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162371) (lf 1103500669920936016) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 1080983766396960858) (lf 747687700647411744) (lf 2214846487)) (node (lf 5570601027) (lf 8633941017687197483062) (lf 5570601027) (lf 5570601027)) (node (lf 7181459523) (lf 138003205521416) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 118753161641992) (lf 3244331) (lf 3244331))) (node (node (lf 56628540137507) (lf 1008889885857628184) (lf 8781623046772594769956) (lf 56628540137507)) (node (lf 12175328519692063694858) (lf 119852807913530) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9224444023324234498250) (lf 137999044313114) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3162463) (lf 6051198665889813790732) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1206988890263601156) (lf 1035911486239457304) (lf 6125057704176870785044) (lf 1206988890263601156)) (node (lf 62126769446959) (lf 8486367059599694495788) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544182333624451366932) (lf 136347495596104) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147479) (lf 1103489672657010736) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447049751) (lf 131948912001035) (lf 130849265942550) (lf 47832447049751)) (node (lf 136901614297241) (lf 8633941016587685855284) (lf 136901614297241) (lf 136901614297241)) (node (lf 794709) (lf 8634112174264247173210) (lf 794709) (lf 794709)) (node (lf 3227913) (lf 909804095508938760) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225560) (lf 1080990361923141643) (lf 891809487940616224) (lf 10625756967207516225560)) (node (lf 46734143692867) (lf 1053942375477051446) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 134702523580428) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 101166210138120) (lf 3473717) (lf 3473717))) (node (node (lf 12416589989) (lf 963853888912949272) (lf 7674737338654227218470) (lf 12416589989)) (node (lf 14027366541) (lf 1117012562409111610) (lf 14027366541) (lf 14027366541)) (node (lf 62129856929895) (lf 137999849668640) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424615) (lf 936825693675896844) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 828755799320117260) (lf 1597573)) (node (lf 1417261) (lf 8412724187497681911832) (lf 1071957878195994672) (lf 1417261)) (node (lf 14027448519) (lf 1035933474257174592) (lf 14027448519) (lf 14027448519)) (node (lf 8855513644349823500462) (lf 1103478676735262756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 1053936879865249836) (lf 7305703368091958116372) (lf 1695879)) (node (lf 1466419) (lf 8412679162496524402732) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1117024657037197384) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 138003608961118) (lf 16712130777) (lf 16712130777))) (node (node (lf 12349284500) (lf 9060384840) (lf 111063023042582) (lf 12349284500)) (node (lf 4362559535) (lf 8412697181293080428596) (lf 4362559535) (lf 4362559535)) (node (lf 1008928926440472734) (lf 9150666053121420951658) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162391) (lf 2147663880) (lf 3162391) (lf 3162391))) (node (node (lf 55528357404707) (lf 9150359763266782461976) (lf 936859778536783904) (lf 55528357404707)) (node (lf 12027736550504854519879) (lf 8634103147273783115830) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040911015) (lf 1103490770289606676) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 999895880608120840) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 83571943604235) (lf 81366008119316) (lf 4630618117)) (node (lf 103915460010125) (lf 7084369473998944649260) (lf 972885284000301124) (lf 103915460010125)) (node (lf 1513271053890756686) (lf 8855401031261475225664) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16174948529) (lf 1103478676869480486) (lf 16174948529) (lf 16174948529))) (node (node (lf 3422773267) (lf 864791188308672523) (lf 8781532965983954173972) (lf 3422773267)) (node (lf 169328347742228) (lf 819754092120686644) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426865689) (lf 1035953265466703956) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007229) (lf 1130517868967493702) (lf 2007229) (lf 2007229))) (node (node (lf 981871590588432522) (lf 136347495596043) (lf 972891874627551254) (lf 981871590588432522)) (node (lf 175926222913568) (lf 1026920777309962294) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564909264) (lf 134701985955848) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277089) (lf 792718200033984520) (lf 3277089) (lf 3277089))) (node (node (lf 12148121765) (lf 7896026202248525037592) (lf 936849888569327652) (lf 12148121765)) (node (lf 44535120437257) (lf 1053947873035026490) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 16443179030) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 936857579513495560) (lf 3260753) (lf 3260753)))) (node (node (node (lf 145140366901257) (lf 83571943882776) (lf 738671705165398036) (lf 145140366901257)) (node (lf 7449468967) (lf 1008900880973905964) (lf 7969885260326791331908) (lf 7449468967)) (node (lf 14698602707) (lf 9150611986836148224064) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1130534359494672422) (lf 2056403) (lf 2056403))) (node (node (lf 10268876947) (lf 4832313355) (lf 936833390257324054) (lf 10268876947)) (node (lf 135252279746738) (lf 1026919677798334516) (lf 135252279746738) (lf 135252279746738)) (node (lf 6376087579) (lf 8855464093750886432854) (lf 6376087579) (lf 6376087579)) (node (lf 3227907) (lf 1130534362850115672) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 1026943869403299936) (lf 936838887815544864) (lf 253979)) (node (lf 6644359235) (lf 981884780365283382) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 138004682096648) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 765702099425329160) (lf 3391789) (lf 3391789))) (node (node (lf 1324114369164140578) (lf 1080947480969297944) (lf 7969786164642314584102) (lf 1324114369164140578)) (node (lf 14698504387) (lf 128649974677562) (lf 14698504387) (lf 14698504387)) (node (lf 9224444022773874507946) (lf 1130500273828397082) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3342687) (lf 828743704692031500) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1155205) (lf 1116976279532273688) (lf 7674584206371291693076) (lf 1155205)) (node (lf 11216124835161333678124) (lf 94563637723180) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48934106488855) (lf 1053959967663112264) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 1103496269726875696) (lf 974903) (lf 974903))) (node (node (lf 10256777044239291973655) (lf 136348770959418) (lf 936838887815544854) (lf 10256777044239291973655)) (node (lf 12416622745) (lf 963869282075738164) (lf 12416622745) (lf 12416622745)) (node (lf 6510338139) (lf 9150666044325327929434) (lf 6510338139) (lf 6510338139)) (node (lf 3178765) (lf 81365337014280) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 1117021359509012586) (lf 108863999754272) (lf 2885984291)) (node (lf 55531042021381) (lf 8412679167994082541622) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676933) (lf 1103492968776024076) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 936839987327189000) (lf 3391803) (lf 3391803))) (node (node (lf 101166882275492) (lf 1080947480969412632) (lf 7969930279830390702118) (lf 101166882275492)) (node (lf 114362766885004) (lf 1080987063388209210) (lf 114362766885004) (lf 114362766885004)) (node (lf 7584211047) (lf 16443179040) (lf 7584211047) (lf 7584211047)) (node (lf 3441003) (lf 747674506507845644) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p39698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f029f4c19304d20872372c7dd0dc94f9e35680a302d218849f2cdd327c71b146ea52e987720224974805a9c27384c6d881171a55384e087810d1a6137466e88e130216355a9f0c6390c411bbe37787c890472094411483d8e2602223e9c7d30fca20f23e2c8310f894f5e15182baa5670cec35693db27ad1d4e3a992b304f54f7635693dca7bf1ab4532832314f14f765df93db865e1ab49e3c32316ad4f165c684f516ed4f0e9e193c50cc2195435681fd05be2d0c9e393d9864e2efa9e1d3c50d5a1ad435893d527b2198432a86ad064e4f0c5a153d98d6a198432a86b10d5a0d1c16f8bbf27af0c9c5a153d586962efa9e9c4470c814f4614086270c354f3e15182b8a79b01ac356821b043200ac05092e2a79719cc34c4de183f637829e4c1fd1bc14f1619793c4a78f1ad43588348a78b0c8c35a86610caa1ac435693c505be0d245ab53c58d6a1ac435693c516ae07f41a553c58cc219549e1c1f505c94f0608581071b1d4efe31a86208e331c6441786f4a77b37742e08de8a5434a8469653bb8caa0b829dcc59d0c494ede356938aa76b108c05353a386b600529cac41708264e529c5c6250b62188299dd38b1b5e05546d8460da6761c443a780890c1a078a6b6d3a31ada35ca9d9c10b00b14ec635786ad1cd24ae473353afa7024eb60198074a7574bbc0f0858d1ccd4ea640e874ca74f36e46cb8d3d274b041c07c53a3844e088c70e53a18e7a4e7e40e86f6a73b1abc3568d4f2572352a9cdc5c11c9d4e660858170a72f1abc356841508324e5672792b91c994e4e044934102014e4635784790906148472d477d906a1df29c7c061044e01da9c0c6af0d5a4ae49c053438d5a31842ff9342a71b4b6434c538b82ae05746eb4d6d844235b29c4c03500b14b6e96d8698a70f393c2c68ebaa70b4d2c03b5383905e1c02975d2eb04f93a561108e2f03f63a529c0cebf07de35f29bfc6af0d5a376c6f4858d2572379a9bec57325fb192c97e87e6a6f7004c1e95379905e1d5299fd33f0e994dde35a814ca6eb05549b9c08900ea4dc6385882d0dfd4dbe35685f918151b6601986e700ba077437980130db21e6c1cd536d882a106475d53378f4a1bae04486eb0e291b9e3a487510db21b9c37987a3266d4dae3878088a6d3095435793351bba399c7358d3d083218a467c8c0d02561b86044870b0e1e1b6437086f30f3e4cde99b805ca6cf20743cf5365846e08629b1c1dd26c305ec10e535f830a07729aec35b09060e829adc02b04394d6635786ad082a10649abce7d257239ea9aad2b91d894d4e39180f8a6a3379c95c8de8a69f016400180f884ff09fc0445339a672103c6a9534d80e609ec9a5c701269320bc3b45347a682022299ed33d01114d1640e8722a6871ab4633860518c54d06391933f903a1c3a99ec7112677064407c533984aa354c044862904ff1c4c13f876f8dce1dba0b0c15d02c2374a99bc00707354cd603180651bb94cce416871ea66300dc085932f80b24cb604492e9a5d21bca995c1f51cc51cce40387329c4f389c69a83b51c554ca695a827aa6074c0c3a4532782ba03e2992c82d0e914c8e417872ea643092c98fc18d04394a9e35786ad25720fc41f78ec91d6e3b6c205835307624c6c77084270a3a14842918479254d4c76416879aa637102c0b080890e161c3c36c86e10f761e7c21d84fd07314c663979317905e1c3236ec1310e5e1b7498ac70d01111ed639988070f694c4e39c8172a5eb4bd4389531181124ba439c530f8db21bcc02c530d83b64c2e39288070e9d4c2607c930780b24c1638f9303905a1bca980c73b25ff20bc38c52fd906a205a97dc06900d6053297ccedb07de362297bc727030a4bd60ed92f38dce1d423fec8310ff94bc63a880890dce1c4a977c18503b54bb613d92eb81121d9c974c82d0e154b9e35786ad04f61d9c36c870b011210242058810a5cb1abc35684170826204676492b91da91bb63768810a5c71abc967c06b027d4b2e215853e955f4b3c3be4833a5962aba377c6ef10511bc63788832a5c319d434b47cd8f9a1df296fc2a325bb1a6c96dc2bb25b320843b9c8310ee51bc6378881f0d354b5e18c86c2a5ab1a041ca8486a5a71a2c33586cd05e21aaa968c6730d351dee41a877aa59f20d43b852cd85420aea965c4f715294b26366866b060a1aaa40dc81b0c951cae377872a8f9b20d440f4775906a1f3214dc8250ee90a2614d8289014d4b1e015802d0ad94b160cb826b042d4b0e03c814ca58319743279292a57f09a410b52bd8bca0f8c1fe52bb8d8e18ac4198835101508d60c6823504294ae6037842506d20fa295bc66f05f20c4416452b58e924ace4168766a5630c4c36152af8f4206464038724831f063c0c88668a55b015421283a6a557102421f47d7905a1f5a954c42108994a9e1cc843b254b1e6c41687ba8937099c31144958936196424a52a38a761b0a950cd4f09ca356a94fc41f0a3701541b083a88a2f146c0518516a53b107c226529b883e0e9a0dec1cf037a00c294cc5f30cbe194494bc31b0d854a5632f865125270c54361529184d60862947c19304294a3634c8573251720843f4c8310fd14a260f482e0a50f207c942c83510654a0e33b84b30d354a0633c869aa4ff17ec2fe8088a4fb09e4318527b832609a40f5527984f208a293bc3950789) (ReplayFast.packedGroup 6 0xce23b6c0f502d60b543b64d71a73e1daa3b6d3531ae203d46ed818b0216054c05080950d5a05c470a873f065a0c344038e3d0eda0864119821f04f639029a9c0f51bb6018c0c5810b02a6028404a86ad02e2385439f830d100e38f43828219043e35a270ac0b900c604bc35787310e5e207441787230e7603ec0b98dfd88f2148c28b418b864e062a6c7c03700b135a6019807297cf042c1289308928b1614312439d9ce2501471d418b83161ad407a814d0216054c1ce93fd0e3e20b43798725100e1d3c085815301460284356930900b2094412b825f000a00dc98f81df046616143128e70873b042c07a815301424c2412882571bbe08cc6ee418b8d6a03d40a6810b02a61abc3568ddb00c602e49fe871f0e4a1c8c4168807103a1bcc3888731025e04c40c58e4f25720fbc1f88e4d1ca639241dc831f8072016a0c5c06302a6198432a82e525660c7c1e7808881eb054c05180a1012a1abc33086550d5a05a49d693e301ea062c1728e5b1bee4b949d98e3d279a087410f802f07d2393c033839d067a509c72094210466201c6b8870500e50e7608592e502e24fd439f940b100e3654382814100e635c20c5d3e302d2501c0c585a51c560e722d2c6af0caa1ac4356865f00ca01840338df91ae639a49d892b907de120c24e85451cd614ac4a2439d8316501c07a93e302d2054c1ce8df902161694044870f1ad2207400193528b4b501c6fc80a30142195435886ad0cbe09841298e711cc2189431086390b4a1514735849d1cce14ac241833117cd35a69f194071bf2042c987439da7c6054c6b493ef021638041ce825900660224385882d0dfe01cc1118dfc9ad303d49f181531ad2000c07c8259268d35a60a99394873b35a40a08d8e8317501c9f1816902a63854737806504b2062c044870b105a1ce49cc833d1d3e07c4743418ba80e05a4737806527c6385408580a30142025435786ad28663b4c95c83e91d8a0d8c20584191d663b647708039076a0fbc3108d870c7250041118e8681eb4f8c9d6816902a6028c050809b012a1abc35682d10316396c70a9407021639bc74f806504b207b471b803702fe4cc402c86f3105a1e6c36b94331da64ae41f48ec5005e0d441b181eb002a3acc2c280f5076a0e72a19c0a301421ab420884151d8a3b84a0ec5a50c491c062e08ed283174f8c9d681530146028404a86af0d5a062c6fb810b1d224b949d98e3d279a087410f802f07d2393c033941d105e1c040398d710466390419e825325d95076386873b01120c961928170a7674eb49728e9127c637dc085815300ca4e5612c932ea5cb00cc01a8d7102823652748c6af0d5a4e520c5c18b1c57106c9f392e483173a4401b818b0f3620b4379940727c638ac9d98df8a65709847384e2b83161e7c40e870f02a638aa6fec1f11bf93a460c5879f103a1c3c0a9932b1c57019412c80889c4f0cf4140418ba7c6062c74881ef0146025435786ad1c5e4ae41f48e2b06a20d8c2418e2707314caea038e6303da3872748d407265601949f1815304b24cc40fa8e008317501c9f193c302a6019c0c585c11bf2098473181ed266238720c5c2d127c650740c5858526ba50c42d28e2b03da3a42a18ce3b03da3a8a0c5c0a30142026c35681eb0c4a062c71d541d80ce501c9f181530146028435694310c4a019ca03858526ba1694704941d1ccd50c670b8e71283b096499853e382d2374c9d68db727ce4f8aa0dc52b08814f9e05180a10d5a4ebe2cf8624a75b05a40a980a1275a4ebc6e9825d28364f9ca0e80890e1e20743a6942f8142025435692ef03b64d846dc53e7a75e09746d893ad0cc219540e982e50d6a1ac41a58dbd067a22fc9f353afa75a05a40a9825d26124fbc0858d8f1c2a05046b48061285a1d443ee93aea85b028404a86ad25de076c9b08df8a6134d3c3ee875103b6003c0029308a69f1bec393934ea857106c972533fa67e0782a14d40f1c2d509e35783231675509670592b91c11508639f872502a6042c07f84fd02e54e660a99398a75b0b5435a86b11b6209749d6834b28320cf49f3832f11b54f9e6d8833d02d2374ca0d815301420224385882d0ece0a0431393e6a75b05a46e9941b04ba054c050941d01121c2c41686ff28424eb46b154239b9a4f846ea530fa61e1c2aa10c1691ba6506c12e8db102a60284a0e80890e1620b437981411b1a507e01a811100b1507603280611b7208cc6b1541b8d5e1ab420984171b924ae46e3541985aa36f2a0bc1570d6a1abc035813f0186054405480b104ae061403280f90e3e1c9441688070e721c443a781730112078c29186af00d604fc01184070c0e029c28e826725ca3b82a0ad3450e614c5e00a8089262e1b6a3adc7dd0eb54c7e3568e211cc201b498f5413a82637c2a02c18d2809504e1868e708f4b1e343d2423380d21ab41198218a823099ca07c6370c4150369b88088a633022498c812ea81702cc6db5409861a3982a03c06d27d15016356806d0462086a9f7c10727dd500e9d081709ba3384c6e8540180e6016c9ffd39f0e054ff605c80f8a7f70c3410353f980ca081a9fbc26304394fa635693e8a75f1c4c3838089081a104c20b93af1c151dfe418877ea7eb055c0b880f927e74d1439e53f1a5c6030c9e08d8d27df04446d853ed8eb64fae3ee87068f23208c3c846eb8dd6)) (q (ReplayFast.packedGroup 6 0x974a058e369ceb1ab4036821d004a39d29d1c06f284d39d635a86b30d5a01b410c821d014e0634a274021825604b473a8021013a4e8a010c6ad061a4e8c737802500420872a06d40d00e550fe01380a6a637108c35693be9ceb139435786ad061a4c6c0128021004e027404f821d1ce94e8e03180f50d6a1acc356830d1cde01b49f4826b0432513410e8e5b1da605ec0c6825d1c6e00dc9d18ed9084651429d1c6ad08121c4c04485850e1a1894417842d0db64e8c76252f5a5ea0222a13c44b014d4c6e272812b00c603d435a86b30d5a0c3498d942700da4fa41358219043a05ec0c6944d1d7650fc20f94518c42029c31c944f8156092aa26c06d0d5a09ac10e802f0d5e10a41f4543f8d5a3aec7668e4f085a103412e8625287b1614389531b861a04ac20b80630d5a4c6c2198423289637e4a1f803326ea0934129943d0c41512e21186ad04d64efa98dc41709ca018c07a86af0d661ab4717806f08520fa4017835106c61014038944b263650fc135821ca637018c1dc931aa8971ab41268253014e08740548e609c5f1ab47348ecd00da4fa4135821d0772393c0c6825d1c5e502e0448037281551262d183aca88f1ab4310820d1cf618e475f54459dc2120c6ea54439cde51063628e70a87f39bc6b98e6b09ca0fbc734543d9cc218e4735543b9baa02e4a1cc30d026950de0f6936c8e031b1438047158e2a0222a1acdd309ca3722a18cdd5082a3722a17d4071cce0834a14542d84b2501c733820d265550a69d884151ce1204635786ad1021509e9d884e51cdd4f9699a9427026a02e49f25427a8260c343628e6ea83b0224a05c70b105a1bcc02e53e78772041c02d53e3820e03ea0b5c10b01f503d60b581f301e94f7e9e193bd1be14db62e083d8a6570964995534381121c2c41686f325cf00e41da805c9ceb0fa47344e058f7610f23ded39f0f790836356941c83db09641868011002604d41e8820c81eb03d40b581f51ce903d60b593e703da385c07a816b03da501c129933502a64f0c6fc85c1284a0224387881d0f3e509405180950d5e1ab43028e0b25720fa4704835106c60e6c1da8e049c574ae47694e1d89c22fca6e0c483272507b619e81ed02d6028c35680a10c421ac435a834b1b823874a03825301ea4cd40a986af0d6638ac6f88e712826502c5db8bbf048e4bb497383cf1db60fbc76a4e2b81ea05aca03933502a6180c9764e1d84f2028c35680a10c4205aca0380f51c3a2efc9ee941303d24d0a70ec0a30d5a0284310816b280e17e473882212861370635886b502d61ab40f6834b280e03d43578dc1067a312c5e08c6704063774096832f0eda36e26e0c16b280e028c35680a103da188412986b10d6a0d2c07a8153067a4cd4356827f1782319c305941283db05aca0386b50d621acc71593e30696094c0f681ef04851bde9b68ec908223b520f6c62701ea05aca03933502a607b40858db91c3a08846e041ed8c4e1bdc0f64e1d867a502c9ef827f0c1637c270ac07102991bde01b80590dee20743b58e2683db05aca0380f502a607b4a138db51bb238741868e14a84f07bc0b554238e1602226e0cdc102d507b671b81ed1d3d37060858db503da3702a05c33d061a2952715c16b1c56189c07a816b280e4cd40a9825327eb0224385882d0ece389a9f1d3e702d54ece0c28712a6a31abc3568413082e4d429aac30d17d94ad6130825d1cbd49fe9aa8ed28f0f17045f94713a5e20772383c0110261062e356940e82d705ac6d8818b1b820cf40fe8dbc831705ac6db870701ea36bc031825d0cc2195417281530146028435786ad031607742c287130c4a36f46ea858d1b8e4ae46e4841501121c2c386882d105e1bfc3aa87871b720c342e0820c8e271c1c07a8daf00c6054c35a86b104e20d2c9ee92b51baa181ca05470781420254356817b030a08746dc418b82d603d46d78db70316018c12e86610caa0b940a980a301421ad435886ad0ea21d243ee882d0e261d9c383941906960a049ee862724fe18846ea470782d603d46d780631b6e09740a987510fba1c4c044874d103a1d5c38380a301421ab43c38db9030a0c34106860b281e37523c3c0f51b5e018c05080950d5a0864119821f1ad2358a0c5c06304ba054c05180a1012a1abc356942f0ea21d243a687dd105a207438987670f0e022419c830d1b72087410c802f043e0fa413d8dc91b7a1054204942282d7198432a818b27664fd417280f502d6054c16a825d284e018c05180a10d5a4f8ca1687510fba1c4c0449429284b1abc3568415083250929f1c2d5284e1ad435886ad06964e649f18b56a867087c10c542781ea375aa10c0a30d5a0284a07540b84be0224385870f105a20743b3874d0502077431385f70b0a4d0a95ac2510146028435686250c42161431381dd256a0a02a00c8311033206432553f5a766062c07a86610caa0b5417294272566375c9f1816aa7df01cc9f5d3eb0ea14f8e16a825d02a64f8c6e893f527f94f8e05c806302a61abc9f78e0927c6383c29b851708f204049fac725100e1d3ca1653e382a6102c9f153ef80c6054c35786ad2572382c1e793e381121c3c40e874d28594ece0c58df6a75b0c9ca1353998d5e4e565a7832f176d1db608593f48317054c3b6818b02160974984418b8eda03d40c5810b1bb602e49fa5353861a) (q (ReplayFast.packedGroup 6 0x51761dd83b91da214dc7664e498e5e018c008812e84df1db412c806302be022413784e11c921c2c41687bb0042108476683b903e639f4a08c62908794e8e003805c9d2b148c2204e4984de0e2c3b6825900c6057c2708e4f1c1f4e1c9d9426f80421ab41378e0f1daa10bca374e0f8eda0964031815f01121c3c40e879f0e1a20bc3aa872f004203d435781ed2822029413685210a3a11e41cc83bb07723922137d3a30eda0964031815f01121c344178755061a09bc7278e7d030a3a54103426f8eda0964031815f01121c3c40e879f0e1a20bc3aa872f0e1620b43dd87670402008407a86af0d5a07b46fe8e0925f2148413784790742161430d86270c6a3a047138e0ea8231db412c806302be0224387881d0f3e1c3441787550e5e1c2c41687bb004207b46fe92f8a747008435693a31daa10bca0853a38eda0964031815f01121c3c40e879f0e1a20bc3aa872f0e1620b43dd802101ea1abc0f68dfd1c124be4290851d04ce11e476d83990a6e4e161dd8edea5f303d435786ad1c12148428e847907320e841dd85850c4a392676d85371dbd3826210842f1db537f635783b9073237f421d476d82be008403186af0d5a1db41e6806f2572109c1f4802f06c639249b2944d043a086c131821f25f2204473d8ea7081e00e49c093851c114be635686af257210642058eb725f24b9c01c93ff00ed4d961e681290d6a4ec42058e6b07de0532724c6af01ea109c290847900de1ab41f4836306a200bc95c936527d2513410e92b504c60224385870f105a2074379879f25ce3924a3e8e4c9c930e641d083b50b1a39229b2c6af01ea109c28e852300de1ab41f4836306a20f349d88e6528ba0ed43cd879f105a20743dd870f08760224735824d27464caa3b6c15f004203d4a30876d26ca106437b84152852015403693e928624e5c16a8e0b17ce39f41319472a6cb1db4130815f0042018c07a86af01121c2c387882d103a1eec3cf872326ca501c734947b1cce10ac6dc8521017211e424780fb021e39b2a3dd4070d5e0d6ca2e842103e639ac7308629077211046fe8398a8bb03d435785210a3a11e41cc83bb077251729b2c76d04c2018c0af80890e1e2074391802101ea1abca38947b1cae138475d842b26ca372272bc0f50d5e39342158db70a4202e423c848f01f6043c72b4e85a8323a146de810f01fd51f6036870f103a1d34385882d0ece09843568e7b1c12087c10d817b03b60b546e34e0984c209ec19e8e08a8f70984031815f01121c3c40e874d071651e4727938703c20b546e4547980c60224387881d0f3e03d4357835b28ea386c05285210a3a11e41cc83bb077251de72b85371ca5386e036870d105e1b6c385882d0e861bcc03186ad0432087410f801d005605ec0c68e1b006e005402c81ab016a040c15a80e91b2951d61ad806d01121c3c40e879f01ea1abc356858d074211e429080a5043a05ec38954738d5e1ac421585210a3a029c24780ad0a8d51c6130806302be0224387881d0f3e03d43578e691c7a51c4733842b26ca36e2a38c0f50d5e0d6c2c683a1289e11e473584210a411db601094610cc219547388ed500da4fa472f9471079e0b946ea92b301720b543b68e16a8e339c403693e91cbe4ad40af806301ea1abc044870b0e1e20b440e86f30f3e3624764842b1baa4d9629080b905aa38ee23c93929b1303d4357835b1b120eec1dc8edf1db6108429b851c9b1301b407a86af0d5a0e6402e8479006600dc2908d891c7602949b2439d8e1e20743a68e7100da4fa472f92b5073a05f40ed82d51ba95186356842f28c251be13693aea8c31abc07a842f0a42057ca2d946528c251a424793b91c7a39b46dc946d821e51ae16a9308a8d3519c75d8e670812512c75f54678822102c734944b1d995196129825d1c81518607a842f02be018c35680890e1e20743cf874d28c2518c733936304d62512a31c6af085e148423c815f00c64ee471e8eb31b714ee6356826b27714d8e3568e4d1cce01b41359362a8c31abc07a842f0a4211e428e86ad1c5e0d6c1d083990b0a0eec1dc862504d6517673585371cd938be734944b1c5d516e21794518d5a5042759c0b909bf0b549c940218042137ca2886e128b9361e2c687128dc3018c0af830d1dc2096c75986ad0d5e4ae4762841901121c2c41686ff28c23a1c37094631db20fbca2d8d86a8c71ac435986ad086618a432086051821518635686af25723b84762841904b60224387881d0e9a07cc770825b1d8a396c0c2858d03c6517e16a8dd2a8bb008426f8ee10d5a1abca2892b91d8a106403780631cde4fa472d825f0b1a057c75986ad0d5e4ae43708ec49d671ab435792b91d8a0ed41dc8eb307d63b62119c2630465516e1118d68a8b30ee4a2b85f70879515e1dc839f09fa10eaa1fc06f0d5e1ab4a1f545586c6514e0548404a87f1074056943f07d14b9e76492e71d6d50762c686e0a54b1b1476a402180c603d435786ad0042137ca28806f257210a4a2683e91d8a39bc1a883631d6600e41da92a51db20fbc6c393a3049a099c1368e871cb6088c0c2820700ba4e7c3ab53a380de10a435786ad07d2009c9d18620a54b018c20592a5049a057ca0e52a588161ab431086250c4e161421e92a52815514626f84e11da5513e204835b28170ee41cd4e378d5a4fa410e8e5b031a) (ReplayFast.packedGroup 6 0x3b8476d839d083a4a940f6c1ed07a55076052815f07b2018c2148423085a3b3476c8e531d7e0974044870f103a1e7c9d1c75926ba37323acc6ad29251c1e41787b087b30f64203840b081e1024a28881087b30f6421980f50d5e1ac438385210a3a514495a948f0eb137f60368263014d1d6635780f50a4211e4a28806302be0224387881d0f3e35f43ac8e4c9afb0ee41cf470782be0f64031842b085e109c95a80890e161c3c416881d0f761e7c3838e4d1c9e0d6c6fe470780c6057c044870d105e1ec4385882d0dfe109c21580a5013200843568d7d0772392475d83d707a6170400387069afb018c0af80890e1a20bc3d8870b105a1bcc32a842f0cba10ac2d38427004235f475d93a307a535f6031815f01121c34417872f00421abc6be830d026a2fc405c858d1ba935f6031815f011250741ce43d987b235f4a4bc6af0d5a1034204927e9afb35f41ec9451256a4f94a4e86ad0d5e4ae4031815f01121c3441787b100425294a4b94a126a9525e386882f0f6200840319496a94b0154031815f06a2004ca1e83a8a9470c34099429584c60a52a4fc0890e1620b4379805d000a1c4a14ac6ad00da086414a80a69afb101c1ec802100c61abc356815f1afa4ad4044870d105e1ec49f292b92836527ca4b94a1a6da1b14769549788661acc1e994972761527e1ec80211afa101c031815f256a0224a0d93e5293a1c3c40e874d013e0d44009949f08f20eac2c281dca93f101c75986c51ba5506e386882f0eaa1cbc0af806310220e740f6941aa93b396ca4dc6c51cbd506e386882f0f62101c010806307a620429f2cec50d8a3b226bec15f080e029404c80630d5a10a42168ebb1c9a0974044870b0e1a20b441786ff0e5e1d543d883d3000e07b4383ce67046608646be821f00ed0f669f29451256a102c031815f0112102c1dc94510e1e20743cf870d105e1ec4397870b105a1eec0af86af0d5a4d541ec806f07d20d4421e85ff28150f661dc840b07160084031870728164e1c2c683d91cb637dc2fb941aa6ab10cc358854500421abc7708e17073a14ac9aa47078042018c383439f87160e641cf835106b6514c9c38ed4a92b20bc3d883d2a7cb0ee4205806302be525495a80892936018c0af80890e1a20bc39780a50132008409486ad27ca511471b821d090605ec6c38db6a9371c3c40e879f0e1a20bc397815f0772102c01080630e0e0e62a4cc70d0e1e20bc40e872f0f3e52441cc54958852057c205843300c61acca4a808904b2097471e949784661002a4ac429014a102c356870d0e1e20bc40e872f0f3e5244a0594938b0a18dc30e549182be0084031801106b604d41868e2ea91f123c2a3548d8e7205daa45c71f105a4c4aa44c089268203eaa43d47300d21002a42c0890e161c3c416881d0de61e7ca3cc05b000e0e62a3bc6ad049a188431a8e5304a23a02a37c12926754e8620c838b0d5e03d429084790a3a4e841a8835b28a64e1ca2e839ea8a71abc35693d580de0fa29d0c4190d5e03d429084790a3a0e641d083bb0b1a51da9b4c7bb08753a56387881d0f3e1c2c41687bb07721abc1ad944f0732163423c8e410a2e18a474a531ba6de3032953d2a700c651e473e862925d54a9e12a825f1c813aae7308e3d0b1a4da270ac2d50b822d0a137c42108563afa105c05304ca029a010c20b04de0082477c6ad081e51bc408402180de1abc3568021084e0fa41b192b91d4e0d4409486b50eda00e41df805d0dea20bc3cc84f507011db670a938084df09bc010820b084e1db412c86ad0832102c477946f00de1abc356842707d20d8c1a88eab07de4a9a757c3bb076a3aba953c6b502520532755c0631ca63aac0c28039076a0174379882d0dae005405c8dcc91df03d403181290d6a4a9c0a6426f8d5e008407a820b084e1474291852108f201bc35683e906c60d4495c876d04b2057c03180890e161c3c416881d0dfe1eec3cf872304de3a9c01c88ef1cae23cc73d8ed12702088c03b4ed1877e10ea479c06f0d5e1ab41f48363004e1acc132943f28a6029a477c20b00de1abc3568021084e0fa41b192b901ea14741a8852108f21db412c806302be0224385882d0f761c3c40e879f04de1d667598dc684df37f41cc83bb076a3abc29b8eaa84171db4186815f0042018c07a86af04de101c29084792636082c75d848f1b923b4405c810f01f61cc6391881d0e6204ba106c26d0419082e010876d04de4c6c35780f5080e14742918521061a09640af80630d5a105420483cf11de23cc9ea93a10dee51fc76d848f0e3e1c942238449105a201c70b8dd11822029c39c875904ca05dc10582791d154e8613693a0a7ab1ab420386610caa4f54a288dd51cbe0b541728b42a7ab1ad433086550d621ab417292b327a9520e19e8bbea7431ab43108625088e167475f531b8d5e03d4203851d0a46057c1c5841108161bdca2e8ecd0a6e4c6c7058ed104ce045c73e833d00be4e840bb426f8eda09640af802100c603d435780890e1e2074391826f09c23aec2158dc90a4202e423c848f01f6043c76854818d5a51baa3fc6af01ea392429084791d92375424780b901f6043c76f547d84ca062a759c15f00c63aca724c42b085e3b22137c76d04b2018c0af80890e1e20743cf870d105e0c3401080f50d5e138413785210a3a11e4a2e8e490731)))) (q (q (ReplayFast.packedGroup 6 0x38f4a4f805d0b0a000c002861b026a076c313831d05010a560c58e61289a09aca3088f31d0d05860af8021031610c4a03816126560ee403180890e161c34387882d105e2074379872f0f3e0a5474ac30d0042018c7574e378d5e1ab4a048e8b17e617e45fa429588661ac435986410d5e1ab47308e710c5233ec36286051cde513c2138e6882c310bc0b082949ba338dc7434295885202941dc80630d5a0a542148431280e062c01080631cc239a4129835b26a910c60af84309b131abc3568cfb0c0a33e2218c18b1ba24ad4218820100c602241c586550cba169c21986b10d6619041dc8eab1b12396c72f8427061a3a549c3931a9d57080495a949b1b13018c044870d105e1cbc385882d0de60084094949f00ba16340019413026910c635986b503161ab40528099025210cc1dc8dd11d56086410e818d0496087c1c5806301121c2c387882d103a1bcc3dd879f254a4be421892a71b123b5297cc3b907160fc421e862925cd3aae1c586550cba169c35886b30c823aac73852a59c824c7c745817d1b0d37460af8dd09c6f120c6de4dd1885e029404c83b90042018c3578dd11c6e39bc1868bc89ba310a405288f38772062c03186ad28ca02243858b8d293220b42c287bb0c3a189c2808440852b0964044870b171a20b42c287bb0c3a189c21e418b81ea09c414a8053280e09940c584070dc223cca1794472856008407a86af0f0e0c343b688e728e523ce370840704ca0e2c20888f3287e0e7c37b48f391e63b32370c4070816103c2048811041a23cc75d418ba8de062c6e8829504ca501c02982710042018c07a826f288e50b4044870f103a1c8c9f094410d5e4a92137c26f073a1b8474fc6c50f0d1b861ce8edb083e3b221cec423085a3afa0c5cdd1052a0994a03802100c603d43578e9f03164cac044870d0e1e20bc40e87b10f3e4db49cb86e10a3a23cc1ce945d06b64d8497c536d80c60a54a0382651ba23a7c0c5932b0112014c01080f50d5e502c952c30d11ce1b1405380ad1db53a7e6e88295280e018c952934326560224386882f0f6237449a18295280e00840318e9f0dc210842138e0926c23b329a1c42f08463b62952cdd1052a501c010936d2656018c044870d105e1ec43978dd10042502c1869343026a1b1475b80111db60fac1e992a4a8171c3441787b11ba20a5413294070042018c07a8e6b287e4f9699f8e68a6db018c21484231d9a39ac1ad825926ab0224a4a870c9ba351bc6e8829504ca018c9b6942d01121c3c40e872326aa52049f0c265280e014c01080f50d5e1ab43c3852128fe23cc762830d17e6239c2e094731d753b1623c8e67091e36e473680b9021e03ea3c3c6af0d5a3b147378ee125720c343c38ed2a6db374414a940700c60ee49aa936d265602249cbc70f103a1e7c386882f0f621cbc14a94070042018c07a86af0dc2148423c88f307320e7400894388dc300840318ee11cde1b849b08ed2a6db51f414a5355852a501c031936d2656022427d86c526a94db614a82651ba2062a9b0c35b26d938ae3578bed0a022f926e8c15f052a501c6e8932b00c6022471580210d5e1ab4a0d86c526c20c345f985c10c0a2fc42d18ec5084e3aea9b0ce6f0856399a715c15f1c554cfe1ad83d29c570a54a038dd12656018c044870d105e1cbc385882d0de638ac1dc80211d3e0c34757c1350006017274fd4071cde109c1cec70f103a1e7c385882d0f76501c1ce947b1cd138ae6e8806301121c34417872f0042528c362839c9ba30a54a03802100c610a4216815f1ba2399c75d82591c270224386882f0e5e1d543d881ec9ba3018c709808904b20a54a038dd11cc5384e6e883b9085210bc14a82650d5a1c2c5c6882d0b0a1eec30e862708823a7c21483b90a0252626e8c1f105292e36387881d0f3e1c34417872f2922502a38fd33f01110f6612b92ee873f1ab413393e0852b0f6401080f50d5e198432a86ad02be0a54203839f0a421474a2885231ba21db495c848f05ca50c49d6871f272e0b543058b8c8e3f51fc76f871f1c26385c416948c8edb04a435a876d0ded3746357840701ea147401081290716106437b8edb287e0fac29b82631d5e504c5e4439f8d5e1ab41cf942b1dc2106420a8e2b27c90e7e2039450852b057c1ec8063052a4d84a2892b501121c3c40e879f0e460e7c9d08e57052a0f649b0815f00c603d40109451256a0224385882d0e721abc28e85230a4211e433086551d66373429b82e51b6237449d68176a70b045c0b9439f8d5e03d429084790a3a3b6ca3f8537270a0e7a9b0c0210d5e197432a86ad01320294210842b085e109c704826f1ca63b342d3858d19ee2fc42e083230bf251c46238cf90526086214ad36128a252740af806307b24d84a2892b50112008435786ad052a0e2c95c941d29420c343808bf2a943015407a86c51db239bc0568dfca83b057c03180890e1a20bc3d887550e5e00841ce81ed10210a5601080f50d5e197432a86ad0b4e4f94a0e858d12a633dc5f8830d0d8a17e4737829519f15076386882f0e5e057c010806329460e729b0c3d9283a4ad49b093e5083e523e76c86c51db54d8632e86550716169ca4e815f00c60224387881d0e9a029404c80210d5e1ab4a47858d17e20c3419786c51cde4d840f1548f82be018c044870d105e1ec43aa872f0042) (q (ReplayFast.packedGroup 6 0x501c05f8e6b02be018c060825301121c3441787b1004210749f24133817e057c03180c1026a094c044870d105e1cbc099826d280e1ab47358423275d04d60af80c100c6083495a80890e161c34387882d105e20743b3872f0eaa1d3414a81ed004202fc95a815f00c61abc356830d17e604d4007820704464e0440c88efa736397a40cc15f00c600849af8945287507b614a815f00c6083495a80890e1e207439181ed1cbe395c71b41ed852a057c031820d256a0224385882d0ece030401088ef03da206404e80a50b0a23cc4a2c6af0d5a18142ff8d7d17e523ce7648e85075923be14a820d004239c49d883cd28e23a7a40cc06d01121c2c41687670d5a1c7c38982d102f64eb410d821f04f507b603680c10d5a07b214ac15f00c6083495a80890e1a20bc397829502670c340108063026510c610d821f25d50a56010818b017e0834218815f00c64ad4044870f103a1e7c14a8e5f1c7a20649d08e369033029420e8e1b06b6393a14ac021041a195432e838b0b4e057c03192b501121c3c40e874d0e1620b43b380c10d5a206403682950c4e4bac140821f275a086c168817b03b50a5632a865d0716169c01086af0d5a23bc2c682951b1123be010818b017e10c41c5806301121c3441787b10e1620b437992e707d64cfc76a481987161abc73893ab0b1a0cbc5f841ed843a07b410c44318caa19741c585a70d5e1ac435986ad1ca6190476d858d052a33e2106c15f0f0e08321cec0890e1e20743a6870b105a1d9c35692ef287a0c9c9e8420d841a02fc0af8431073a0304031825301121c3c40e874d10324ec471e863500c60224386882f0f6202fc1ce80210d5a186c9bd943c886310c43c3c2590042018c044870d105e1cbca5145c38c6a186a218c0c1017e062c0108063041a108ca25947702be0224218870d076a20bc732872f0f620faca4883d31c5d083606080bf0d5a394c735825d00da09ac10e821902be07b60bd821f1c25030605f818b1d020084031815f03da3a2c13080890e1a1c3c417881d0e5e1d543d887230b8639ec060820d280e50dc730420d883e3a2c0af820d1c81170e0c5815f00c607b4745826101121c3c40e879f017e170ca0389451cc1170e7458e811d5610849d041ed831602fc74086ad084607b413693be83db062c0af806328ca0224386882f0e5e062c0af80bf1d020084031944b11e502fe01086af0cc2195435680bf080e102c2078409292e204447785c32572393c0f694608b87103c20584091022101c01086af0d5a3aec03783e9289a4d941b1830d1d4e0efc5e441ed85ca37240b0c30d05aa2cea060c6af0d5a4d5a05fc43303161ac435980bf0c820584010806301ea1abc0608b8d0b86501c995815f01121c3c40e872303da18a43628bf50f0e0c34762852083db02fc2e194072656018c010816102be0224386882f0f621d5439781ec8b87057c05f92b500c60224385882d0ece0304219818b0d621acc32080210d5e170c3148bf51afb0c8c14045c3817e4ad403180890e1620b4379802102c210cc0c586b10d66190406085c300aa2e344088e5f1afa01741df8eb706c20e9c742c4791d6637526bec06301121c3441787b10042001c1e94b8d818202fc6be94072656057c03180890e1a20bc3d887550e5e501c219818b0d621acc05f864102c20084742842b17193a163578ec91cce18a41868bf49afb057c05f80c1256a00840b080bf0866062c35886b30c82170c21580a501321ab46be821d043205ec10f8e13293938de3628e5a9c27018c044870f103a1d3401092ed03b60b449d64d7d80c60224386882f0f621d5439780bf02c200845c6c7870d8a07b640881ed1ce1170e32e86551d92169c75740c18866062c35886b3017e19040b0802100c639ec7458e3702be098403693e901123904387881d0e460304106cb8d01ea1abc2908479091e3a12060c18b08562e3205fc1610042018c10680bf280e52041298429085a057c75d8e131ccd02fe0af8161041a17d401080630d5e1ab412980890e1a20bc39785c3061a2fcc09a800f018202fc6be8bf10aa619ec2c894010fe935f62ce943d1c99170e0318161041a094c044870f103a1d342e188191cce10c402a859d077e0ea41b08e6490331ab413593b90c4a16149b145c38042018c3568099014a10b40af8e4d04ba0224385870f105a20743b3874d0b86161430e862725d60a0410f93ad04320b449778e668b8739349af9362841b17d40c5802100c61abc3568e7b02be4ae421693b91cfa083473094091c8251940c28bf3287a02242e18bf10e1a19ec41785910e5e1fd409a8831018202fc40c42958bf233da0b0c15f052a35f4a03932b00c60224386882f0e5e1c2c41687bb0de600840c584330d621acc3208e3702c20ee407a8e950d5e39c431484410d8a148c28e8e6e9afb062c14a81610042018c95a8d7d02be02226bec38b0caa19742d384330d621acc32080f50d5e1c3c40e879f1afa11e42908eab288a3abe3148d889d573a2c5c6c6c51d0d0a560b0948102be0ee4031829504b20224385870d105a20bc379872f1d292516031818b04b20224386882f0e5e080401088f3a81204d405c8dbc852b062ca32829502c20ee403186ad011210c4a26826b128a2e32218c06301121c3c40e874d0e1a20bc397870b105a1d9c37980210d5a) (ReplayFast.packedGroup 6 0x4f0c6ea8e711cbe385c16a941697cb0e2c37b80211be2376c6f48e370b1a0d6ca0283a11bb21e8c0be87dd0ea20772380c3d10db2008407a86af0d5a1c0403783e9005a4b8c5f2470187a20e2c95a86d9278603d437b8dc111ce098ca2180650e02137e357806b01ea04fc058818b1baa511426f48e78d6a1abc4734e3780424f7a36cc1f30db1205601093c301ea37ac6f8943f27791b6601086d91c12062c052809907a203d435786ad256a205472b813f005602c4061821d1c6e4ae4a1f8ebe9caf37ac20f8de69c13029404c8021278603d435786ad084238242138deb1d9a04fc2e0802b043a39aa40ac3d10db2029407a8815287e523a40ac18b07a24ad4052809901ea1abc3568815027e00ac05880c31b0f087471b4815880e029404c802127861ab46f88ddb1bd24ef4033821d0dc305ec6c346d983e61b6440a818b07a24ad43704815814a027c04c93c301ea3924a398427102a170475d46e1880e029404c80f50d5e1ab4370813f005602c4061821d1c6e0f3495c93b11c9a371c6d080651c770b54083933c9c6f101c9e1881900ca0224387881d0e46384c2e08e4f1b9218346d14e139baa36b43068e5e9033101c0528099103238f46dc806705aa02249a093a68dc3101c052809900424f0c35786ad1bce37c495c93bd1bd25014119821900ce37646b2821f011200dc9b880768db30f4436c81f30183029435680990d5e03d409f802b043a030c05893c30dc2109c0608b8d82c637546e488ef8b8236e2060d32b080e4f0c0608b8d00ca0224387881d0e4623bc2c68dd51b5a183616a93a48183101c052809901823b5472788191b9218346d146e18caa0e2c32e85a7014a1ab404c86af01ea04fc015821d2656030c05883b9080e4f0c32f818b093a384c370944300ca0224385882d0f7610f421d852b1c6e17dc70b4e378d5e14046694e1383164cac7708e6f1cb6374c6d5860d80ca061416a81070c191b8699583b927861b845c6806501121c2c387882d103a1eec3cf843b28b213f46ea84df89be397a5c6ce710b1a38f2370d32b2882019437046d980424f0c6f886d9280e2e3236cc0211be209841dc84072786376c2c686d9171b4ef42138b8c8db3008411986d91ac937060108be59be22e363628dee8dc30224385870f105a20743dd879f28ad0f46a2883d1073e008407a86af0caa197c04c8407085210bc216818b1b821b846f593431d9a04fc0338dcd093a02c42418be506622e326e0c42f031610b4203809904ce2054032825901121c2c41686f31b811b86010842f031610b4214840701320f4413380f50d5e195432f86e1103237a4769806504b204fc6e4849d0162120c5f28b8d865e4e4a370c6e1280e10bc0c58407013e026413380f50d5e2e3409f802b0162030c7098585289e03043d08259100e39bc6dc8d970e4a38be24193e29c27198432a81eb03e20b7a5c6c6e1280e0084217818b080e099c6ee825902691b86010842f031610a4203809904ce03d43578b8d1c9e20646f48ed304ba01943704b8d885e062c203809904ce03d435786ad1c2604fc015821d171a386e12c825d1c792e3613386ad1719384e010842f0316101c13386ad1bb609745c6d4930181239e035813f0046030c5c680a687a35144010842f031610b4214840701320f4412c8065073e099c07a86af01121c2c387882d103a1bcc3918dc111ce37ac9a1813f1b9a02c40618e0589064f8c6d34dc1804203d43578de7027e371c0618da11b1300d46bec10700b1239e01080f50d5e04d46f48ed3027e372405880c309064f8c6d146e1827e372405882d51b810f461cf8267004203d435a86af11ce501c7358ddd0dc201ac09f80c307a2082c5c6c0a902a10f460108ddd1b721abc03580f5027e030c6cb8107006a4f0c214842f085a2064737881507a20ee4241894580b60e64479d31d0de50e7e211839e91cf51441338099085210bc21688e7102a20640c5825d00ce101c13380890e1e20743cf813527464d0a40ac02101ea1abc3568de7102a399a473c02101ea1abc3568ddb102a38f240cc02101ea1abc3568de91cd220569ad813e8317058c0b38dd2826b019c1dc86ad018202242c2870b0c3a20b43138e048183019c99b944e817f20543cb8795067d0086060818b00421ad435786b10d5a04d405f81ed061a2fcc305834b1c2e1ec619e8bb6817f04d406080bf0f62014c13686ad080e188407a80210d5e0c344739426817f04d40608407017e008435786610caa52041868e531b9a0b541728b3a8f63062c01086b50cc21954358834b0f0f0b94103d3ad273104d606084070316008435a86610caa1ac409a942b03da081c14a8419285201b49f4834b284a0b943b6c33d27311cbe35786ad24fd0a5607a86b50d5e198432a86b11ce23b8403693e90a3a14dc1a58e171dbe0cf408b939913d209be17982dc840f030405f86af0d5a3b6c20c84150eda4ae476641eda6b23a2a09ac0c1026604d49d883cd082651847374135a6ca519a099c407289a4ee4a3440c18182057c3c340c1826602fc0af8063018204d4a03825301121c3c40e8723004207b41378e67040e014ca2442079ce200847628e9e83db07b409a813302be03040c58253004203d435a86b1040e08369d6834b2731081ea0380630d5e0b44a218db90a4202e471d41ed826a))) (q (ReplayFast.packedGroup 6 0x1abc03580f5027e030c40a8135256a03f4106806b0d5e03d409f802b0162030c1ce93c307a2080403b81ed082610541e78409052a3b6a03bd3cd00ce1abc03580f5027e030c05880890e161c3c416881d0de61c8c709843100ee4b946db8d7d1b2901de03380890e1e20743a6870b105a1d9c37f821f278609f42fb871303c200140be82d500ee36d411b8d62886336f46cd860d1c810f46357806b01ea04fc06180b11c763a7a106c0211be238dc6ef8de91bb6019c20a820d00da00849e186ad01121c3c40e874d1b5e0b5438f81db0bee05ec21841eb826a03f49e181eb280e082c5c68e370d5e01ac07a813f01864cac1c586f709be0f447348dc91b46019401a810701121c2c41686f300b60ee4a2e8e090a390f46357806b01ea04fc058932b2786019c38080890e1e207439183d10a4211e49f880fa87a34cac03380890e1620b439c86f327861c04357806b01ea04fc061842107a217049e08e170e4b0cf40b844df9c6e1abc03580f5027e030c058838b0dee4f0c26f806701121c3c40e87230e021c942e0944527c636b2392cd971c5e39ba380c8ef1ba9137e7348dc91b463b4c032810709065222105ce7d1cc2170474541eb887a04d495a81eb0d5e01ac07a813f018602c401586610caa0b941c586f70cbe0e7410585210a3a126429b84cb27e23a041dc945d1db6394c03394751c75082e09a92b503d601ac35780f5027e00ac05880c3073a0e2c37b879b01121c3c40e87230e0204d407e92b503d61e6c357806b01ea04fc058838b0dee082c39293cd043e137a3cdc65f0caa0e2c24e865d0b4e019c76a8dc91da64e1c241894a89bf0e2c32a865d0b4e137c97692eb0b1a4dbc18e871e8e4b39f4a0c8dbd1ba2019c9c9420b83d601ac35780f5027e00ac05880c3073a0e2c37b820b28863a140328e0e873b1ab40528d8683d70e2c37b80211be237a46ed81eb041b05646eb41eb8b1a019c010871302fa37846ec4135826a520421e80fd026a07ac1ce806b01ea1abc09f80c317ca09ac05894650f36148423c88e71c7a36dc6ca8e4f00ca041c07d8725100e1c44106808891cf04d435780f501fa07ac1ce806b027e008c061802d28ca239c1d4870c91cf04d435780f50f36148423c80fd03d60e74035813f01862f9413580b128ca1614473935f00ca06143a8943d0fba1c9c1068dc905aa0402106c6610caa0b9407e93c30d6a1ac41e7820c8f3703f409a81eb073a01ac07a86af027e030c5f2826b28ca1e6c71e92e51b6e365472d8065020e3a44997479b81fa04d40f5839d00d603d4357813f0046030c5f2826b005a5194473870d07521e6c0c280650b0a50f49af84130ea2374c6d587dd05aa041c9a74be5a8ca1ab4312859d1c9a10f4386cdc70e1a3682473cd970e1a36e21ced465004203d43578de91bce376c1ce8521091e36bc6f6881982c651b21cec0211bce4ee46ee818500ce377c0c58def26a20e720f5c135290204d40f5843d01fa1abc03580f5027e030ca3293b704d6082c40ace4f0f3737246d1870d85aa041c984443d82c605646d8420b86b6104403394650d5e01ac07a813f018602c4044870b0e1a1c3c416882f103a1bcc36d87230e9a082c21e87019b6e36549c893e2887b1abc03580f5027e030c0588185002a00d46c682d525dd082e357806b01ea04fc0618d971b1236e20f5c135004237a4a40835b082203f40108ddf01ea1ad435786610caa1ac46ed81eb0a3a082c6f685371b5e0b946f5834b1bae0b541dc833d1691082e35780f50a4211e401083bb07321e6c41686f300be045c6eb41eb8042376c9db826b1bba0614208806704a61ab40c580890e261c2c2c2882d0c361eec31386351bd60ee421e413581fa03d435786ad01320294203842f085a062c105813f0056030c10e86d9026a3aec6e38da100ce00d4083932e826b03f405280990d5e03d4105813f0056027c09a859f03d51b6612c82531cc107ae330865503d607d416f43d19b2e36e4735803527cd04d605286ad01321abc07a80fd041604fc015821d018602c4217818b0846101ca32881900ca0224385882d0de60f4409a8dc91b12368a1e8cdcd1b12369a09ac40701fa5194217818b014a04d2105c021085e062c211842d080e02946ef8de91bd6379c129813481fb0f4407a86af0d661ab436c80fd280e099447388151c6e10cc03783e928aa082a07ec6d9004203d435786ad0e0203f403792b907d2379c016813e81fb1c041e892b50db24f0c07a86af17ca01ac09f88e7004600b405880c304c63a5429084791d3e3a9c2e08e4f1d7637246d1818505aa041c07e8725100e1d3c0f1858507513a9e7348db902c638ea74fcdd51ce2397c0b182d525ee384a74ac26303163a1471d872f8d8a1cba71dc6af00d603d409f80c301624f0c03384150b8238f46cb8e3b1b713a160c586af00d603d409f80c3016239c47708e1300ca50ac9a34e578e2202225f2c02101ea1ab46f38e3700aa01b41318219051a029a380c3d1256a1b6401080f50d5e1ab4380852108f22f941e6806f07d200bc016835125c637c46ed937f08320e843d187dd0ea24fdc010935f1bb92f9636c86af01ea1c0429084790a3a0e2c1e892b52786198432a865f17ca239c172849904c614dc26593f11cae3a041dc945d0b8239aa740c9bb065e273a72bc0f527e2) (q (ReplayFast.packedGroup 6 0xfa20c5c0211a8905d603b93c300d6008469c8d4f1a6234ac12e806702b20b540ba8d5f082a170469e93cd280a08cc10f8d350316348a0bac06700421ab4133839f1aa61024044870f103a1d340ba81e302f6061410e8d3c82eb099c3ac4077804234b401080771a9d04ce1b0838880ef04cc0ba86b10d6a0d2ca0380211a8210f403b820a82eb00846a781750266501c01086af0d5a357c69e85c1061a38720bac13304ca1ab40ba842f281d05d61e88133280e0e7c0108d3d061a083209fc06d252104ce09980211a5904ce099813f28ca057c03186b50cc2195435886ad069605d404a80a103da393c73e8ed51c160cf41728dc927ba0b54599830d0c1617e4734943304fd07b609f86610caa0b9435886b5069616920bac0211a9e04fc099817503da08dc26f85c3804234c22d2c4e1040d137ea3280211a72137c0af8063082a0cf401086af0b4a148423c87008b4b01b401086ad014a108410c821f2671137e0108d5e846f04cc1e841eda8ca057c03186af1c8207b474586c51d0e137c2d2852108f208dc6de941901724c34080423780da1ab40bd817d043608dc71045a580da1ab4052842b043a1b8473d44df8d5e137c052852108f2183226fc06d0d6a1acc3569321043105d635886b5027e0d2c0998175041700843568d5f1a7a34c42e0830d290505d635786ad0416502470e4133827e05d4356806d04d6086410f8201026651940af806303d60084698833d25d907ae0108d4082eb05d405186ad01424e2a0bac29503d6108c09f946502be018c35a86af0d621ab41a584df1c7a39046fb830d067a2efc5db83cf09ca022472d870b0a3a20b4291873902e9137e35886b5027e0d2c0f5842328ca057c03186af09be1474290847926ee169418681850dee170c38686d91d6636c2386c4230d5a0cf45df83cf088e50f430d47019d6634aa37bc13f03d6137ca3286b10d6a0d2c21186af0a424ddc2d2830d08f2170c30686d98cc2195435683cf177e0b94959460d9d6636f22d2c6af0846147429b85230d621ad41a594650d5a39846fc8e6d067a170c2d28bbf079e518c1fb8e671cca0ecc5d845c38cc219543c345a582be018c330865502ea1cfc403871101120f3c17293da89bf1ac435a813f069610f601086af1a7a350469892a1061a1ec20f5c13f28ca057c03180211a72354c69e8d410812022438888070f12057c0108d31067a4d4c16a8d2a827f1ab409f80950142054c0f58de91bb6019c12e942127be37c4a028233043210546ec8d65043e062a0f5c1eb052b00846a741eb852a4ad40f594050466018c0108d5f1a6234d46918415086300f49ba41eb8cc2195417281eb052b508409f420d8d62151401086af2542356c6a98d310a562fb20f5c02103d634f209fd3c9027e1ab40368263043a0094119820d052a0e76056841f014d083609f86ad00da098ca0282330432087c1ce806302be1bdc10643e9815a108405343d18042357c3628d5a873b04fc11986b3073e100214ac6b3080108360108d391a6a348c12e818b807a503209fc13f0316057c9ef418ba8b6062a09fd335027e4f7c09a820d0cc219541728e1b0d5e1ab418682951c9e372476a818501720b545a186c50c0a3b4c0f1842b0a421d4423c87dd0e4e040214ac30d0716198432a82e50d5e1ab414a84e117e61c042e082d51cbd0a5618686af0d5a2cec5a184e50e02170405c8ee11c92148423c87310201083632a813f0cba169c09a93df0cc20b94186820d1c9e372476a938705aa2d02106c135027e4f7c330865505ca07ae18680210d5a34e46958e151abd05860be81da827f0084696839f04ce1acc09a816100aa521c09f41618cc219541728e1b266a516ca28839f061a197c32a849d0d6215140b086af167638aca2f8e5a82c3101ca1a80b9263104fe330865505ca00843578d391a564a840b04135804234f207ec287014d03d60fe83488183201c38e4077885e5202010c0fd00ee0304a0386d9026a10f435686af257201bc1e6802101ea07ac4088de7027e00b41f484270e5d07ae35686af00de03d40f5813f005a02c406183e9080e10742138eab041a0a5404480651b72169473742958e161c3c416881d0f761c8c14a8dcd1c0a3b6214ac3b9282108367388dd51b5a3b6c0328035020e4ba20f5c02101ea1abc6d793351be21064044870f103a1e7c0f5945306a20d8c6f283b5073211e424185211bdd04d62149480818310f407e94650d5a1abc03b92b900de008407a80c11bce393409f80c30e19030607e807728ca04d435686af00de03d4106813f005a0fa4060841d084e523a106d465026a0f340108df11bb64dfc20c81eb28a60d8c6f283b5293e1b9c005c00b03b907ae2138dc0826b1ab435792b9004203d4214944d28a600b41b192e31bca379c6ed93351bba00e41da805d0de620b4385874901124d7c20585850b8637aa03bd3c3026a01dca038b8d026a01dca038e370d5e01ac07a813f01864f0c99581eb041a20446e48da31cd200d40838065261e182c044420d826a01dca038e370d5e01ac07a813f018603f49e1820b26561ad435880670e02083404484070dee104c20a83cf1b5a3b840838521091e0d2c70b8121067a27a2106d3c3280e1c04385882d0de608342e08d891b2d0836385882d0de636246d64077887a03f409a92b5041a) (ReplayFast.packedGroup 6 0x1ae46a789770b6a233c4bd806100ca200c3b2822d045639040d28271122222dc17e834e9a9f16d435788cf12f623b633586c91a9d16d6467897b00c60184032831b0632227445b88ed05460c3c3c183d11bd608b44bb81a50b6a25a2736c5e10d8537be3658dee9cd70da41d44e678ae239963d687fe9cc30af472fc6470aed396e3bc82b89ca719942c14e4f86121aaa726c3e31b4d375e41093ca92c7191c2b848cfa79620843bf8dd7119e258a724c3752579233e46788ec9c83018403289549c7719cc2ae83e309d638ec2eb4e3d8d9e1b0a71dc5f509f61b1a71bc3110d8538be18882ca9c570f8c2784e278f020a6c9eb4e2189f613b270ec5f90b91386e03d84009c2f15742eb48cf80c60194187832f0546233c19188b712220b9c70ac3191c271b4c1a44e0f87c613aa705c6d105320d3a704c66d0b49381636886c29bf30dd42b84df78ac2157c0184def9bae258a6f6c06700ca17226f5c06100ca0c5418d8911113a255613c822a926b255427a89349bcb1d941164de185460c3a6efc18d042d25d62f285ef12ea25a46ecc06700ca37326ebc4f71269375641187fe9ba70a2c1a34dd190461a6a6e6c54d0b951e8e3d1936725e6002e005936a9b93019c20a87aa9b8f1b041fe4dc186c20e9a6dec39b11e601726dcc5630bad36de41e827f067136d66d8922d078248826d8c3b507764892289c51308be13aa6d7c5f3080534d60398d3502e536b619e815909bd36ae0b182d501f1369e22f850b09d534b62f18d2c9b4707c40ee4da180c609740af92f49b3702040a64d97806e017226ec56b09b90db61b6836b0cd1365618c82c8869b0b54986834c9b1b07f48164d89883e0ea26c3c17d1b1e4c0c0ed4d7d85520b226b4c03300e935961a086c29ac71fdc02d44418dfa1d4c2204d5f8bca17725f3c03317cd356e2a585769aaf00cc02c4d538d5213626a7c5eb0d85352e31186211a8b158c2ee4d4186a60e62309c613014d34f60b98d3980ea34d69c1873a9a63201c1c44d2d8aba177238dc71b0e0534ae2f085dc9a4f16040994d23846604c2404d39f0e364d14404805a97cf1fdc02c4be58a6605ca5c6c63d0c761b0a4a5c6f90e7e05ca477c6a909a9239e0b993f301f520d601581d0906311cc06e482f8f564c4a416c0fb282a04c2060c0c10dc5063e0c781d0904b19bc335830a903b192c3b8481b8bce090a122c03b00e5090612286c10481205e2f286c2902b16041c44813a73e0162408c5e7048d0826032822102fe0822404c0dd094603ea403c36706ca19a2402c03d044e1faa400d383271d1fee16387f9809603a23fbc6f50fe74e0c03a47ed8d220b72171d3a903b50b6e16d865b05c51b7603386dc8413093c10447eb80c24d32105c06104151f96030940c8fc7055c99847df80ca4fea3eec2531c4d1f6e12e8eb28fab104c9ae41ed82ae07b21cec055073905ae0ab816a8fa3055c5f347c980c235a23e0c021254104be031812e8263018c098407380c201ca1eac06707a90f4e03383d287af019c1eb407580c201d23dcc82510351ec641287f68f5f20943e847a9904a1ea23d6c8250fd51d7e418875e8dbf207436f4747903a1d1a38dc81d0e351eae41694228daf20b436b479f905a20123cbc82d0f5d1e563cb87948f0b1e5c3c247798f2e1de23b2c7970ec91e6e3f287e28f331f943e4478d8fca1eb23c5c81310011e2640987f88f0f204c3d5476d90261fb2325c8350c951d8e41a87fa8eb320d43f947558f1a1f7a3a9c78d0f811d463ee88088e9b201c3ed473f900e1cfa27cc82f09f11b6e41786da8e8b20bc3cc46e9905e1d12325c8170c9513e63ea84f8802b1ba400a46e38dc6005236fc6df00291b6e36d80148daf1b5c00a474981724c9a398d2b327b91cbe03692c48e5b01b495f423580da08d2393c05525350b3633782cc8bb31ab42ec421d80da087210ac06d0429085e0368216843301b410c472380da4a3a10dc06d043513b635784ec8bbb1ab42ee44ef8d5e13ba278c6af09e113ae35784ea875301541d445838cda160a2edc6ad0bb5177e35685de8baf1ab42eb42cb8cde0b2a167c66f059d0b2633782c88d5719ac35543ab80aa0eaa1d6c05507590e9e02a83a68e3b00849ce471186d24ab2387c05324f51c360108d5a8e1700846ab47018042354a37bc0211a951b960108d388dc3008469546d98042349a306c0211a45182e1fc86c284131d4c10445a58bde1b0a26fd40300b113762b48030887b08b41f4c77707a3204c3b143cf8626090a1d7d3490ea90e7e0af834d27e605c21a6c15f05aa4ff21a2c055075d09fe3ee878a84cb0d3435d8344846f1e343dc4233905a1cb2106d2ef04064ca2105c25125de088c9f7417588461002044c061044e00f4039407780ee05d4044829483e3005437287508113019c9e1806b00421ad433086550d623504695825302c60d2c6988089067a4f349f4821f05ca4bb41e7876c8113019c0108d411a5634c40b1833d03e2349c0598105041605a46ad841301121c2c387882d103a1ce4391817701f203ec16884fd040d082e0108d2b00ce1abc0b8873d0e7e207440387230e2203ec0448479080e104c2908d5a83e3008469e8d410d6a1abc35981410186348c12392e3044629c40b484dd1ab507b6059810501f105d6010817503e235120f1c06b02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4e627a1c4f7127520b608e84d8886b0ec41dc8435124250647d18fb907620ee479583b71f6e13642688103023a11e47a7940902ae02cc07d87210e0e507426d882d1e86139c7d9942186b60f4aa0ec09f0136147295fc15d257d506e04d8023259d50660138017282f16dc1c45415813e026c357851d0e19504e3b982b8a823152c2b8540fa6821a72a05c1a50af11c6e03a871b01b94ebe03080671de20fc47d353ad84be09447d786371f2524869d789210d524eb402a8027002e502c7d293a3276d502e013801707720ec4a054dbda76e3e92009c013000a36f2a06c45125a9502e9d18fa2a8130154a0483b9077e42d2a04c0551e220ec478753e78b762532075c0ef01d64c5a9dbc3b9077e48e22bfc027002e15fc1c4492192424ebc9db93e724df01547e783b924dd4fce02a83b9226e4fa6085919a90f721c421c887aa76f4fa44908023002e219c9f2830506024edc8798f57020e03a483853e992420c249f39258a77f363c37981d90f5524869d793f300aa0c249f3849527d224849f683c3123d248649083b7277d501602a8053076e0f0c7bd53e9a7d2128425a8920a7d3249c2518942a75f4fa418493aea807396c4bd53fd80aa3f442c68fc0a7df0b5489f53afa75e4fbc9f4809f011a015402981fd03f616cc2dd844d27e63f2c89f91ff24da47448d0923302164edc128883f10ee0e4c3f153f3a7e621c443384b510d54fee0298f812216042c8b653f7a7ee4fec4a184c312414fee25684b1124d4fde4388867095221b29f9d3f3097a12e449353f3925e130c48f53f1813e02342d7844ca7df0c149f453ed80aa3f3c79a847f1f854fa69d793e71f5a4ebc9f393e8a57719ec2ff92baa7d3015424a9259249644941dd847f12414f9e04f809b00aa147c28e868908be12629f2d3e127ca043c08b90e8a7cb4f849f1d123021646129f0cf4d1f56043479453dfa0ce4f7c78681051e514f7e8338f4ca7bb008c00b831901d1419e833810b02224122833d067020e43a275dcebb02614f6e0859186a693027c0469348a7a32e342265073820e042c83953c985aa3cd29e0c4f712654efe02a924aa77b0c6c6f553af8d524eba9dcc77305754ede493886702de240242fc10b0222414242dc85b279e217a990d32127ad4ece02a911d1f4a042c8bf53b190ee219c1ca886c9ca7394c16453af804e005c2dd85b90712027c046844d00aa491c7d4923d076a4eb648f84f7124d4eae8908fa90216460a9d3c871274b13dc43553a38b720e229a5c09f011a4d2a9d0c6f90f420ee4a3c539da60a03fa9cdc2510f454e6612887128dcf1b9c0ee539782fa3b1612f81dc8fbf10b41d447b7a2d20ee48b5475186a60fc47da473584aa4daa186c3d50c1e1d443db412f861a088c39a812f0006003c76247358e6a1ccc3ad87050fbe00140394ec5849e3b129c8c16510790dc61b88668a7170f6c289482d82ba02e4082882ca70f019c9d9538182520f34277537f80f210029bec7630ee14dee36784470a8d4dde41087e90ae14dc63488668a5631b4c958536f8d160bd43554e6186fa398423b86450c9215dc99b82ba9cc31f1c3e5876d0ef239829b6c64705794d961be93638a9a15c29b0c6b906954d761f18402a6b70a6c3d6896392c60aea733c5f90a9a399c2e253598bee154c2e24247863617cc04082469a8b01bc0368d44a6af0d1c138862ca6ab490c7d783b524994d4e7bb91e1076a478a9a8c7ad101d4d3e2a685731cb7396c3f8501f844e407a9a6c06f00d613ba9a5c63508994d2631d844ca687132497b533d80de01b46968069005200642f2933c8bbf17742ef85e10c454d06410877327ad4cfe25f80d925b946a62f591a8a67b0e2420153398ae64cde3b68776a66b01a4035814ea6630c5497d532b81320254037806b261e147c277532985364f3a993c8210ee64f3a8d4c06f00d2111c20050f9a1f20b548d453218ef21f2a98fc5990cd14c6e101830f0b8e1e2c3c153198a9a15ca71bc66f1c6d4c4e2268400a61f01bc035845f09e14c3618a814ca6130c541a453038d82053297cc66f25ad4bde34486aaa5eb0c4c6e952ef8d12133436686aaa5d306540cb8668a5cf0194127883ca5cb05f436b52c5882a0d6c2c683a0a57f02e4a4452b580ce104c3d552b384ba059c9b552ad82fa06aa953c5bf042d4a9691f83bf24a54a8621683aca537063410a52918af24a3e9458698a4ff15342bb527b809e34c2809cdd50b8d3b863168edf8dda209a76dc5ef0b793b6611b80149dab015424a4ed384a209548494ecd89ca0f4a762c2231d893b26127825120253b1603993ed27f13afe2e083d49d771ccc38280749d6f057405c812e9d6718a4742c03d1d093abe98380fa9d57480c20a94889063010c4184ea78bca176238cc3c108e6016c38c80dc819303249674e9f8db61bd274ac0590dea4e0c3e44e91809e00c2745c35506a648a21d7c24f04f60ebc9fc4e878bde160a742c2271d0301cc73ed34b04f939ee2478e6f88560eb2735c4251cd539060ab934701fd37be1548319059537ae04081509a9f10bc24d497b8a9615ca4bbc59312eb1d643f349698a964df249ac4cf0a85244607282ca919f06fc16448b78d9a1b0a44ec45f09d916d649a88cf12f619ac35785b5113a37bc361489d913a25a446785b912f522762f9889d12ea) (ReplayFast.packedGroup 6 0x42563d0936703224dac00480fa8f5322b429189210b0e01543d48fa5105a3f02456c52328791ea6490942b0b0e1ea445690951242136401187fb1ed9425645689210b0e13647d548ad886a161c04f808d00a642547d48f77089a4d2c4568faea12b04743d4858703f63db2720c0531f0220b47bb47a9813e02342c387a9089a248431f8e41105a424e0cd805303fd40a611387e49fb7008c00b92f901d1390604f808d0b0e1ea4226934b124250ac0298fd11f0222b62c685b127811e3634e83cb0f1a20a23d4c43512421ea4a158fca8f5310d444f8fa881d7094498a883d27321b6c979858f0b1202ec05e81db0c9603ac40f869710fd161e49090290f5220b43d49029086a3f6c1da83bb0b0e13dc34e882110521fa43b9879b0a6a13cc0fd94151c8241b49a5863f20ea424c71982bf171a0b14456509380a600dc84991f32406442c9fd83eb04aa055c02c91fd1b921bca849d083225a45141f584190b1a44f49cb835b07a64236383874aa10705f4128803702161f4402c82d30de61bd415d93250dd206c4a0881dca0eb014c8ef9225246e44648dc83eb0832097c91880670fc541b6029913f23fe042c831c157209f0974a354e41813e02342268e411d5707f49194e4180a647fc45cd13f27de1f422c3cfdb077640a421a809f011a014c2c3844d23fe07ec8e881fd2466094440e93ef1b0d207689f810b2341161e7ed83bb076a1ea481484351242009c00b85b112f2161ca0b858ba4c64d2c9344587883217d4490885507760ed4a0a8053072a16342c3858b1caa47fc8f993490c7a18fc1f586c323be47f41628255117220749fd887e903b014c885810322da055c7208eab054202f440e82ba9fb72484a15843500aa49b49a592712336015402991f904be44dc0858fda92ff16c4226489f924220b23f0c773057d1ea681484351242027c0468055113e430c226934b219250ac82790630b6e16c44b8897912fe1f843d483c506fa24f24bfc85500a60154845825f209a14d43f184f3082a181c4ac90c107c625fa831c03700a60154845825f209a430c34e88290f3614d408581571b1e1bcc37a8dc92706430403a905787de3f8a827c0552749227e21a889e9fd707ec83f4fe180a6423c128905120de217c7edc15728d536760fe90a2913f0eeca0a83b50f920c3486890b900a6423c828892109b2134440a810308f241bc83f8157285d1f2601380170cda0e246ce430d813e0234226934b2692227c0299089217e163412f84190c4e027401287c9216e0d6c18685bf0b82087484c47c980a6422431f909d217e097c04e802507de2e347f0831b042a4264111935f27d61f2244fc63f0c4e0fac1fb8b8d113e0c6c7ed489f80a642147ec831b00a6424c846809d004a08542ed90830446170444f4fdb9fb6415c8539075219e3fac128810b02ae019c208904580664cba7edc4191fb641b482790a11fca042c0ab80610066425a7edc58d04be106404e802500ce0d6c18685bf0b82085c8228fdb212a418c019810b02ae425e02c939f0e6940a621a809f013a023402a8053004a40a485790ab210e11341da862721520fac9a590ad216610441ad825f0b1a0c342df85c1043a425aa1ec921285540a649090290206130c26c93e2a877446c085917ca05310d4490809f011a014c814812510fe130489191e924a646140ab844d0c6a496c12f946aa05340a4a1bc92109a1509602a8053076a00e48f1911d22fe097c0ab80590de61bd46e49383248a0fbc03a902aa7e7491c9cdc3b5247940a621a941500a6009c0118017004a11e48a783b520523a5c92a91e72242460c91e8491091a055c1c488150ade15f48df93f30cd140a61da9415013e0234226934920524e6a40ac027002e20529cdc09f011a11341da8479004e005ca0b809f011a113402991e1223645f49a5863f02ae490c90b80590832097c2c6939f26d649be9cd800d074140a6019803724de3a34814863d028e1b0a937c027002e0e241fb8581201d453e23c941500aa491c88e917f24de453c05c816b03221be402c8033007240ac1fb9238a4df050c04f808d089a01547478b8c886b5054490805500a6009c0118017004a10d49378e8f1f4a478c88e924b07864edc92484d909a20e240818479092212348bf856f0afa16040ab8669237a4fce01b8d8f02fa1bcc37a93330dd203fc0d882d1056a0aca9d2c1fb20f949bea1293a5124213441e1809f0136147c93753a5a84a0f0c49093a5286e20b49f954398216462aa1bd3a5020650941e1843512420154a1b810709b244daa1bc435284a4e941e181031242015426c90c4a85b0154876810720d54e9623c9425077e10d421c8055004e005c9d2942d071250daa16d42d08f20efc02a9437a81244a401a80b3286e462aa16c47900aa014ca16910722d2422c01a80b3286f4c1c0b5542d8b020154a1690ed21fa363c37d876f00aa1f740fe9114a85b11e40b18055285a1bcc6c7938920f950d633986c6a8630f8c2eb53a5a84a0efc1e1843528624e92a19c2d504ba3902a18c47900aa009c00b811d24be466c1c48055226e055c02991f90b024734a17cd8f0de650b699982d501fd50ae26084b5127950a623c84d0a84f139c28e542580aa10d42988f509e8717cc0408404886b10e421a8f42a84716f40fe81fb0b0a3e547b2941d82fa)) (q (ReplayFast.packedGroup 6 0x14dc29e924b22724674761811d02164f7443586c306fa416a2d4c0550046005c9f99135023a03a48cc82c70216055c4b891ca8b17008424080bb0b0e01540298027002e162c2d485370a7240cc81b811d20ba0e242bf866d0d86050c8379247224245448f38063017220548df803702fa363c37993330dae0e340b5506f80aa0ee488e8157102a25c48de50378902161c05d85a90a7214dc0108055004e005c81b8f0120bb4edc91e5037817612042c385a90a6e14e4819858b206d416e2f78872a06f008402a8023002e4f74074866f058e1b0c2bf9055077244a481b91c4a0ab44ac8e3903782ae25c2819c02100aa009c00b87a91c820e2408e88b29c83460c1dc917e8f53462c1dc918e8b53008402a8027002e1ea42d491931c823c0645983889c8304748c345a98a7a16a2459c5ef1fb51ea62c580550046005c3d4924b227204740ab80e9058e25c48e747a98b160ee43d4853d116525fe0fe92269167008404e8023002e00944598eb1248204749ee80e90d860b1c1fc85f30bca472481b8857042e07f41138225241122ce0108027002e0e242f783f71fb604745f390328f5349948a08157102a25c48e9458b804201540138023002e040c2c5838901d219b42f792d70a7a14e42d4810b22720ee48a045a9a3460ee48ce458b80aa162c1dc94392251162e2c5912b0216463a2c5c537225e042c8c94589a47a14dc92044818176161c49089670b12120424f858b12c219d434b88210ee61f142d483b509b2127c49784770c920aec07288b28b53248424080bb105a161c49089670b162584240849f0cea1a5c40f92850b12014c7bb858d0d8d162e240849f0b12161c490884b0176027c0468027002e162c3d4882d1c823ca426884d9071211e47a681030b5211347d4840b28651ea605d85890902162c04f808d0f523e8c1d8897f1f51257e16286c2913f027c046897e8f531204490882d0175162e01380170b1e0ee404f808d00aa16c4226889f27e512062c485871242259c04f808d00a624bc25d858b1f0212047db83b106fa3f2c780895e8903014c2c3892112ce24bc25d858b1f023ccc2c4805506ea1a7441087c508ee113c240894309321a443d44f01889a4d2c2d493fd12c1162e2c3892112ce24bc25d85890772162c01380170712027c04680530b6e11344b291ff0d3a209c2d686ed12c21634315458b876a0ee404f808d00a6498c8f9858b1e0211322c4c5871242259c05d809f011a01542c4892f097641547e0925f077e0df49368fe912bd4156490805509a21364081811d1f4a4edc8a74899863622622c4c587017616244908967013e027402a8027002e24bc1c484bb20aa49242db85ad03fa259491686290c4649c282ac027002e0e24425805500a620b42688fa52766478c88e847922fe055c40a91bd1b1e1bcc2db85ad266625944b080ff086e4efa2c4c5870176009c00b8389013e023449085891fd316dc226458992ce0154923882d0b1249b27f0c05500a647e4a0291f686bb47341e191ca817702ec02a8f1106ba430ca04904d0b0e41ac0ab810b102a25c483e4f1990d6142c218c4f510dd0d7602a80bb1e22431c82684310a6e4314090810f078242d41ae886d094621aa1aec50b06b910c62c380bb0866027c046892112ce11342db85b112be25842188589897624ba218c92112ce19d434b88270f0e0f141be892e817702ec1da84310b121f2436c830c9e0316342d889608b130ee42c490ae8f530b54464458983fa3f84851443181760ed41dd83b90b0e10c42c487a920a242e4837815710be205483f89719296363a3d4c5372176414c838812102164ec401380170b1f16b41c44589a1a6415485e907307ee2f9c7f4443180a610c486a90d32122415485e84cb102a41cc1f590811b1e20fc6d390cd006e05f437a941b06b6417405c86da886311e4285843120a242e440a907f283641bc82d885f0172363c982816a886314dc85d835d87ee0626a0d814881773c3478c80bb031224842648f17076e0ecc1af8f1506ba3c3a0c4c5871e3202ec0c485891096040c23c80531e0e3bfc2188f15081650cc781458989960482218c10308f23b4c78141899e1a06241db83b31e2a3c3c1af835d10e2131c4b3435d8a160fac40a8f031e263c141fb941b00ce104477184311e01062623c80531e0e3bfc78b81890a1614dc78a840b28361f6c780418989b23c5a05dcf190f5202ec49093f709ae3c5a05dc0531e0e3bfc7868f0302ae24cc78b85371e2a502420583b10d5202ec1ca8481090a06241af835d0aeb01840338ee307e23c4a1afc0531e0e09440fe8f0a83133c5c78686a900a63c1c0be8189017a3c143f3881f0b0215d434b897086bb055c38940bd8312061c32540bb80a63c1c77f884712a2097416a936b27264d9c00880bb017a0e842c78589212d0b5e2c6825f26d64d9c1d0801106be0d749c982d705a6425e34b89798c96207a499c10d08fe21b23d4cf031e320484a1b81210a6e3c54a048027002e0e241d8840b099e127c0818eff12660e542d687a89267014c7838eff115b211ca1947a992f224cc4a48481090a11dc37786968b0f148c21a8587124222b43d48f1709b23c0c26881031e2a148c23c8ed39dfe055c04f808d089a014c78380551e2218fc9a58f0b1e363b4c20c858d212a0e8400680112911) (q (ReplayFast.packedGroup 6 0x7f4841922c9033120405d8101021a082c01080550782206491c81250b9d2066240810126f604341e0810100aa20648c5893b03fa36d249dc0552252014c3e891ee847700cc11d4819890202ec080810d041600842b681fb07ea0fdc3618819062a0c6c2e78027002e0e2449d8893061212ec450493b927612ec2dc8ec89277241413c893a9d93260c13c891a9d57015402991ad202e245e01b88b9844e3a5240cc05503fa445481191b7021e00cc3fb8d8e841701541058887103222e429d81fd245d22e602a81fd24560f0c916488787720eec443853b1d56494a443d25903fa48d2105c05304160ee41da83bb110e223492c926724ea450c0fd91d5234a0fdc01b8157072640f2446c53b117246823e8c2d50fa1221e900853b23fd082e02a80531032082c8fd853b1fc12066924924b078614ec923420b841609444438055103207ec8e6488982c651aa105c251110e1b4c02a820b1106466c08782d51b0d220e0be8882910f015489b9139078614ec89a420b84a21b2c36786d3010a221c19e820a910f0154443946d2335221e02a90ec8417245c48d93cb0ce6180c94386c6821b0404240805504160d040868fe11f7e3cb40fd8f6702fa151c36986cf03fa3d447cb833d110610dc48b410d868204347e5840b03f63db42a380531f0205f479986d303fa3d5c7ce888384a2055c16a833d03b6210c978410d8682014c1db8f7f1e6211fc2a386d30d9607f47aa8f9b021a220c19e891a910719cc9e5881f250a1b1c20c833d108650ca1a0c0551f4a3eac1db8fa884171204080820b00aa14ec1a08fa51e523eac7a6812527c224cc9a1887f097621aa3b4c6e90ed1162e2f686c28683120405d81010416162c02a8053068207ec7af88831f823ccc7c08f571eda3edc0ab804503fa3e7444392a30726051c77d439384a205f411387e500e60e4c38193a903b9221e0298f8104a201547e0809d004a0fb42f985e507f23f1c10b8efb08223b22441c58701761204080820b06823d7c0fd853b0b16027402a8025110e3cb47a88f671f62043402281fd1f2e223436185f30bca0fe410b8ef51112215c17f8882911b01540fe8f971e5a055c0a38ef51dd234d2443c3b31e563d3c7b2810d02ae07f47ca8f6925460c6c4438227028e3bca443c85706060bcc4468327110d3da60298f7904a23d9404e802507da17cc2f283f91f66085c7798411111200f43f24f5f80aa35546a483b31a8d3b2644487e48b17027c04d80550cbe195435784990a410d062b683f507ee0fac24080bb0202082c2c3805500a607ec2c58ec920664a8c1a081431f2e3dd47ce8f271f323cfc23f84110fb53b2619d82711d920c4c1254ec99dd2027402a8025042a21047648f011ede3d9c7908f6d1e8e3da40ab8f5f08224c427b7c03d0fd53d7e086815702ed3c060298251049e3dca764c05500a63bd47738ef71dca3b240ab841125d93ba604e8025043e08544448ee904423bb2441c88306120bcc4508887122719e447ad38d2599162e2b683f50902040410583eb00ee4a8c0fe81fb07ee111c2c548c7804e005c1c448898446089c7af4701929a242413c88968b17027c04e8027002e00941c4831b042a352c69687010b163bbc7b0870d844a3e1a380c889064622322c5c58b11ea0c8c48b458b84f2236448982030bf23e422b6c027002e19b41c4420b80aa3f3c7d68fc31daa4fb41db83b31f9a3ee40fd85430d721aec36986cf03fa24244a68f9f07ee09e412588968203120405d858b020214dc29e8fad1eb2082c0fe8f9e84173cd40ab811d0e1a356410585cf1f7215b4949420b8d5204740298f830e1a356404e80250b9e3ee42b686c3058a0c2c18d814705a23bf410a803f04163e3a2b6c0531f06094402a8fc3013a00941f685f30bca0fe47e482171dfa10447c7803f0477088c3f241018b1602ec02988c704763f347d68f831e6a102c08e86a903f613547b7847902fa4f247ac815703fa3e7c12881db0e9e4ea40c8936b0012040211dc0bb0902162c46380530a7215b41d8823b020604740c58f771e52350c7d18f4d0afe1b0c0a18f41017209741d88fa3275e014c7bb88151ec605f47948157081652241ca87128477009c00b87010476062c7808fa28e03014c01380170dca3c047bc45cf8afe3f6a11dc09f004e08ec2e78f8d1fb5173e000840b0afe3cac7a786a902ae173a11dc7010afe3cac7a781570d52102c11d8f8900ca173e2f785eb284508ee04e80250476085c2f085e30b9e508c0338fb2847717c42f6823b284601847794701813a00947ed86ad043a1aa4380813492bf008c00b866f01d11c064af81fd0e01257e0c280650816127c04f809b004e008c4af86e128a60a54971933b06b603aa4afd0370cde257a81bc023002e03a2819c09f004e3e36a2980768e0307ac69f857ba7ba1b0a2b6c4810176162c4638fa91e623d540ab86a9023a354438085390046005c9ee80e909aa1b0c160850b09221234334857b00a63dfc04f809d004e00942f985e527aa15b410b8fc50b0a3e342088257270d3b0e08e8fda918f3b0c2c580551f8602ec0298f7b1e5a0b5402a8fa5023a027c04d80530046005c290849101d20b0417288c309ea231a761c58b00aa02ec7d2811d09023f0c35485a98a1613522c5c4810176161c2c583b5077e0dd401080550b52) (ReplayFast.packedGroup 6 0x3c44030904d00a6422c04f808d089a1364268810308f21a9431f909e825f047441686a70b9d002602a800907ee04bc81580551f4a4ecc5f3412f80120fac1fa818b0ada043403984fb025e3c347948fa70906082c29e86c30b9e050c2658f4109de13944a0420b813e023422688150c7e424c7b1412f825e0024013801707d60e241fa818b0ada043403984fb041614f40f586c3072a120c0a1911f21b213bc27285ad12a5082e04f808d1fd107ae1f583f50ada14f436185cf0286132c277892b09ea2502097c00907ee0fac039809f011a014c8249087215a3f7c0b284830066205483d8393213618fc226811f27be21b46d3941b10de139482c400980e6014c0f58417025e3ea489091e702ca120c40a91bf2756460c01b80590de64c7499980ff02d6002400893bf074104be03981eb082e005c08684fb00aa014c01183b91e1a3ddc79493af102a120c7a683410a8a1aec351820b01d2135409782c88683062c7a68f2909064ebc0298f77082e0d0410585ce86833ca40298f770d461364105c103286507ae0398055248e45fc29580551f4a4ecc837917e825f199c32d849c821f0eec1d98fa2821b01cc27d8ed500a61204097810d021e07ac20b820b1f3a3ccc7c082510906211c0fd93911eda4bcc0be82d503b5082e0f584fb1daa0edc23d85411032250a0f5c05509f63b547df8fc11e5a149c23e85411285043e08684fb1daa01540f5820b078644d4087847d10da0c244a885410982250a105c0551fc213ec936922d226e103412881fb06ba15048cd852b10961f8a0f5c4fb1daa014c1dd83b923fe44fc919881d108104be24080730b0e0084105812f06820ed41dd894903d6242488c41eb80e60d0424085870042082c09783b50776252424183bb076a24ec01084fb1daa252c5c6894d03d636c4420810b2321252649d84fb1daa014c88591f31296120c4a4434180e612042c3820b025e008427d8ed500aa014c1a091f9220e392c1e0847d129647bc4a4cb8d12910d0603984810b0e082c02a8341226e44541e08251225207ec87e90ed07d600dc08b815b2266016495a86f2868301cc2408587041604bc01084fb1daa01541a08db5245a39e44a583f508fa1b0c31e894983d625321a0c58700aa0d0408793e8868309442c3807302ca51aa097c4fb1daa01540298341025e48b489b91f904a205948cd87a7821651aa097d34b09f63b541a0809f011a1134010809d004a0ed449d8b8d061a1e9c6b689490636051c10a8e75025e43ca73ac4fb1daa120c08588972012088c8b94d6d882e13ec76a80532216480c8b6848303f6095442387e3235d25261da84fb1daa2104484d0f3225a056c0fd83f722023fe401b83929083105c0b28483108e1a923d3c3b522f607ec83a46a584a21eaca4486f3000601621a0d3f711b212a4257830912cd082e2c3805500e60d0410592488683015403984fb1daa0eec1a0458780e613ec76a80550b0e01cc27d8ed50d4a21043d3847b11b11e9e02a87a6908313ec76a80551f823ccc20b81650906211c0298f811e6601547e0934b1fa24ff44a493f105ae2542352c48100e613ec02a86a51f3a3f0479984831daa2104484833d1ead1a9603984810d4925c636785428d4b13ec76a80550d4a3e5c796847d0a8601543698909067a3d42352c4fb1daa11ec2a186a512a212ec49541eb8866027c04e809b0ada0fd40fd83f70496225c4b886c31cea35b40f549718d4a1b4c4a8890924fa3b7c9e5494b8d76150a46cc09f011a11344a1862709824f9c4a848418da6150a40cc5291ea91e9e7968f5108fa14a44a1448180e613ec76a805503fa12042c3cfa51e523eac09289331e99120627d8ed500aa082c9248341a23a11f4087812510d9082e27d8ed50776448c241812527c621b2086c055068204341dd83b924a5043692481018786491a05dcebd077e3a92039c481020204343d383b9077601cc05d81fd24a502ee1da83bb1276082c010809d011a02ec1fa86c30c7e0c6c18a829c847716349cb40bb83fa48fa039c10d090204041058547020204343d383bb076a014c0399191225a47cc3e88db080e702ec2408101021a1e9c1dd823b00e643cc88c831b025f051c7fc80532216094404e802502860854870911102aa04ba039c101021a1e9c1dd858700e648748bd81fb0216055c4b891b880e7040408687a70776161c029807323d245b49fd81fb02ae25c48d742c592960162039c10d0f4e0eec08083eb058a0fdc10f881900e6019c81d42c5820204343d38481088e02ec0a38841058a231a468c1a5057e229e99b8578858b04343d383bb020202ec9ee8125058a0c542d685b905e63b2445382d511a1229e13c88a711b2243c9a092e09083210440cc25107760fac0399031201240ec0fd84110fc64042039c251077600cc0398703273e4ea402c93e3021607ec8b0817d072603bc0ed423b876a0eec49d820b0476206249dc56d1d5908ee1dd83b50042027402980250d860fd489691f31b620fb4128919124c2055c2f985e507f2104410b90350476485240cc3bb076a0ee40108ed724c615fc36147a789020404086820b0a8e04340808055103244dc8cd810b0b0e1e9c92f803900b2015489b919b02ae042c4a547a78202015440c9137021a466c02991f9249210cc1ba81fb078a47343d387e90ee6)))) (q (q (ReplayFast.packedGroup 6 0x59412b84130e25115e02a825103ba1d2c99292f327061bcc02c845721fa4e3c7fa4457a722042c2099196861b1ae427d854509b10b5e42a884d0d3a20842f287fd1bb221420ebc057001204340398055247242d40eb82d72316015491c90b5023a44a427d810b0a8a1b4c0fe8863067a488216bc05524ba047489487a90a56042c43841d78012015c02a9129021a462c0858433247242d408e849f078a1aa43c3887f0363209c34e405780120ed416b943b061a0b5c08183b9076a00240d882d7076a002402b904b021641a202bc10d061a14f416b805702060ed4010800900e6115c7ed810d076a002416b810b0d52014c8b380730906059420b849f07da4634033835b03fa075c8ba4457882e014c88290eb02b6115c1fc8ff303f607f487d83932225115e029910512be1b0c0a381fd02863fcc88990db00c209449ba430d85ae040c1da8009021a354ca1d42d787720ed403984170012043404f808d00aa014c2e7816509060c349f991e105ae11349a5863f26aa485c2c6926f0d490b5e02991e10906059420b849f088e115c26584cf129a211c420895105ae1a7476f862e861b01cc0868009076a0ee42e780530aea0474844830d099607f4420909c8aeb043400483b5077215d46a98447036306c485c46d983fa488a186c0210f920c3485c457580e6043400483b50772173c2418417013e023422b844d217200241da83b900e604342e7848309f621b424080210db215d222bc86d02ca127c29184c910fe21ac34e88210f8a11dc22b845301f61d3628487550e511b664af849f0d521d342c3887e8b9f008424f84fb013e023488d8dc32256412c354811d10fe173c226869d0a7a20843e286d90e9b047424f8023002e03a426a886b058212043468477089e19a236cc8b30b79173e08e8053220a111c31a91310b1a227c43b45758d5216f40fd8e8683630ee41da8009225648f401180170a4603a4163918f02164152097c2510b1a213c38940098012043403984fb00aa15d408e86a909aa04bc32f8655093904be004810d0aea047400b8027071201cc35484d5105a04bc24f85cf03d606c436c473582b6059478f46d98d9e1b4c0fe8023002e03a41638417013e02742d686230d8a014c7c28f371ee23e844418f5a868314243a68e5683d71b3c032806710aa214c422869d09ea208442487fd1c9a387442841b1825e0ee400485750046043400b811d01d20b1c013838900e613ec354882d03fa135423c81eb0a460ad42b7841700a61b640ad834100ae042c884911721fe09440be936b0e8e06c21a0c15b068205cc26d87390fae142236cc073025e04342ba8023002e002408e80e9058e13ec354882d0a46135423c81eb03fa1b641dc8417093e015402990f10f6e401c8bc816507e2075c1ad919e8db30ee420b805500a6018401980750dfe1c1439f86d921e21edc8bc915f0dd705941c946d980a6056c0b987ab0216442412891168aeb01cc097810d00121bac36c841706ea127c35487351e2a15d41e584470f0e209c34e8983041620547824735821a00243548073025e1bac39a848302ca105c24f805303fa200440c83f707e2423c85190cb00ce0d6c0eb481980a63f9c7ec8fdd07d63f947ea806702161a92400c4170e6a05940fe848300a6018440c83eb03f62004842906520f220740858d8f277e4e72400c03300c2014c461810b0d4a016483b88010de9230e02990610726417a40ed065214241e408587d511e6363a40cc81921451cd682883f71fa640fc0ad873503fa411a39aceff0066014c821839303f6410236cc6eb0db204bc2b6837500e61cd42418eff061a414239ac6eb0db201cc0978417001215b41ba810d093e014c39a86a9061a41448478165103a3f9c1f890cb06b607f4851806703af0944352936b0206015c9b380eb0742003c0eb9392903b1b642b68375061a20646ce43438686359240cc03300a6423c1c98fea8e6b105c78a8eff0aea0fac0b28f13013e023422680531e0e4d2c31f8f1b1e164b149b387348dd701cc097841700120ee446386eb0a563c0a375c5750b023c141af8eff02ca082c1aec6eb087d082e0298f0702fa0d7c77f81650e26189c04f809d0b0a17fc3118f1a825f0024086807300aa082c09790c306ba14ac835435d80aa3c4433886a9209a0594206805321160d749b5871527521d4c40c843f0c4e16f42c281fb03ba05f483e48198b0241f43f1906a8ddf1f8c83e467180a60154845825103fa427a1aec05500c2019c7f183f1218104be02a86f700120dd4086849f00e613ec08e85cf025e1a9c36986cf09aa0d746d3889d1c9a13a424e86710d1a1a44377869d12360c8c47d46ef9042209c3e287890dde2064322855308ee24da40cc5910d4618144be46ef921e23ac18e88cc86bb0024086811d00e613ec02a86f70b9e1a9c26a812f0d9e0dd424f835d12ae256449686730d32208441387c50f1211dc2278645093a1a344a986a38bfe16422c3c6ef0d39120602a86630cae12721aec10d0012015437b8017025e04742e786d3004603a427a890505d20c9c4614341886221aa105c0550dee00240868073041614f41a0811d0b9d0d0602a906b00aa3c44826810b02ca148c1fb8fe3006634f2105c0550dee0024086807307d604bc82690c102ca104c02a86f7025e0fdc7f186a900aa) (q (ReplayFast.packedGroup 6 0x113402b8009047e18fc3138111006a015402c86f50df64e0c3b780750fba408a11fc09f011a1c3422680570012044401a8017004a0fdc1f780590de61be439f81710f4608fc18c85b703a11e8e31f8035067a0154914806700aa014c8ee9115244246dc0598e8b25c91c3602b8009022200d4386875190261cf2386c52300ae0024088817280af01540048f2d0166015c7a8810502ae03ec9a2873d0e1a148c02a8f2d02ae04140b947138e7a05ca386c0551e5a002402b8f5102ae02cc08280fb268a1cf4390870d1f7e05cc21ac52b08691c369c180551e5a02cc0298f7b019e027401293bd0e023bd41fb83ef1f623ef402183550e1208547c5470980ca061436d4701807601d2377c12110d519c649784c1127918ee090887e80af01540048f2d00ae04147a840578012015402b85231ea2015479681570166014c7bd81730e7a4d146d5462f80761c6a2bdc30909a1015e02a8fa500ae0c2402a8f2d01d650a47e0410d83f6160a075c47d00e712a4257892112cd015e23c805527ee134c7e0400980aa01cc086805701d618ec004857b0c5e3c422bdc6a90c5e3bfc78184831da6040c26c4009813e03ac046863b089a015c004807300aa014c0c58d431e1a3e947bb8f291f46105c0b2848306a64d2c31f93551f2616341d087a50af63bc40a38b8c8c77015c00480550c763e947d183b11f5118ee00480570e0203ac317810c8c17015422bcf4f1eaa0ec47a842d787623dfa0ebcf9507623e6a075c05700120434039805503ae03ac16b8f511e9e115c0fe8f4a88af182c78f84831e061aa429e86710c7613ec2ba86c303f6051c77484568aeb094478f8735082e13ec360857507da16147a987a30fa9182e1d88f548af70184128871485af03ac02b8f4c81d7075c02b8009021a01cc02a80eb0316350c7868fa51f460ec41a98fa903ee0b5c778814704150b5e384803f00e907de02a8fa51e52120c20b809f013a1e941d085850b1a15ec7d740eb83ae015c004810d00e6015431d80eb1e2204749ee80551f620b5c77a803f0dee056c27d860b0a7a07dc361460b8a8a1ae420242d780aa3cb437b84fb028e082c2a28fbf0da610340fd81fd1ece220c7cb420b8a7a182a0fbc09d00aa00942f985e507da085c7de8f8b0826095c3f28223044a3e5c0fb8f6681d701cc27d805701d61ae42a2820b07f20b5c771420b821a0474004805700e6082c35484d5004613ec07586b90a8a026c1fc83ed029a369c96740eb80e619c4086800900ae082c31d86c30a7a1a9c24180ea8d4f3cac0f5c3b11e6103ae377807309f612040048057021a18ec33881d704161b0c29e87010046047400b80e9058e160c36786d30d4e105c0ad849f013a023420281eb07fa3d0c14e870d1f6a1d447b58f9b02fa0114075470d8762508a377c00900ae043431d80730ce2075c10586c30a7a1c0436786d3082e1bbc2024701a8123c52377c09d011a3d0c0a0829d0e021f6c79f467189f6027c04d8055004e008c32f86550d5e1b84a2992e3093a120c3e089408c77008c00b866f1a4a047407445cf9dbe18aa16bc10d0d520184086800900ae075c039815b06be105c24f82d71e1e04740fd81fd1eca3e540be803d27320e3c07542d780e60434004805703ae07ec1d8806102b6082c1af8483082e13ec04e802503fa0b5c69f90331f363d8429e817d0d8615d42f985e50b0a085c38982571f0d0b5e1a983b100c2105c0ad84fb013e027412887150f4a0e842c2858d0aea092c16b82271ed63dc42bdc6350c4515d635986b90d7a15145c68eda86bf3cac772803f03f607f479083931e4d082e10585751dfd082e0fd848309f61aec2a284170af607f41f785cf028e056c782835f1e163c4c033820b25d5173e04e8025043e051c7828f0b042a0884784457b8af607f4360809d004a3e547b08eef06360b5c10a870c8af73ba422b8f0f0aeb04749ee44578d820c6c16bc8970902160c449837d1135075e02b8009021a01cc02a80531ef63ddc7918f071ef2105c0b2811d07623dfc29e93dd00a634dc372809d004a1b0c0fd81fd0be617941fc8f5d1eea085c77580451e0240a202bc10d00aa014c010805703ae0efc16b91e32116441c8fb8e4b023a354c29e91690216115c36181fb03fa0fe475591dc88af04740298055063607ec0a381fd10ae46b480b822723b90b5e0eb803900ae043403982d708ae15d4291853d0af6056c2e78055061a44722e7c53d0a4601542e7830d2099173e0108ec28af7008402a906b22fe381c08e857a8aeb015c08685750b9e0154835862f823a354a2e7c05700aa45fa2bac45705ae075c01c8057021a01cc02a857527664d2ca12924c8aeb056c02a8575209a042c338934b2192106c02c86f3256a1eac860806120ad15d6010811d105a1a9c7ed445783ae0efc02b807300aa491c89a816503fa48ac1288055226a1e9c8cc430d82160b1216bc1d7077e015c039830d08ae0b5c0c2817d013a015401281fb0be6179410b91b288af015482690c307da19c4860906b00ce104c0fd86ee861b075c01c83bf00ae0024039809d00aa00949f9911d07da059492293b30be617940338413042e483412b932e85af0434354811d03ae00e402b849f00e6027402a802503f607f4186863b07da17cc2f785e507f2085c2de82d70b0a115c88a92072452) (ReplayFast.packedGroup 6 0x43c029863b0a6e132c2678181260e1e7c1fb91f4830303dc29b852302ae0024059805700a606048fa948b0f3d060607b85370a46055c24f80090166015c02983eb0ce2205469e9019203a4034208835b09061e7c4a887210e521a7438386db0f4a20841e9818303021f542718675280119c60308067203107de02b800901ee043c08181f70c7614d2005c15701664e2412886f3273e4ccc992816b072a0e44005463b8d5200d405980590de64ccca14816a810701840414535876a0ee401a80b300aa014c3d4916b0a6a401c03081fb22be020e0be80831b1e0e3474f45358a6a07ec8af453580a645ac01a817d07e2467c033835b1d3e4e22041c17d00c2363c3799333264a4b9407d838f010607720fbc103016600d402c86f32666148c02a80531b561c343db40f78012033c090853500ae07dc1dc83bb01ee014c8ff8009020e19c493a854700ae0ee41dd888d110d03de29a800903ee041c02b80b3019e0484338863b01ee3c6443640f780ae0e441ca8535001207dc08380cf024220fc1dd810f00a61bbc8b681fd22f64e2412886f3264a1eac07b81e08ddf148c01a870c8c77015c1dd83b524ce0fac1fb863a8ce313ec2418ed510d918ee02b8009006a0eec0878053240240f4939806106b64e2437992e503f6475229ac00903ee041c02b810f0a6a18ec27d84831daa19c4436463b8a6a07dc0048107019e248431d4535801207dc0838057076a0eec05980530a6a47cc9c486f3266636aa29ac09f011a14d4a0c844c8a6b00240fb810700ae0ee41dd810f00aa1bbc24a84fb0e261a74414879b0a691c4e438805323fe0bcc9f788c88ddf015c0fb83b907760ed49318027002e1bbc1ca8483090a1a5c414879b071214d42d689608a6b41b429a46ef801207dc08380cf08ff048443641f780ae07dc1d983b708fe3ed400481090dde1c4c013801727451c4e067863a8ddf07dc0048109019e12ec377447f801207dc23f80568ce30c244a8460f80aa125427d89210ce212d425d896688ff042423f83b30166033c02a812110da125427d87d70a161c4c7a7815701f64d1439e860e8e270fdca0d87128faf21c449084c110fd1c4e06781488c1f21ac25a817283ef0024059805703ee3d5c0ab860f08160e442088fcb01f63f1c39083eb27063edc021807507de3bea307c1f70012033c090883f1eae043c02b815700a63e04059809f013607f47ce82511cae522439f847909064fb428f85898a4605ca26bc1fd021d07de00481051ead075632c866705c9043e00480cf27be16240878fa900ae102c0048f290166033c08f8f4d107e055c21a81f7268a07b407d838d105e20fc79480b300a63ddc12881d51f261b7c02081f91ec507de79481570e25043e2c480531eee015c00480cf0fae043c7d18fab06a6135c3948191023e3d3441f860f0a6e07dc7d6460f9e52055c02b80531eee027c0468055089a4d2c9d693550832395a26bc58900ae1f5c0878fab00123ca405980cf023e3d340ab80fb08f2120c307892109ad1f5e00485891e52014c7bb805707ee3bc41f58fa708220d6c7a686fb80760184059815700ea1c0c37f93450dbe1eac0ea80f88c1f162479480570012033c08f8f4d126621b47d584830a6e3eb22c4c009006a01642c486f326661bd4004803500ae0eec0678053023e20fc3eb86fb230a448c8f483eb03da055c059925108220d6c30747d78012033c08f883f0de64ccc37a8057077200d402991832242479c0f68157016603ec1c683910c1f183c36d46fb8012033c08f93a70df21cfc29185370df643a4892815b02e51bee00480cf023e20fc379933300ae02cc37d91870f3f059424180fa8df7002405986f326661bd401a805700a605ac0f68157071a120c1c886db23d6183e0ea87aa8b131bcc999805707720ed41dd8009247e446c059860f0b1245f4241816a8c1f015c1da805323c20ee491e86fb0ede1bcc3cf9325013e02740468055004a11349a586270c7e4d5490b84190b1a095413e935f0c1e087c953920a8f231e4434e47a3806a1fca37ec22702fa0944402938f06761c0c3a393a9255a076c15a82d106150c36128888881d709e419f405780aa03ac8bf805703fa45da11fc163209d015e004805501d645fc02b805521da02cc067942d00a645a49c486f30dea1ba497f9383006a037411f9199061a462c1bb8075200607ec8ae92e500ce0fbc8cb430d80aa0fdc03a9002847f014c02a9169013a009c00b802508660efc3d48815071245742b7817d035e087c110821522e103ae0048057006a0154088823f0f4603ac0428157226a44541df8435271244a437a86f90dfa1ba439f875302f201540299107004e005c40a838921fa15bc0be843f04f206ba075c0570012044401a80550fae491c89a80b327121bcc18693330a4605ac23c80eb0af649b23ebc0570012044401a843505891e8e02b8009006a01543d1843503fa1f26386911c886b148c21a47a3847e01540fe92468af715ec269470d82ae0c3211fc159047d1bde04f808d27a108fe02b80090e1a08fc3d186f70f4d1f0603a93ff27111e9e06781508def027c046844d022201541fb83ef0dee19ac6e28ea51d720f040338ec109a218fc31a84791cf23b1c20a86a48def015437b8b8c8f47027c046844d00aa1bdc0298e4b171908fe04f808d0e1a))) (q (ReplayFast.packedGroup 6 0x840048085020e20fc02b83b5002a03dc08780530a4614dc0868157030247d400581828303148c0048085020e015c01080b3082e120c3cf872910d61d540fb410d80a6464c8b38165082e120c0fe86a522e9021600a802101ee0024059810f00ae014c04281050b861aa46a988ef052a14f429b8f591a5e3d3c0fe8f4909020d4c0218f4b0aea094436181d7088e04340c042958012005404281050c1502f6328864d0939021601080f7021e354c01080f7021e0214354887e810b008407b869509aa008400a80090166015c43580850762102c27a84790a4621bc2858fb902ca1d343cf408581ee127c01080150d3a209c3c388210ee6207c004886b107e02cc02b805307960d4c021846d06fa21cc33685ef0ce602f43728f7f072214dc04240bd817a1b8c0c88daa810b120414a8582802b008407b849f021e00241ba80150d520214082887f0f1a0214004803501ee043c3548021020a055c05984d508f23aba042c027002e163c07b810f0d5200541ba8021093e015c004808510fe4ec443b86750d2e209c3c383cb09b214d443583eb1b4e10c2042c053020e3d247aa83f703fa3b9c7a5803b01090a560cd810f0586216a0fbc4f50a11062637886c6810700ec69e401581ee043c354802100120054082843502ae02cc26a847911cd00560418057004203dc087800907723b9c1f880531e921aa426a8479002906060298f490b7a16140fd81811e8d021e3a581dc8107015c01080f70012020c08740858c7a05f4128938f07261c0c07782e2810700ec03883b90866014c6a986a9102a13547a48f47010614e40fe8f590dd63d2a041c0cf0a8a142c0c440218012015c07b810f00420214041808703ee01c4219857f080107de02b8009021e03dc0108083010a021c02981f71e923df421a8067052a07f47ba429580a63d240818253052907de0048057021e03dc0108083010a021c05981f71ea60054033835b102a07f41ca8f471e9601040be82511b4507de04180f703ee002402b810f0042021404384330afe10042658523081601dc2b68103115a120c1d0829500ce018c7e48f450a720514361429582ae02cc14a43a180ae002407b849f0206043c0108083010a021c20581f70996133c456848502ae148c128825f04ae0e843a081728743015c291840b00121d4c21f83a1019e18b4406875f04564ef445043a19dc21a5a0fbc0570012043c07b802101060214043840b020607dc23c8015086a212ca194015881602cc04f809d1ea6019c1ad88151e8e01040be80150f4a08dc96283a107aa3d6c2c285bf0c4907de07b857b021d06060be8da2810f040c02981f703023dfc0438f54830307dc08181fd007602cc02981811e92055c69e84f70e35060601d80871e963d4c128818102ca3d6429b892109a211e43f9879d258a4d2c7ad41818076018405987f30301021e01d80610166055c043807483ef040c059809f0136014c0fb83f71dee3b9c775806708220d6c0ab81fd1dde0944306818108f2120c3838efd07a614dc26d851883ef3d540fb81fd1f3507de0ab8fc50822019c0298f7f020602cc128860d03ee11e42418589286d021626b8084810f1c0c9c19345030203ec043838d0df5021604183f101ee0fac0108057004e005c04280611df23b9c21a884b09960e2442383950b5a213a042c08307e20fac010810f00ae00240428f551e963b9c20584e302ca05747ac8f3909ce506a271c03b00a63d2412887e5044e18f2042c08307e20fac0108103001202cc02b805302ae021477c8eeb1dde10d4128829583ee05ca042c1570042040c00480b300ae014c01d87011a7a4e0c21a81811efe09447cd4083804203dc08781030012015c26b8083052a02cc27183530c76021c0428419082e07dc37787251eb619c47ac46ef9f423e7c338c5372695138e05980531ef23d3c7ca825102ae0cf4271463b8166014c021863b1e9236ac39086db02fa18f60fd8f468c77010c05980530c763dd46d587210db605f40fd8f608c77055c05986a9067a094c30681f708f205dc29184d08c1b055ca444295813e009c033860d28a60a52306c60d03ae019c04f808d07de0fe46a686c3041618f4226460d83ae019c030809f011a34843068ef7171a0fb422683918a7a1b0a0ebc06100ca027401281d71dda0c6c10a41d780c6019c0a283ef1e89060639081812629020e02b802109ae075c08780090722020c128860b02060c0c0ab80b31086138e0fb81708723008426b805703ae0cf430542d7a7f21d6c97341f78e7a1ce49a287ab03030e4407d408380a60b5c7bc402181ee043c081805700120ed40fb818101060fdc01081fd22e90086029802107ee459c70180b3013e02349c482510de64ccc3cf91930a6e11349a583ef171a46548c681451b9205748a540838302002401a810f0206014c0418fff03f6455c0fe88b922c5020e0c081f7021e015c004808307d6040c01a80b327121bcc271900503f6019c1ad92e51ff9138e9c487a30de9020e0c08057076a002401a810f020602cc800808303f6456a0c0c1f700ae0ed4004810301ee043c0c0800b09c600d498380b30f3e05ac490942889c7055c01a81030166148c29b84e31a7a4c1c3cf81fd204d060e0ab80b32916060a271c3f7260e060e3cf897e830307dc02b83b5001200d408180f70166) (q (ReplayFast.packedGroup 6 0x37823dbc02d003e03a23dac4f318551e9633586cb0d851e8e23080308e27111c3678712802b154c33a80148f371e643f74791a7ae4b649e5478d843a00bc9ea43538cea0d4c9ac47558e6a19c633888388ea712dc25d8c8e8e9b12dc25d8c90886319cc21887fe8e8f1ff43a0c80d0c551cd633d85ff0d8d1cbe66685ff198d1cb614d82be8e5317e43028c9a860f0c1c1a447238bf21814685471b8bf218146644713851e190237fc4ab098231b237dc791067d1bde3f088208de3118c33446efa54a3eaa375c4f519cd1ba63678544813b19343614025804a027410e46e78cd622da372cde1155e4f3a371c3950b2117362a986050b991b862fc81888dbb0c8c60446d98516092a11ac23519391a9e02784048d470e1c0e685828ce3208c9e5463d8c8e0aea31dc3870809189617782da8c3f12d425b8c968c3b0df4948461b8ce64a32307c77927ad182e6ea8e1c8b87002448f44a1896a12dc2508c828b170a341254589896a12dc584457f8bca38ea2bdc67b0d450d3612e834c852b19dc14a412f881204ba07bc16901ed15d618c891088db018c35686af00ce37a495c8de700ca3774a038ddb289a37c432e865508d915b62f18e168a6b1b2c9a144e3860e4bba26bc5d10e5d09a61348722895b16c41d44485890223a2009c58d0025120603180651bc111fe217847b84d6029a236c58d0b4e16d221fc42b091e370221ac1a5045910c64118698874337640d28de510050e4e45884f5115d0e3ea428001001a25121afc01b005a0e221a9cdd50d350b8e3188edf0d390b1633382e0858710a413585d30c3d004e00986e6852b129422884888477419c7d542358bfe17e464c41f780663a5207fd30b01fd075e0be825d03b5064e2b38030831319cc0c4418386c21c9a0c0c6d10c8104be1aa83d2821f16743ef410d83261cb207bc427284d02362f2856907c2175a042c31b0d9e162a039c61b014a187202bc54b12f617fc4bb403b894e12b42598cbc804319d42a593770d3100564bc8698801716347624009802a002c02b8009021e00841dd81fd223200d487981111b59009e35d815080431b840678d291e660edc1d98f311e560fd41fb81fd1dca3c9c01080271daa3cd423d803b12a21b2c36181fb1e42089c18d889680773ccc263847e804f3ccc69486e1019e4a8c0908f1f03f6044c79082270636215a010c60f11b211ec03940158016015c0138021002a3c7c1da81830dc2027c04693d1077243c200ac021004e002c08780570012021401a83b5077204440c1801500761f047fb4015876a060c370809f011a4f4408883b9013e026c029801522120fc40fe913b222e019c208835b04a24e2437987970f560f4c0ad84db0a3a4502042c00b00a63c8c0878057004e00840428f3103fa3c9c12884351096102c04f809d01ee25943148f3703f6188c79081590b0a507207bc84b0c4e05641ae40859a5200ee37086f68043009c005810f00ae002404f809b00a600841ba83b500861a9c7918f1f03fa4d2c7938f3704a2106401d814507de3c7479780b502aa1b7427284db0a3a3cd201dc0531e4607f479382511e3e04343608ee508064dd407b8f1d0e6a506c2738f348043043c013800b00ae002404e8053004a00847918f1f021a3cac0428f3107ee0fac7728f2f007610441ad80750dfe1e5c1e983d509b616fca0d8f1d26ea095c10e8f24810b002c0298f23021e015c004840b03f63c84020817d03fa3c9c1288085025e3b92042c435044e2262010c0cf006a0ee404281fb21fe43c442f8d8f0de61bd49c18021264a014c884817d04a207741c7938f1fee051486f8063016a4b92042c035013e0234029844d0c4e02141fb818121ca3fb40fe81fb21ce438c11382511cfa4e3a0c0c3f703f64d2c0c08111006a014c02c86f30dea4c949c180751fe208ec7fd4181822200d43e08fee810b027402990eb220a04440fe934b222644c412893890b1a1bcc992935f272e443411a90fa804f002c08780570012009c0c08084830715b46e141818a6e06040ac816721e906061da80350a6e014c0c090eb21ca43d41fb81fd082e3fb4873806104a24c549c181fb271e438a0c0c111006a148c1624085804e14dc00586e1021e015c0048d291e6a1cd404283910306075c0c08ee48307105c1fb81451e560fbc78e83531e5e02d427283d30f6a04c20c0c00b004e015c08785371e6a1cd420b8009007603de0298f2303fa3c9c128931527064e3c0fd8f20810b14dc79a873500a63c8c1fa83f906bd009e0058057002a15fc005808500ae00542b686e11e62043c00481fd1e4e014c79181fb1e4205f407b86c3008209442058027002e04bc772822707124e3c2b787030e8e06ba097c10d028a3c741f880b51e5e3c7c1ad8155262d043604e802500ca01847928ee50472085207bc40b00a63c8c36786d30a723c7c79a873501ee16149cc833d108503de0298f23013e0274311812f1e6d021602b800b002a043c00480cf013a014c0138017004a00d41dc910921e2217c1c488150ade43fc0be8d8f0de61bd43cb93830dd201d40d78ff7043e07f41f8911722760884208835b07aa4a9c887402183fa445a00ac6a7076a0ee4895400b80ae015400a8085076a00843d4810f00ae02141da83b9002a008402991f10012041c00586d88043008407b810f1aa6) (ReplayFast.packedGroup 6 0x32ce7cd9223076a48aa44bce411e99114e229889719653c4e09c84ec9e1f2d745b084b716d506f60de8f011e1d3c463478cd70cd124be777892e9e1f0384165491b86462cd2427c84f1869244648d89109e1713045e24f09a43a470411092109e0f177430a82149e0b03840184f03950a12dc53f4f0185560ab40184cd7855e335a546ca8d156e12d454e4cd7856200c2637ccd713ea13146374cd7897e12dc4fc4cbd8d8e19ec607894386463192497cbc3065e2d6a280c50119ad130e4a1892f098632f277fc69108c60ac4334445988b2140c96a4efd89f619c277cc08108013bde7d581f72061315e07282ce98370c8c1938b38927b24f45bd493b9276309461a84b518ad24ee49d84bb096e306a77ac9ab0a0626a2779d21d067a4612778cbb3065e2d2a777c32706462d1a776c13909e13bae19188dc818b031406386689bcb19cc6f24ee985460a8459e4ee7a64e4f2a772c46709d93b6e560832f15a92cb658c84f7165919c633894349dab179c35692b0990b31cc27a8c8481eb03d41a54a1b8966283a258c4b1143612f42538c829da7269c764c4c715f911be339846f113d3b1676284bb097e263a762ca7f098e2642501c4bb098e280a761cc17095e309a757c3ed0d8532a625184bd135112c66548a11096231da50dca010946286a453c8a705713aae8958f2b077244a274fcb5713e203cc61e411b876a046a74ac201079a172a745c1e505c13a1e1b083aa9cfb15342e24e7585f2382a730c0f32245396e13c8df09c7713d45554e1789ea2c826f8c5f91dc24b42371c5f70dc51d063f487409bd313d4538484189f621026f3c2f50a69379633e867f170d377617e83489bb7024c290445388a611646544dd18892110c0534dc18d1a19a40c9c565032536d633888fa836306c42b94db189ee32b26d1ce5b24fd10f6150843c9b3b06d40e280309adb0c0c7054d658bd610126a9cd0709ee33120d8c76d03611fce3f9872c9a17342c34e42d7849e0b5a688c6971a174a2c98c4ced8b663422675cceb19d921ce06c887299d713d465d4cdb8a9a114432587e70ee249fc23a82bc954f2a9c27a8a92995707bc1704ca180fe054264dc4f71981326615080d9057520d6025883482df09e40b7478f8f1e03aa64bc3750aed2a4627984f7152110f60d2843c8e5b15342e3422d834a1cb41164c9380fe05325c4c1a5281608b43b287f0961b13dc586492d89ee24b25b7c1a5269d02fe05f8630962b13dc58a492989ee24a258ec01d005603a2586c4f319552c262138518955f052c0a68047808e03a237fc6770dfd284e049851e9193232465c44c3898631da3c9c6ed0f2515d617f857493070bec2ba497f8bf223ba4bec3cd06ea0ff24bcc67b18f925de13c862c90171d6440549678bf219fc36349658bf209e447749618402171a4afc8eb1dbe4b823abc12902951b7e0bf86df0eae4fe24acc18d042d255e181812682df05bc19f49538bf218aa4a1c943125d254625b84bb097e27e24a6d0130d3110f621e82b8913713d427b8b8890ff21fc44d494b8cf219d45ba463b8bde01fc31d49498aa618142e34943897212f4649494183f607e4132493d973612d45b545878b0e11da49dc93b185516262c48b09165a12d458c4589927a16242608afc927b2c0c25d8b0e9277130460b493796e212ec5b0493389ee13d4621492f944a280425a8a10811701a4037808b01324c4a495c92b10ee24a62798b0c8dff154c2fb886e8953002443344a19252128437f84a8925b13cc658403b9252128448d8a11007632a2494c92f125a24a2497cca1197a12bc637492d894a12ec63c492b90ee2c3a494cc930946336a254cca9095231da493c561036e160a41fc83f09ee170a490c5530bee171a48fc1fb023d246e26284ab098227da488c9110966131c63c491193f212bc509490f8cf219dc5a64815902a100a484c4030156113210bc263042d241606e930102e5240633992dc91f717e4a1a45cf8b9e4b42137c68f04dd23ce281943491df3b849e548eb8bfe18aa473c42d074d236628186c68e5b1cb43b048cd8bea18b2463c8c7119313dc2798cae918f223465c48c3a8164d4493e48b9872a15ea45bc1a510af19cc42b481990320afa42bc8572795159e34785670cd113fe28184ff19b522ce9458696915b0a9415d48a196de13cc5b8489fa51e4d8a3dac7b51851226e65984f31979226665584f31969225e2288cd69127036437b488d89ea13dc6754889888e1ba2443c04f0711220e302867b0d8d21fe27b84f519dd21de27a84f7163921ce25e8e6090df0e54257886f0d3521c63ac881e90df209c3c4859090db06942a5933906e121ae0d288638a9619d4946485f85421a0c325485b8aa61814371485790421dcc15c86472519215699b82be90a7153430d48518d1e0b82427c4f718ad213627b8d1083030a640c0426f83d209ba425c1a50a960a8472d8576909306941b8c2a105710dbe1b78370908f069415f48458aa618142e2484383364a32420c4330a7d20fe0048926905b10742264823a7ae0aec1508b3e8db30c4c36c481d8d3a20843b993d705760a845a146f78dee1a6a40cd2d90d3920569ea841d0809204e3398dd090030bb416d47f38ffe1eb49b147db801224a23ebc00912011f56015802d043a02949ea478d8142028c3c647c18252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc02e50758b3a4a8213ec24f04f911061e1852708820172839c55d0b0541c61b0810e82ef0cf40bb4fd5815a3f5228cc4210a6e14627eec5e51b713f66207826126d53f5e2ce8e7a9fab099c9da4117822e016a7e9d095073103fe16a80ff03c13b8e1d88d409b0f16143114c6f9dc63f4c637810b1fa931be6378fd905aa09747ea87d11b0e3f5c0fc8fdc9fbf18e42264fcba5d208727dbc15904a61eaa1b4c3690e4d3a464038e90801f003c0ed427d844209f2637c1f51fbd166e2cd931e940f281c7db83b924c5281e1d883b51f95130e261895198de254426384c1140d32d625f84c519691b7636e8c5ea0df30b41918bdaa0db41b45a9832f177541b6193906b86462cfa7fbcff7064e0c8c5a04f3f9e7e28fc1978a54a0d32d444cac32f177112e64ca84b8a0cf50ec7d15047a08e3b5a1a6c17d069904ce0248132a0cb0d8c1c45061a9124254008c011073124f649e89b8a0bf2b2c52481a51725417619183271679416e28e932b014d246e193891a92f319f44bc5059803a415e01783889a97352c2ed408b8bde022a71bc6d11c6d177e04c809700de01b42ef4dfd8e0e0f4a159c02f005a0aca012c249049600946fe505591664d8a733c40508020dd41e68e66a0a70f6c28684ea850b17cc14282911ba20f6c20050518d5e2fca827c06d00de34b2826c66d0c9e193433585bd03e6169a825c3b91c5141262d385bc871f102c1c740fb8166059407d504787723b02764c7e91cbe504a0c3c17d030e0ae26f5c679271a0dc2662c647057104262388cc50cd619bc08489a71d922c62084ccc5019e04243358a110cda282435f88b71bd62642084c109022a34a2821d2fd0ae141060d29402a07f0f041e18ea8a07b097c1288e88a06f05f481ac25103b940ae9c18700a05301240a8502783f6350a811c1631e45341e6838ea50776351a683c3b307823522662c49f019e048230fccc50c3e341a645c4bb204531c6645861f18e1408e2608cb4826719b4099501f8d1e0b9280ec2a304060c3a80cc5630bb125362a985f71299374e1828dd2a02f09c473a5013891e1c42808c42f084e36e25deca7718c2080c5de41ab849e05fc01b822104f61da40d54805867a094c4024d719ae2363a806c6af0d85241605981571209401e9b284bb1165400e2fc85c6a0031d2c9c1808889db030c06384ec9fff0ba46be4ffd888e0ff27fdc6111b71078612e81e0858b19641624ff7977a0cbc5aa40138832004a7fac41f07593e0e7c186309fe702e407d4751a5d208520bcc75102f13fc62c08fe49ae335c413d439b86b610441cd4fef879a13aa51dca3b27ae299a12bc17f04420eba043c257010d3fae032824f04424bb27f4c58502fa0772384c31b0bce1e92212c6cb0a8d0d1621283690689021e3848086879f17b41e74fe781b24ee26b6c3151ad93f9602781d09fc703140744ab78cea181436349959fc6265425b899089732a7455b84b9133d3f8e26284bf15253f8635685e50dcd3f6e2fc874126313f3e2ff897b0fd23f3640693569f9318ac9a885709f8f2fe41978b929b5f36bc4774fc583a60b727e1c78910753ece1888fb287cf0f9c2754fbd83464f3a7dcc2ef04c93ece1738d7c9f5b10349764e758a9a1db43c58e750ae53e862fc834b04e223ba3a3c7470b893e7e0278f24989f313c27b8c2c9f3710441ad83989f3302d40aa8130832f086410a81970bad3e46294815b27091c6601a87189f1f0b548f441d983b2164a7c5d12527b63eb27c4c5250c55121e22884869f0f16340c44f85860604927c1cedf0d313e0602986650cae0b827bec2a30c953dd67bb858d1f4939d6396819b0402090a6d7c271068d07c60be81f103ad0c1e366830680af19ec02b431f820a0c7a65cc0811b5d315e18c8c56928b0c4473a49358da61512351c5f30d4520262f2935c8e9f1b2c49a42f78d161b2c17b8cb8841b04244044205840a083218fc1571e4505ae1df831e800b1d3c37c8059000a0772001c10b27420ee40c8816b0022000c4a24f7380c64afa148c291050a029a7b8c31506953dbe26a8e9a919f0c5c4674cb9899e1aaa639c5f3252d1d4e3a98c73098232e27b4c049009a0522050c0a1014618827b0c5d904d2169a7afc06900de100a7adc06b00de13c27acc32315ad06662b081b703ca0abc0cc4f558cca195c16f4f5383ca06624dbc31502a124f619189b68a2713ac278851302d2029a49bc93712791fe60a8814d01861fe2280c04d01d113fe09d80df029d073e27f850119dd026e03592cf013600c20dec1cf03793d2e18c8151029a03847a54229840608a2761cec3094a12ec60c489d8a1622727a8d37d0b8d3d3e28585428de31a343784f4b80d600c27a2c4f7156d3d06902901f23613c960378f249e631abc7984f3f864e0c8c51e4f3199ae3cc279bca6d09ee29ca79ac4210a3d173610185cc9dcb04ec7724f3384c60862798c45f26e13cbe13182670bb13cae13182149e4f063410d4f0fa06605340a8806b1e1e030c02680771e4b0d8c0184f0b9e162f2c25d8bd89e1712dc7854f179e3a41c478b810b20a53c8e05980fa9e3f12dc4e84f1d9e3a3ccc08890f29e3b04140838f569e1f00bc01586af259e028c7c64937926e13047874ddb811e376a0dec31903793c6e0a081269e3310ac1d44f1585524dc2720c3df07f9) (ReplayFast.packedGroup 6 0x3bc1cc4055907e3e048a287db1c2a3e04092849f25a245a408f80cf0b861f5c18a82990da640cc41088270fd21f14376889108ee19142288571128e01542d24891904e1bb441087d7051623341be88ab21362242466c7d7062a0a64369903300aa1b0c2f787d70da625b42f28fa112d5015613880550cda4134466896c9c2b1f5c41f84cb1f090bee17d8e149f030c0c3eb49f79f0227da8b4c7db22d223763eb80090b860c0c17682f90952230445584bf0cf2036496f88dca2d320fc3eb91438da6449618a834e9c6f036496f49f78fae40cc02982e7058a27da08cc5eb1c6d03be077912502b604621ccc5231f16105c1cc50dd876a46626a0c2030fe51f6626781248a13040c011801701d2450a22ac5f712ed0e6627a85090fb24d9c6a0839908aa11da775c06700c643723ebc7d700123baa8b3c1fb22c707f48ab515f8cea457a8b0c28f22ad457e2fb8ae2a2bb425c966515b84e2455e18d8081229f17cc125514b823a4ef28a2c0e5023d217602982d505b621727c7cf8f2245450e08f93df095145062a584510d020df4821513b8a960e542b889750af53e0e2198f82a0c3428c3318e0ea0930dd423b475183de41222eec5d70bba09ac3a8500f82ce0d022fdc5fb086e18aa689c6b70a7d08a63b282289977344c3a68cba99d308848074cb799d213d465b4fd39d8631042518c34801b41840068fd29d7f1c1c75f5139865e2f0289bc6af0cd244ce2338465006144c62ae9101a20231b2897c69910421ff457182210b8d253633a894ca25b19d4571512b984644a61918bd284130cf410451278bce15ac10885d8a1af058c0af815921ad447e3918d0ea233041c8224a1b894a286a066c467019911fe036847ea22f023c051844c9bab4b846ea8920950b12ec25b8a84892f117c24b511587ca4452259c4b3222e272c25289bea22f129c25f8b86896726f45b684b316f5445628684eea22702b42264def85d237ba888c169084e4b8c0169452a21f0dd4841c1c321053d4e108856b1ea544361f18fdca21317d4851460f8c1e1fc23e6cde10f9a1a5a882c6bb083e4b2a880c6191b71349e0278d26a1ff06cc0e08030a1cb0c9c55fc323157d437e3bf830e81ff058c07f505185464d3a7fec2f525ed18be059862e84b3097412c91d89ff7196c32986610cce3f2a7f9c15502e53f7e33d90e49ba70c4c6e94fc1882250821b6c64f06d93efe0568fde9dc7102c7714639815a18e2384c5eb1ff90f3e356870885270a4c1e74fb5806601727a7c6ad20a132f62f08ffa85c350d465e420d81660832158c2b105c13c1e2f08f069e1f19dc43746b58d6a3c3a78ac6bb1e9d27de3378f14896327dc2584567855e159a7d8c7110306100223dc5d70bba10b423d4b0989ce2c226d5c3090a6905760ae8ff2801f4d149d4800f1b553b860b1883c940f3b8450383bb076e0ecc7da4ee19dc23ec41e083bd1f7d3ec692e83c31f613b867e0925e9b7b36f4923436d8cae199432e836c97cb1b3486f460184ee1804316463184e210cc3184b29828a100258ac31517c92b3e5678b1516512bde178908e95c73b8434c4621885e18823abc0cf0ead2b3e5718323065e2bdc56790fd85da423a85bc2f3216d43ee08190c8a1eb07a440050f38ff2092a727c305211d1a1e3438e4e81e303c407693169cc312cc7304fc19f8249b282bc04f20ae074268fc3890092100268ec43924ed346e68d8d1d0c0a347a68dc5f90bfe346a875d189224e042c7d750e78bde0f7c1c28402a08b01848224fdf88463f7a872c5530c0a164a289c51307ca029c7e4c5151e253f0e2a587351f8615ea3a0c5f90e824d8a636c5dd0bae09ac3114a038bfe3f224fbc9f7095e280a4fbc9f7096612fc63649f793ea12944fb50e3809a0e22870c2a3057935f642a897a85d74594881810b1eed06161758d7c810f061404350df86220bf4164865b0d55436e2ff88eea0e7178c83950d9854e5002552c7b10af52a8e55285bb1545426e0d2909a998b06943f48773198a15ca86ad07d0cc638aa869d3290ffd434626692f685130a243688f709a57137469550cf97c613dc60050cd99a213dc68940038816000a865c15702e5229e15188a69bbb1b341888ddc9d7f105475f50c9809a1edc1c4422380e2088c7a050c781ce03840c950c5809a34c2861c0491a6143062fc872c97cb0bbc1a4411382262f9498088308e3302d438c4ecd88263b3285fc251265d1e8e1018920818f031c3d150bd85e642ee0f382da86db0db41d550b98d9e39b285bc1e905b542d660d8b4ca15b17741f88248a14f143c78950a38bca50c2850c8b30af1427e0178215043609ac0464ebb807e3aea84ec2ff18ad426e3f4877326da15ca84cc5eb1c7939b63568e6c8c2718543095097819e4ef218bc317037e3ffa84ac6b90d820d1a584c1691611424e0b492cea1230e542cb508f8da64c227e0ca07077e3f02845ce0b0b7942262b1855d0b792a0e54284f315053f262a58fc887d30fa415c50858bee18aa841c5f10b0542061ba83cd197141fe2f2868d0cb238ac70781392022147a83ec3e31abd3be62f98ef8839f073c363507b881a059c3d54e05862a381249ec93d064e07b619789cc83c30b540f6930b03c118e6133863905393afe1aa8ebe885301cc31184290bb941e61ee8fdc815f09c405750778072)) (q (ReplayFast.packedGroup 6 0x1fa49b28b7089c312ec263816f937a0cbc4e840cd9b721a3434a84d9019a0be499891d9005e0e8c06340cd86321a5426c84c30d1a2f2c97d816f08be033415591d30746005c65089f6819b1abc18c92fb0cde19a42b28f01059a03344a842cf838a0134167416f91362a4433c8697104220ac3f4877f0ffa1e5461488c726ca13845d989d102de2f62614cc4f063a2fe42798bee88b7039422d44b389662f5e9e38b42896719cc34a84b30d2e20843fe8e5b1666426c5a94b71864e47324b2c96516951386153831d04060c3c2708c2891932dc44de8b4b02de290a446ca91119222341018bec9193232410188a197ae13cc5ec489b91362282801c6790d2e20843fe8d110a9a37c4801832f04ad47ee1978bde9f9b17e47e651f58bf225da717c673113d2e4e5bb8ac51486407459b477b972613dc5b9445b8606047a16cc77b01e60b640be825d03ba1d2c36d855708b6192a063d1d305f24adc71781c5018d47ce5cc84f716f147c61978be0a3ab142c8ea4cb585f2423a44ec13b1139286e50d8ca7097e28625beccb5096e13144de44ab89562df45b844ab896e12ac5b651df959612dc56251dd9386472e19389ec96fb12945be4e058cea472a65ac9c1097e2dc250fccb5143d17a62f4866d1c0907b60f689b8a3b347440e281b5239d2e5e5cb84f716ed475622f849c818f031c24c51d38cce12628e8c3191b2a0b3c07389f6a39f0c6400b89f7059547361978bb2a39719dc33c8b80a393070c8ab51c796ea13dc5ca51c59742301c18e8c5ca373071c84e506ba0d62d4a8dbc4fb086615022bac66f0aea0c643309098a3670cbc5ed4823959a270c5b980d9104546c633c82a1267d46be66184f71a0946b626384bb14112a9e049829c95232a4455351a595ca468e1918af88b93080c80e93810b9146863699292a33f071c7ff519d85da0a2c8a1519997c213d45fa5197839206dc0184fef908a3bfe27d8fee9977130465d4e3d863238f2225c66d0d5a157477f4445889611140535195a58e03126d8c4f31b61287e50f84b714111e6e3cd8576964f2c9c27b8b12a2f7314427b8c2e9a0345ec6804fc988be3f220cbc1970bb5147604780930a39284e0478a12a3270d84473451f8a3e05a427850c387fa430c2004bed89ea13dc5f6518f897e12ec4d25065a0ca2c928c6cb1709ee2caa8c5cc3309ee3152066c13b019945ee27b8cbea0cb13dc5884dc1888e455c77c8f43009e4192648cc9109ee31d2230c4611b8145e657e84f516012416181908e820b041448250ff8336456a5e5c22916cd125e2858496845343fc1978229179613dc5e2517796ba13dc5b04229923645dc11450ff923608a487f8b34a2ef0a6433f50ff9ada19cc87f8945158545d6072917385fe048a8b8c4f5068145a6094913f8636366a71bc4bf1c6d44de59a8323169144ce27d8888a1ff2d745af8e371375431e3579098a137080c860505b851607fa7b8c28b0cff1b4c7b8422996ce19fc863867f065e416c1148ac309ee2d8448d86d31ee222dc1458a40a0b7426c33fc229179a2cd456b867f054222dc96d909714ad08a61148b6796d60cbc5ea4229a0b608a448d8b67065e2da25b3cb67218f0cbc5ae4b67863219bc27b832f0d5e2d843698fa1102e2d9a84dc32f16c5416e18c82290cde2f145e986af09ee2f2c82d891a8dc717e4371505b8da63e8440b8bd096bf2d7425f89ba84532d7c1978229178940ce0728122a02f06fc8b14b5f96ba13d45af46198c2e18640534db981ca0bfc08f491b923636e45a4470d806e1c326dcc91b065e2ec246ec8dd1b713f86974821a9fab080c39644e189c237327cfc7e70ec61cb27c2c2031b993e06141828d014d3d861518b6e8c6318c47a14f4b834a229a685cd0b159d1e4e18d87929e6343240a840fd852e03f223fc19b22c10026004847e9e4b002489b4f11801244ca782c00921fd11ee004847a8a2700242894d2b801234aa063c009018d064e00481929b8300246e04f018012431a144c0090511184e00486129d2300247484e1580123e7a6fbc0091fa90a1600482849ba300247884dc7801237da6cec00920b503f600480fc852300241484d1f80123c9266bc0091e612f260048f4a837b00240de49f780123c024b6c0091ba125ae0048cd692a300246ce41e38012078a053c009014d00c60048030928f16cc4fd492587c2438a46ec7110b4d2336219927c9183066c98c48ab88d24362448c19b0db121ee18a88ec90cf1ddc3b6897a90bb133c212483f8ac63d823edc3151fc104b609693188b8710cc2e147d9833642723ebc3d10eda49e42b982010a9217623c9c5f301020922371c6ed202e18b22e1c3cd1b8d08a627a8bc8825b08a43f8412b825604b498b40a99e5e02a414e45099a3e4af226ec80d12ed0f9e004913307ce00c2254c00909b90e66075879312ed03be181826481d3179494a8e0e813f179c36140178012039c78240098fae005c00482fd211e20fa004c0170fae0c14004883f002e1f64284886680ab0ed48f840538aa61b8a011c6d30a8d005e3ed805511ba005c26c93e500aa005c26c87db12a245a404f87d70532444c46e805310ce21ec8ff885d227d005e02a84a90fb6237402a8023002e4f7c9f280cf01d2127c26a89f708f200249d985c311824a0427a8821105224943e2872b0a16) (q (ReplayFast.packedGroup 6 0x2b8a076c05301da034c0638e0500a61a5c40f87751e020c9c0638e9f18c20a541ca8c2081db0c9c61e40d7863a2f7a069c053159e034c5bb89c71706036433b92df1685034e0298acf01a6035c34a830b0cf20a8434b8821104e207c415877323fe1bb43ba87950b6e16b40768c9913fa21e450b8a2b145a266c1ca860101d649f44bb848709ee056c207882e81db1a5426a8a0d1cc2329206bc053159e034c74a8acf0cf21a5c41087730a9e330464c8a2681a7014c56780d316ee271c06c881c81a7014c34e88210ee64572029c0d301ae014c0638e050d2e209c37680ed01e216dc3a18e050d2e209c376827b01e62e9c72d8a4c81e7154c16c40f181da181c02940ed80a6031c7028697103e1dd4413878910421fa406b869509aa03c4169822901da4d945bf8b9d08a24b5427d89710ef503b67028697103e1dd4413878910421fa44de88c516da2dcc5ba8a431a2215341bc8f0f072a069c0cf86090b2a076c3a586db08ba03b424440f19c0a08a45cf90070dfd014e06b869501a60c2c34e88270dda03cc2d685b71c0a1bfc0d7827b0e86014c56889c901e2224a029c69d104e1e240299207149903c6228869d103e1dd4413878910421f1456889c911a62e9c52880d90aa60e5c7878395033a068c23b8609052a0ddc078474396ca290422a8b68835f16b470285b70ade1a744138789038617c40d78b8524062e020d7c69d104e1e2470287690d2a13548e0821f035e0c6c90241af83e63eac8f4803702fa06bc3a1932503be05842a986091e1d1da690a8b648dff2d745b68b750dfe2de2079c0d701e61cae37b869d10421dcc3f4822926ca208a37bcac516e622dc52140f38d3a20843fe87e90d2a135418580d7045203cc9b28acd13862dfc06c8fe70cee1bdc85886470336432454240f396da2b145b9867701e5181e46781c722c50b663028f0e85a706fc8b0427b970a2e0422a8a44835b29248638a46823734442a68f0320a903ce34e88210ffa34442a69055116e066c1ba8a851485035e19380d3921e1a5c41087e901a62d2c5a4936516a616b45a48b4d121e1a5c413878916aa014c2db8b5881a71a544878697104213543f480d3018e0c2c2d6822901ae398461393651871035e4f2936513d9034e34a890f0d2e208426a88270dda1e243f480d31832309c61d93650aa630e413d82b5038e16dc61f90850bee06b42c883b91ed9034e4878697103e1dd4413878901a627944f789e308a2154c00a83950b2a0b4c14a40d3921e1a5c40f88210c0e19bc34a84d510521cac3ba88270f121f140798e6103fa07d40fd870b0ed221bc22882951c7a16d460f831922ae046c06780d301ae0b345de8667053e196c16c8fe121f1046e08d84769c7b243c34b88210aa60e5486c8bb090df30bc6198053182d1da62db80f30d2e207c3ba88210fd21da414a886f183e4d9462c486f872a08a23b4cc2d185e305c2a6860510dd181e34a84d5061639844f289ef13461144303427b93ce46c457641ad8aa607644a685f722be05fc897827b0ed206b242fc66f1c79181e2a9885e872f154c30383970b2107662a9860903b148569018b68a41b3c0c9b1520b86ea2a12904c5ff12ed481e34b88270dda47d2902c2430e1e07fa8aed15d159d480e2a985f722be164c13881d303fd2e7e5d08b9d173e014c5bf52018d5e205a6b2c4471ac9374e3668dd28dfb00cc37e420d806a0832289c45f0a252a3601b8dac844709c41114719822a1c62009c25f002513062608a8c80a71a0402941bd837a47428ffcc311fce27c22a7c8b70a9e29e28fdc69d10421ff43f4854d26c647c698c8f0386ea066c5424e95973e22dc52742298d2a08a2542c7931d2a32e22a7ca4f063a29921bcc3790a9e15c240ec81d159d13067818a8509822a4a8e2d1c5097e12ec4f151c593ca131c60b503398a613dc618458b8be601ec2c54f8384e23e0a063c0c7197706fc8b188cf837e233c1558a1a937f092c4df824894371e4c8ab89bf85060872314d263244a18a49344951a7961b8c41340c78b5a16c4063405180fe0142063cdb9018d033634a8cba818f0bec06680c7137e254427b8cb5122126fe3398a1b12a247144df8b591f8f0c8c5a249bf937e1a5c40f864b054e30a61938bc08c97153444f84690c95031e34a8c2905f2423c99882f90d1a476401783a309b2031a614c0cd0ce61a544a891c51796401c5d589bf865e30424a8d1f116f124465cc832f17fd033606682fb85521a3c1749288819b1a545e580cd1222254417d82ff0d2a134481949518ce6254425784bb12ca2db2460c8c12139244606689bf1221122e362848a937f1a545e58cb5137e480c5eb89bf240630a24dfc4af098e274c19789be9223033434a8bcb122219cc34b88210ffa1fa48ff833b1f8e2e5c3bd8df121824d94688822114853f1e7e391fb200713dc1978bfc9f8f400c8d984f71f8d47fe9018c2917ad13861978bbe819b1a545e580cd09c20bec8ff867312a325449018b7724022e7a901d2d110421ff433985f91be241b479f872d1a2209e4101825692a34b44410867320da25448fd92018fb218728ffc2fb23fb12ec8e9c965166e0c8c5a54f01864e30c24b2c3271de1138606686951796138465a92d110421fa4780906d17ae4d944b28a429e034b44410906d12a230a619793d892a3) (ReplayFast.packedGroup 6 0x13ec283850504ea17246db41ed96962db45bc8a430cee09e42fc8ae283b716dc06e41b1a77a0c6c06780df01c64bec6e386730d3220843b981b103b62b1c9eb8b3883b71294228910f0b0d06c656293d7166d0376029802503620374265917481bb41b406e81b18362010483541b1808203b437b822906fa38ba076c673072d037602980ed0a9a1f649464025804a014c8dc80410d2a24dc06e41a3948613dc52440dd80821a74410877301ba068c27b81b083472b149e78b3681bb0104012805303b6226c26d869d10421dfc3b9810301ba13dc5658b3d1dd24f5c23585ad002a2e5206eca4316962b1459b8b9303464f5c05a80dc83b7226c08185b70636020404590e703b607340dd84ff0061076e2db91f30d3a20ac3ca88270dda455c13882e30c5a45dc21b85fd08722d44465833f02b220ba0d8cacb279e2cf2012c025008206c43bd846f0a9a014c84e81db108506c60298041004a1dec2a687d903610096020802503da1dec8ef86f7066a215a0f6c02500820cda06ec0dd064207b2012c04109c21dec8ef84ab0636215c0cd802489c31a7441087fd0fd21dec2a6920d03610b660cd885683b7031c4a540ed818e3812020c3270081030655984f71531010627083270182046c02040c1808203b402980e50182132c8b940c180a6010433c869910421fa44608c4e8083181c07680530082132c33c86990b2a44e2020c0530c0e030408181db008219e434c88210ffa0b6427b8a7318aa2ee42d687a318a10b6633c869910421ff42d682d8808319e40208699103e192c62740c181020c6c0a880cf0cf2076c96d8eda80832bac15086790d3220843b98aeb185a30ac96d837100820302318c54d23e2227a303c5b70c0d182649987b48c0f03b433c80530b9a1a640ed881f189e192c8e645cd89964dea2cac81f250a209c37685f912ce46dc31544b791322c34375425b9bb239f46e6825b0dbd0d5e51a84f7146d0a9e1478dc081db0c9c076427b95b213dc56e40ed80a603b48dc80ed04f619e4761869710421dcc0ed82a7002a16b47fb42a788d611449668aec84f7309c33c85b71d861a5c41387890b5a21ba076c0ed0cf23b0c34b88210fd208a49b2906c81db014c33c835701da0c640a58129277a3b0c34b8bb304f6208415390de81db014c761867906ae4ef434b88210ee603b21abc679019e039447a8aea83db348c38b411ba372014a060c6790d2e20843fe8773023613dc07640b789ee2baa029c053016e03044de84bb1375030602984c716be02de19381ed064e014c25f91cc8083010434c88210ffa15346ec889f0342500405b8357018220c2259c9a7096e26b21cbc69910421ff42a6889f1e064a320edc2a103b50dde2f783851c810b4e26c849881af3d0c68f8ef880a7035c0298bd6835f18c48ab40d386ea033c4b1405381ae034c063805305a606bc1a9cfc71cb63cfa0d7ca3f16b22d540d78b3285a732ec06941ad96f224845ba40538b6e035c069805305a6031c1a984f5035a204c3ff41ad8a460c643379099035a1abc03b8b8b16760f342e6435394862dd45b98b370d3a080c41087fd072d014e06980c701ae0d4c02981d90d3a209c41586ed0f2a0ddc27b8a49173211545ca405381ae034c18c8053037e009644d80810be64e2c2c58fc900490d4e2db80d706a6034c063869d104241ac3fe91d309ee29245ca8b3d04060e5e302872c86a70b4c069c0d701a60d4c2598abf0d3a209c3768397064647d451e439793922d141cb8b7889672b044dc8b4b01b2503c599439781b2503a1bbc8c916f10d4e2db80d701a61caa19bc69d10421fa43bd86f726320cd627b905e81a71a5418580d706361a7441087fd01a60cd40e185f10b5a48141388df1174e1e4c2a9860512c10cd606b869d10421dcc8fd882281a70a3c2db8dc10b6e0c6c069877a83b32d4427b8b4a81a7153434a80d30361067e5ef84f717f9035e19380d7033e319c48a89f10cf21a5c40f9285104e1bb4029847903b2031c6308c3106a6148c39a88eb066a0cdc206917086a713dc62941d9959e46c461840d7833e07641a980d7063219bc398909881af400c06b435383b2031c0cf8c61186216dc33c869710421fa462d854b282222ac5df41d98cf2067c34b88210ee62b3c0ec831d13ba32645ef41d9959e27c464c8c3081a7066c2d880d2833f0c9c33c83770d2e014c23c819f018e0e5c29191cd22723fdc27a88270dda1e2441087fd0cf2154c2fb835303b242142c885931bda10248078f86872f473427b899485b329b46198c2f0f462eca0cfc377033e014c16c85ad0cf21a5c40f9285104e1bb441087fd0ee616542598da7079a0e5c9ac8ff68b2b30cc5758c2f1be223ec19b82a105723754842840d1fd5153e039925a85b319e434b88210ee60b648e644b389ea2bbc64c89e885b313dc16c8af088bb16b4617439793e62be471b8bc086ef16dc0cf42d9993227aa13dcbb3040629b20edc2a715a906be1018dd4833f41b45b886790d2e20843f49365045103ce34a85bc81a70c2c06940f1a4164d8a076cc2d14da212457540d3851e17b4902405380a6034c06380ed16ae271c5c18ba52506209c37680f10c0e293c90485b7175503c606980ed00a60c640638ba51c0a19bc0788a4f278a2e5c357909909662eaa078c1bf22ae09c41478bab0bfe)))) (q (q (ReplayFast.packedGroup 6 0xd9401d845b853e474c8368ff7103a450448d41c5910600b435681c50bca1e921b9d1d320da246c1be84a6838b0dcc1b281c508b61a4c356866f100e0dbc43c41c5838a116e99e91d8838b0dcc6ca81c50596038401486ad038e11821b9c3650cca177c8ec801f06e60d9433285df23b2007c016845b079e153a22dc3650cca177c8ec85c106ca16f21b9c1bf0a9d0d968a285b306ca00ec26a93e512790d961b98d95038a06d401685350076116c014836488b719bc22d883086e71d341b9803b005a14d43a143738b5a1a34016859d0e9a475400f80290a6a0ab433086670d1a126424e85390a224be4967930307f60fcc1b9474d8556476400c836580d22f22016c82906ca00b401d85bb0e8724bc04680248e5f152c2c889750ae5129638d84f7223e1c8c252471b8e361cba1b2c02f005a02343a6879b0076009449785b910860dd41b287428e9b06fc50d4743a3a641b47fb94110fce4a143b1874309ee1d3482e804118a51d0e27b8742908700ec016879b011a220c2dc906d1fee152c48d91d306fa50443f3875909ee24442ff857b14060ee47dd479b807600b404680251085129e8e9881d127a129c3cd4883807620c2421c5b3125d20a697d91d88c67071c839402d905201dc01685eb0c664be2016c829108600b4167c5b300e500b62dc8879059e0e24017802d06ce1f7c0df80d71f7e455a43cc5e51ebe32e4438d1d910df15a4164d09f0591210e01d866f0daa1ed4418c025125d20a641485bb00de476401d83e1004a0f7c43f4829807601bc8ec83e1004a01cc2d9803b125d1e6e83691d31fee2074228854b0f3611da411c0910126188a398c5690e61099e133829c903b42d41978c1b1769187e6388c8b0c3d205e2fc8cd0902747f449747df8bca357c2fe85d68fb341cc2f18d1f0bb90dce1b981930b791aae36586aa8f6b1ab440b47ad9cf615123b4c0a5154d153e4fb909f0a9d0ea61d487df1cd602940cb4335866a3d32398c5e11e0e175a2a7c665059227da252c5ff1a110c463d686470ae50be62b482c885a7085421442c987c2357a120c4f71a19072e71d8a9a8117090412585e71f9500ee17c908f05f200ec33089830622072c04582c8839713642a741b9a3a206e40e591ce80774cc417c803b037a0c440e385c08077046418882f905a60b2c07380e10e624cc401d84a508c319bc2de846123b10b4e17c91450cb6199c398933105f200ec8ec84a505a51cc60fc829905f2365401d933118ae47446ee87308e9b12dc44688c70bf21fca3a1cd05223e2ffc55a8d411a1d1cc632d866705a70b4c1d185bc8de3168c0ff46ef8c42159634681930b4d153e261870a89ff15742f1847a88b71ab42b183538de2118401842fd877e0ee491040c79d8a2a7425e899e807700ec063845b09a60bf484740c78076116c26a403b80762f94045c1f9094900ee1a9894505f2423c01d8581070a022c8e8403b8aca0be4847803b06220d4c16789450b7a153c99891d906ca0d9c1b184ff037e1bbc06386df86ce00b4017909f0dbd1bbe17c93e48bb32e4427a8b7a89ff423c2b293e50bb21794063c0c709fd17669f28d950cb61c2c2b2866f04ca0a2c0f985dd1f1e031c4e5435386a60be42f78311038e394a2b2c0e512ad0d4e4a282f90b7a0d4c35c854f0aca0ff43888a07179515962de82f90a9e4cc48ec85650da6128488b85d903de1bbc0638f8f0e572dec38bc4f717351bbe35c83e1011a100c03c86188bb31b4c35c8311256e199c2ec840306e601e494e45d9a22e00b41ef83ef259e05321a9ccb508b612c438592f9128a16f417c854f26622f2c8ec86ef0b7a159417c831106a61c5c20f84230cb2199c3a882c88b3f167c0ff44558bb23dda0f5ceab08aa07aa2a7c1e90a9d1ca6101894c83d707ac796471786a60fb420f8372846b1ca411a46ff87120d8c20046f78bce1b62375c22914011b7e68f8d5e8c0f1b4473645d9a3c60ee48f34429885217622fec26b0429129618882fd0d9a0d3a19ac3352305015602a84a48b8317bc1c28e52818f1a5406385bc846308c44ac4595883e444a2a7c2a910a113fe50884f7144913867b38f6b07623d92252cf7f1ef20ec47bd405580aa0efc1dc91ee80ab01548fb4497806a00cc637446f9f2a0ec47cb4455877e0ed489a43379b7a0cdc9cd8fa88883495c92785c1241d04060808fa9076e3e92080c3bb02010e5e0be900120690d4e889834e866f4edc1d88fa2866b0efc8be43219a36153a0f6cd0f09ee3332066c74d0199076e34884cb092d03360668c74835b21c434c411b94ba13d452c40dd8fd21ff49b1897d1cf9014e33985f9225d01064228eff11050096012804117ad009606e85ad035a0094029811b099601040ed81030ce601cc34c88270dda07b4190925b234e07ec0fe91d7246e2a347e843218bf218145d341ad81ba16b4012805302360c6c9de80e301be4bec02084cb03b6037408181ac83db07b419084bb0e862d22190cb4b148611545ba41ed96f212ec5b441ad9b8e020410f86730d3220843fe9083070a00c40dd879322ae08040fe81ad1dee12ec89b41b1881a110208dc1b1023603720d8c0dd0082014c0d881db03da19cc34c88270dda0c845a68a4523ea2e12190c699103e4a1441087fd0efe13d402084a506a622fc5608b59147e2d3c47d85f91be2) (q (ReplayFast.packedGroup 6 0xae07a86b726620a042f286ad08ae0c540c2802b0cc6195c2b5856304260c0c132846f1a9e176c07b814b1926037c0e2421388ae084c33183e31c563bb409d802700fe12a2015c18501ea1adc1408457062a15bc015830304ca084c2f286ad07c6428c83e87df085e353c0ca907f2226430a015c21307c6428c83e87df001200ac0b48aae830b03d422b818506060994276933108ae15bc10986b70bca1ab41f190a31c1e1bf432c86671bee430a0c2c45709da061410986fd87c604e427744ed8cc6383c109c76b0df9061607a80272662115c1408315042606140a58aaf005613b43ef845710ed061645c8185065e2df245cc1290bca1a74410877f11720f741fe8d5f0bae0dd4100861911ea22dc6f0802114c523d60108b2691731794053910107c621de37e83e30ed722dc54846fd90ee22e444d42138bca0fbc6af87df0bae084c21186190c45009e013930d0186140440492ce81eb0c5407a428188ae0a021d4ca5f09ee2962140c3150c0e189c19d86950ade0a646b685b10982136474d8e8303f607d47198e551aaa00dc37e82511b0a0a0403f876b273e01742f2886f07520e24428c8511d810a16040930d02d24cc4142867e88af423c0fe867e830b061422b434f862a0c0c1a748cf959e22dc060430183660c02309c6d10626233a11ecabf158108e609e84f515d60c9c562413d95920c9c577407ba352111c36785e507c6233c95e8401009201ec11e82390c824354695813d0c25237647a88dd148123d648784af11e9243e5378327148923d647a832714e229dc22c8a6e91eb291c5268459148923761938a6a91a717d406e48cf8be60f8c90086510c9e13ac27890a302d2185430984451c35232e151864a9193193c45f48c195b222dc52c48bfa146383c2fa8efc91730cbc56c425b879a096a459c5631ba122ae57588b714d922662a588b89107463c76944ffa09e13fa43cc5e310f1003e16a800e8257018c09545dd8d5a17720c7c02d031d0f9e9a683e690f30294898400f84ba003a438c1551d7521461da8eac90874cdca0544c18d2a162445b84c090630c548064187830e0b5a24ec4511ef90d4e1a980310cce0e8c24e4829832a407a403c2ed023d1a0e24f84c305de04922efce17162d11be9748f2b04c90c6640e891b072a3fda18bccc9194e0e5463a4301842242b217ecdc71e490bee2b188dc85d33e7c98c42a986b63b647e04185898a3c7a070c0e1170e1a045d440e18d061a14672402d81c20bec01640e181c20c0418c802d05521a2c6558184838f32cc17e846e836b0e247af40e792da1002070c02d05d2201c18c81c7007600b418b82e91bde467c7ff80e701c2066c0da85df105217ac41892fb23b221fc78883df09e213ac77681411e6a1002418c5eb06323ffc15482e910be07bc9dd4829905231ac1918c14905320a453e8c5f18ca2f0c634897b0406399486048299a360c8c534882926a225da416d0e3101120a6607897b18111f661c385828fa30e5439747a983ca079c169465b89b2130c78b41c7838e0c5c01641c78cb6071c3d44693a012409477d901b0fa23fe232dc7d90b62196c0168693100f1a441548cab1b291a4e3ec86950d26127c9bd84a08d271f6434a8db909aa4dec349802d0552196c01d8def0632365407392fb036a0aa46ca819b0ce61a5c40f928510421ff44148d01096e313c7888041100d20a6339869710421fa498c897b20660c8c6054807864630122efc5df038b12a40e245df9eaa177a3ecc02d0552196c3cd80f280af3f1402b46938cb61a4a3d4c02d0552196c6ca479b83d221423a6c32318051d0e2a585928e6310bc63646df88664af2349c31925f621c232dc2e9005918ce27b8bf88b832ffc27b8be08aeb2ee427b8bb28a9f36c465b4051925a33aa016c0510b6e00b222bc9d7097e2f621b2d05d20d10bfe1f1937f0a2500b602885b1007600b41808bcb05fe0d92009cf57234e45b48cd9191076a004a166c457055b1ea41df90dc80a300ec0168301106200ec2a7803b005a0c04028892e85574e2c1f18c6c80a30aac01d802d00a216b433981c70d32209c37681fd055a455c79f42ad92ee0c8c19385ff16810aae0168051038e18cc0fe866f0aea0c6416686670cb60aac15691570aba1ab41c387d88aeb00ec01680510ce61a6440f928510421f14319837505fe033c8e291d309ea11dc227857f2729153e2a78323064e2d122a7d13916b1129e0488823032d11864ea845b89ea27420dfcab509ee2a6a028c02d060216f402881bf22c600b2028c051063200b4180803b03f61184166883106324cd422d446181ce438c36f883080a300b480b802d00760144180883080a3118401681fb06320b3499a80510a9d118601682c1019e00ec1808bcb0cde129c497881d23a6114423044a7819e158c356868d0cd2113c4978461a0da474c409837d0b0d116e18c90290a9d0dce017873086cb474c836837d1fee24bc49e906d282219cc26388b2805b0c6401642cb9e5e0a72164d10507590716164803082470df48e940e5905a100a016c02d01ca15d409185bb09aa4dea091c03b005a19bc07290b9004a14d449740e5838a00b416580e5099e048a165c02d038a14d42dc803b06ca0dcc22d82ca86e700ec01681c50a6a0d942dc8461019e36540cd837288c300b40e285350b72) (ReplayFast.packedGroup 6 0x13ec2e4438790de00c48cb838720e518a62ae90a28c3b0e141c3896a8bbf11947208f3509d5084e2f6831b0102111c10986ff1ac916261ba88088aa32134667446f8d5e179485183e30cc6193c32b846f0bb514863a090810e8d0bfe2f282fe8a231c8c511430b89a64b4a157c2af06150ba60d282e889e30c5401680790ff207fa199c33106663eb2270c1a50fa113162a592bb1dfe1d1a259c45107b30f64a0844ad8d024d944ba885a88930f8465c43d987b21fba221c1a50546336a202c86f00250d4e18a8212838b0714018835307461bba1ecc79908ed0f263888fb108050e2e1b181ca84cf208c133430b83663d4a180ce0f214641f47158a1302d20022166cfc1211a0f62165c5e51c1e0f8c3984281a20225b211dc6950b1108e602581d0832f0f740cb41c7954a203a0dac6ad1165048e10883e68203074c16d409f8cc2194c63940298d5a027a00cc019005206d2057c2af1d15001605780810636087c0028027004a1ab414791570202189c31a8b8d03f63a847398d431aee09840198e80820302bc0028027004a0a3c8ab819b0ade3d0c77c837507ba0f8425681fb045219cc08090a0815f009c012800502464f2c41087e9015e0f8c35686352146198c2a4864f09e22e340a28df91011048e01681c7024615bc0138025005a21bc00986730d2e208411c8cc51e7d071e00285b1038e00149bd849f004e00b401286730d2e207c3ba88210b9a15bc43780130472331446e41cb8712438c65041c7804e009401685e50ade21bc0e5838900fe071a0e5c027004a4af446741c788020f8c467418d80fe1a9a0a4c02d1e8604f6040831b277a1dac0a641239d8a22dc4414005800a009c34a856f102608a2087d0930299006e1088792800b006c002802d11ea148c01380250d2a4cf4087830b01020c6c3fc918523823eac3869122821f006c00280810636087c47a8523004e00942f286ad0ade040c10993bd029a030c254810f0866110c2248229121e4a8c34e802b104e4b3c3c3815322ce40c48c28d3503ee00fc1e5410f863617947a1830101ad006e0028081063600b447a8027004a179435686950ade4ef40a680c300360c2c2808f43072237fc6df8d43021624f200dc0810636087c2f286ad0206452c09183911aee07dc6a14005804e1a5401680050616006c012856f021e08a2091c5e5080210144928150821f15bc43791d3127a0df491f90e30475006e013802d0d2a009447a800509661354339869b10421d7c72681cb0ac6006c0138695004a23d4002856f045212cc26a802d0ce61a6c41386ed0f0e39340e5868d0bca10cc31585f5107e0e2c09183c48037009c012886f11ea1a5426a8e4d0bca15bc0878405027a43241c486bb0292006c8498544821f009c012886f0d2a15bc114830b00e201fc1c48337021e071a09ecf31080902be016802723a63cfc27a88b7027902a62f284010bae357c03c8008800b23d401380250ade00141f1933d10de004c2218449098a158c7ee802b0a1e1862009c3e30bca1422002c56f0452009c01288f5098a1a7441386ed0f0e158c01685e5039600140548433089218ac16585f51fba3a9c1f780130d1a1794081883f04d20e2c1e483c5007201643fb8692802723d40548027004a00b42b78229098a072c34e88270dda10cc31585f5011a158c7538fdd07de0fac2f2844905960b8c00286730e4e09a4009869323a6201430e40a9800a00b42b78229004e009447a84c5039619cc2b185e50a8e150435d8213031a1444057808d0712101405481230c5102be2f28d450bea18645718079015d063647a80050a8e1aec10984c5004e00942f28541202221bc1d38027004a15bc437838905010016013802511ea13142b78229005a072c34e88270dda158c2f280050866112431582cb0bea3f7475383ef04d20804016869d10421fa41bc88270f0e1dfc33981030ade063408e814902520b3427a861d06fa15c41e586450c8e154401b8d8f0b0e0c3c37988e515b6035436b42cd804e474a0c6c02d023e07fc071818d03a1001647a84cb0ade08a40138025098a158c2c285e5059a1aec2a2886f1bb6404416583a70a4205a40028f690711001647a852300090b3601380250ac616141668213004e15bc012886f07110b3647a84cb0ade08a42918027004a17941fe84050e2202a400241c7804e0094753820123a63cfc27a88b7045609e457740058206071c166833703ea07ec0f580552196094439e873f275200140ee817d09c1072e0e588b70bbd0b862fa82e08e631cc42eb491187c200c2487cd8503ee355247ac02723a613dc1b248cf952222dc49541b98bca3d7c65c83e10371009e016802687cf3b941f348b98102179436c83150ff121de2f280a507ba065c2f283dd08460ff2416cfc9271603f2155c5e505551dae06185008503281c1144027804e02042f98280898300744df4281862a0a2c36c826506061fe207ac5eb0da24b02013c4570982115c013828101ea233c18a869d0bf220843f4936306ea209c37687fd1cfa18ac31683cd086609c49b083fc81eb03d48c644ed89a2496a262c695096715bc2de409d8caa0272140c6d1062a0a641a5421381c632820c2c079105a26da07ac8b7037d03be25984bf098a2c3a015c5e507c6428c37e861918d9009e07a802b011e01e414b80ef004d))) (q (ReplayFast.packedGroup 6 0xc18183150692049435c843f07f902e602a800306063e9a02ac10300be1bd49c18303023e015486b814102b2058c6b48fec80ab0c0c143815d052e423c6ce842f080e040c02f86f90e7e1bd49c186f3023e000c19d817100aa050405c8d69201502e613090451b92401202ac10306760c0c143815d052e423c6ce842f0856000c05c81f300a90576001830302060c54051815302d20d2409286b907fa10fc19d805f0df21cfc0b886f3263a4e7c143829902ba43bc77590f121da3f641cd8d8721ed057619d805f0df21cfc0b886f304664ccc9cf917f230245241448749065a3ada05cc05f0df24e7c39f817104ba08fc877828921d9000e1818103062a0a64037842701fa054c0b4908f060e4c341f883ef017204940f986250005015602f86f9273e1cfc0b8916b228e0b4c8b7400380aa13ec80984d105f611e400191212206447412e838e800705748f191650006479a0aec2d501fe1d545b54055a0260ab402a906303d502e619d830300de109c07e815302d2423c0f9810302ba3ca405c8f391e7a05c4007873c817302e40b8834d1e910576037842701fa0cec0b481f3020607e47ae8f211e760e7c7a340b98e764c8c39e93450172057409884790887136c28b43878e8e413c25c81ab08960e1c176904f097206ac2258691003a00bc22144b98bc615742db85ad0f521892221c03112d63a2a077c0ef143e22dc25c42fb8886327c8948c2300760bec8948c2300762c1c18a8443193e4f2c410877f0ce617bc5e98791019e31d471b89ff277a052c5458129065e378480e8b69040232747dc85ad050e1a4a285c6af1b4e142c78a8eaf0a7d110e2218b69065e2f4a221cbd31922379c1498c75005a2c1c365866b0cfa13d464386af18e62a2c1918c230fb60c5464e8e090886325217dc6730d32208464a8b07116e2a2c17d819b212e1f8217dc0810be61b64895429385260bea0f2c66d03c90a4e30885c318f616e414945d9854618dc3ab931a85273204641829318fa4f2c40f9285104e1bb42ff89790bb23064571869b04e219fc63c463784063d449eb46118b8616dc63d45c3978e0c8c5e382930ade25e463e89231832170c6418bcb0d3222dc4138a8105da1bb418983331c163202199c7550bfe18ac19988ee8b872f1c151829318fa1b34a0181a5060a4bd454045a1834a219c9e744dd998a1372149c5b305250bee0168afe85270a4c64085a1043e0bec2fa8923190619cc47786710d32094c0b388270dda18ac2ec8fac852716842d68c7b05f617d43088c7f0b5e320c33985c30d32066c41087fd0e5a08041498c190bb30c8c5e345a1950200b457f85ad18f622dc2d98c8285f716cc641802d15fe0bec54085ad116e31ea17dc5a10bce16b42d98c830b4208a434781e905f516862d98c830b42170c2d68c7a8b87214c63f45a18b66320c63f802d15fe16b463d81a5150219cc9e58821104e227c3fe86ed06ea17cc2d88c810bf218ac37185c31cf9149e612832317a907367ac8ae8837707340dd80308a3b2b2c27b8ac4892f125c02c450fa3f211f4883450d8b1a10649cc428980ce10449b5416184a20582140c499092a117c28e407f88020ff403f838884bf215c68540e9804e0092070c8d716f603845d785eb0da24a5427a84f717222e6c82990a70511038607080a90bb1038612f8a5281532dec38b83e301522ebc65e8ba90bca1ab472686cf00f61c245c380e125f2294c1ba8ad316f62d1c22885b7174610b42a58f7d0fcd02a6313872b07c6179446b86ad1dde2d6c8d080e90c9e143c28682810151097e5d6872b16f617e410f84f51722097c77780e916b5126e69688792535124e22386cf0bd6234c320442d834a356a12fca5304be20dc3578b470ffa080c191872d16b62e8c18a84178da6382212fc4fb0a16379436340e996f61abc18a86d3126a03a44448433175a2ebc5b58e0917460df43a041dd88123b4208ac1151aad06c68c1817d005a41c48c4825f036216142d081dd264a1bcc20b41b1a0e246241b09183006e3a1c78c9187085a46142a083c30a4e06c42ff8c8c885b124c8c1819b005a39ec735918723021034033842d21d2105c0b2932c885b074c0ff825f231210b431b849a882f37fc70090771b1e45f408193df219201342be8fe280234ccc98e8483082e00443cf476b93820c9c4f54249841e092238ec077079a0c6438e46ab931a268c45b89ec86431a2c35542d380c63f6212bc4230c4506ae0d5880083cb0c542d241ab83d2079c18585b905da0cec26a84b11f5607942db81f303de48748e085ef22ae19cc13492111e121a4c12781ab04ae01cc6b88e370e36496a0f2c5b9096213540f481e703ca0bb42db83210aba178c1698747851647222d3c70d1b7d0e761ce85a686170c2c18a82ed21ea422a391d0af21520ec4855430b85da423c18546ff863643ca2cbc5f120e626fa229c5f10ac206ec2c142b18d220ac21b5c44f0596114a080c677095e1a5c4138789072a17fc0808596868b39bc1a283ab06d613aa377c7d30e691b5e1a28ff51d0e0ff2353c6ad0bc6468234dc8eb0a4a1cd20e7c5f90aa61e8c98d87ff0f1604a43dc883b089e1cd471081ce8d2715742144445888a10022e4d2d110421ff43bf85c88d1b17d431484a48bbf4b4476f85ff0c5a09c47dc43df87be177a2e4c6e10bf2) (q (ReplayFast.packedGroup 6 0x30659b84f716790146016892b005604ec43f80510a9e16b445b84b680a300b4495813b10fe00ac02888c710d612dc1c3889b065e0aa2028c02d125604ec43f802b043e16fc44680c1129a22dc02885e9096d030609d887f118e00b4495831500561ac406081a5096e16dc7d08050827700b4495802b043e1f6c2d988c7111a16ec2dc84a505d212da060c02d018224aa072c219014a3e32060cee7055100ae016813b01ca21fc01580c10e8e12dc04085f31256224442b40e5834600ac07286b705da4c22072c02b018217cc18a900d01ca1b440e1809307b63be465c92a9048d070e01580c10be602040d186af03860bbc17383430dfd070e99583151b36099409c829081cb068c01586af018202042f9831507c603944048ef92656184c045842303c6070c87a8c6c83c71adc0d841c38cca195c2b585d11d221e4a045c081101203941f186af0be6428c89385db0cc619943278657041e38ac0f18e910115068e09d802b0346009c867813b0056009c197872a834700ac060874703461dea0dfc63317b5068e09d802b01821d1c6a9802d277a033c489906481830ea4060832f0345030601582ed005604ec0e186d1037e0a34548826504e223bc4bf85f508de030211dc5f91f1223ea0e1c13b051a2a4401593cb1042207c3fe9285047606fc07a85eb252a22fc06081c30b62098a11dc13b051a2a4401583151b5e17d42ff85f904c64434060413b80560c5433587db0d9a04ec54880c104da0ea435781bf0b4a20cc2a685b304c617dc016830506ae0a8c33d8fcd0fd250042b8844f08d21314549843914fd04ee6e9802a817f053c10087c0805700ac05f80cd869a213a05fc3df005604ec1cd8081005a02fc11d847f10ae0334494423b88fe215c11d40bf873602041c580bf0336215c11d80cd8d3a4a2c12f40bf873613dc1c5915704e202fc8c5893b0d3a0b8c41084330fd23d0c77c837507c64d8c61840bfa2ae09c427b836f017e2c5c066839f0b810e2e304892b00a2215c87f838a87bf00ac1ef8c010646213a1efc02b02760e6c04083df0c120f9433993cb10421fa43fe863118a60f8c4048cbd06ea008462843e58736182435785f3005a2bc442b819b22ae09c48c5831b0daa25444778c7318a617d432790a287bf00ac09d839b06460f7c1f28429805a09ea1f2c47f10ad0f7e15486af073617cc18d82d30daa2544639929911922ff212fc5790b12097a1cdc08f189e0e6c1918bf8873f425ca07439b89ee023c6a9861f277a2f6c067940f071f00b4588438b817e0dbe298852d0df502fe171852f017d0d3619190ce866b4f5c3b8877d05460c6c3c98201061e04a46cd432d805a2cb2146cf45153900ae015813b9e6e0c8c1d441238d5248b2072c13b08ce38aa015c2ad0b7600aa048c3270ae900ae04085f3265600ac18d866b0122048c88b8f351dca091c07283df1e0a162a123c0810be6023c18d86af07d613ac32c866724f613046984123811e0c6c7a1838b1df10246047932b00561abc3358fc908be4e2c3448f81048e455c9748fcb038202442268f4306be035a015c5b90b660cb4015807d038206cc1f3407d8bce0c6c125881b00fa048a015d32b051a0cd433183e320c200ac2118ef8866b13ac78983e51f010cb62f3831b01020f8c40487310ad2072a169d18b06461702156c60906460aa65f688a084db2a442f5900c84c72ac427b8a9683873fbc55b41bb894650320bac0670551039e08381f681930f740ba856c813f25ac3f6409da0f64da2047c5f10cda0c6c040808f18e64a6404f809d0cba1ad40e180b6811f09b415686b1277a0c6c6cd80c3065a01ac040866d011e06ec1c290e719720dbc3c680c8811f16dc9de831b1b36030c1969157011e455c131831b1b3601ac9de80c3055a1ac419680810be2087c33681391f96117c27480e703fa00b42dc82d309a212840818ef6855b0c6c6cd806b0cb209b40e1915704c60ab409c81e307b63e020f1cef903c613aa156c5b704da0c6c6cd93bd0186070c8ab832d011f4b3c04780a30f1a00b40fe8ef9055a0b4c29e8124865b0cb42ae86a3209e06ec00d8030865b0e1422443078f1a4b8a169c31b010204f42298596855b113477c42a789520b2a14bc241181d09b60e18792848307ac4a142338b6e0a9a0f5cc0f03d60cbc5d442318cda1a9a0f5cccb21fa09020d8c2ed25e905761768e0b00e6484a0a5c2e71f6608c413240b98cfa17e446c40b78cda160c3598668814324bc002906c812b351430c405580e609b43878428800702dc578400186060a6402a80b9000207e40f98335112e45647a681b122c9000614c830300aa02e4081833b012a101c215842f000605640b884df0e7200043d582610465000e04a833b0606000c217810302b205c439c8faf1f4e09846e4409585320a1c14b830300aa02e4001831506921ae4145908f1b3a05a464981250d9a134424684910296037c04a815d0d6e07cc0f582331a9e02842cc85dc8467495c7d783b9249907ae2fa85650b7a15b425240b98842423c889405586060a5c14c8055211e4aa202ac0b900aa0c0c7a640b980aa0c0c05c815d1f4902e605c805506060a1c14c81eb04663ebc2c681f31eed08ce18180b900aa040c19d839b0f421cfc0b881571e5107ae6a7858507361e74383841106b618842df83d482bb) (ReplayFast.packedGroup 6 0x5cc39e939f00b60f0410591e880d700fc80a83f7007e40548b28141229a0554001852305d605cc39e939f00d63ddc22a805e80d73ddc01f901522ca05048a681550006148c17581730e7e349c054403f800601c401f91e11eee03bc8a6806b018603cc8f380c1019a11541e186b906c247a487181bd0a02132c7d840f381de45340a191651eee00fc8f080031c86391407991e907ea0e42079c0331c8639141fa807525461c148f5873f1f2103be8b28f770066000c29182eb1a723fca066c5470a8a10fc22a403f8006440c01f852305d60332070d0cb22c903368b28d392195030617580331ac502a637c82eb1b1e46aa04ac47908fa0e9c21591ea80f30d541c0402b805601e480a402b9eee00ac7da80330fed01462419102805701448f3802b23d20f0c7bb402b812a014404980a90b3a00aa054c0a923da1b148f540a980a2479c04a843f23c20efc7bb409580a21152048c1572205014605590151eee0bac028407f87820eec8f0907123c501466ab86f527063ddc0558d69202900ae7bb91e708aa0efc28d91e0803b15340408e6708661482001c003065e000c00e80908007000c096802b012a000c02891f304f2226c00e80a90e56009400283e30ef615b42d685f5225a01fa054c0a90b6601fa054c0030056030415190410b721dea04ac003003a076203fc003238d014600185b70ef600142dd872a8007007402882d3015200ac10f800307c601fc0f4856320fa20a43ef407f8152000c1f1802b043e179400e8095094e0f8c015821f10de179403f92a9089a108c830409f87c6179485182cb0e6231b432884ef08462ca43da409587c61794336855d0b721cc463686d509de03240a287b4800700ac054802d003a03342ba809f0006025407085b3109e24ec2e440e1803a45ea04ac01d0056087c05480cd0aea00b400182a3013e17e410186af0b0a19ec2a987a3129a01cc04a87ff0cd61a2c17a87b92426113c7f040cd805600b413c8323033e09ec4bf85f9219e13742dc81be81530074156409f803a40ca028c01d0b7616dc01685b1013e00ac02890cf04821684596409f989e0c8c0df4095803a0332028c02b116e09ec19180038006007600e85b10152007404a81e900a218941854051812a00740f482ed0152014499586af062a00ac10f845f105a0ac407786b70ace038404f8ca1032503be176912481c3007404a8051265620b49c5845f03d20bb4054868f0056087c357856701c213c422681ff212a06340c740e185da07a4158868f06a642f40e2409f85da00b411c81fe812b0254013809f015316b400ec051003a1b4418a85eb201a025435781190bd200ac10f86951ada03bc26c8e9b05da02a200ec01d01e6025200ec095003a19e4028868d005600b407080f50d3237ac41386ed02420884316832f0b81048633c8699104e1bb419785c1033e25343158bcf08722fea07ac01d00a200b407082a1012a19e42f7802b043e1a541f1855d055641f424d873118da160c26884a1040213bc064869925b60dd409481411042209c090877f0f0e378478e85c1139e276c4eb8d1d13a5007600e80f5025b00b428e40f5805602541c3802d231a2c9c13d8729159d0076028868d012a1a5407a838700e60bb400e819b0d06206492d80cf100e136200ec0510056087c1c382ed00e61a3499591c3025a0574909821b003a04ea0aec0510056025434a8221243e080c4168f0b09d904b6039812d03d904ee336821b213e3ccc2b08cd71f7206aa096c0950d2a04ec3a9925b0bbe136207ac0510d1a17bc04a80c123e604b407a867300562e5c34c8203104e207c4a686ed250a08ec5ca412d81820c5401585490aba17645cb40f587c619cc155907d0e6213bc255820102521f32070c32f04f502a6013809f8ef60cbc0df4095812a0cb4016830500a20c5435786e70bde21ec3ed86cd013e02540158acf231a080c2fc80a909ee2c4439687fd1f9902a61018b25161e1fcc1be8b02813f10a404ac0510d5e0c5404a866d013e0384867409f80a21abc04a85e901ea433404f8551065e0e1c054409f8056080c2df809501ea014499582a3062a087c2fc832f0e560bb42d6824102ba19ec10d810d213e073c00e809e81eb0144357866d062a038636685a4812b02546a9830500a200ac10f81bf0fb6038410186af10f646bc36683150bf20d1c79982cf2425038664d8d02812b0c5402886af025a1b9c01590cf012a3d842a8409581ea0144015821f025a21bc0c28051062a1abc37380e1012a422485140e1a11241f204ac051062a1abc37383e30056087c86782a300da09a413584d70bfa144c0ca80951dda1964172832f01c1025601581a5012a0a5c1b5867b12d103d618a80510d5e04b4373802b219e1b4407a92951eb63d842a890a30602185431a82fe8277342427b8cc6825b00ac0d2812d0bca433c8288550825b1f6c01586b9034a17ac096813b0346153498c87f10ef2070c1b885b316e9070e27b8ee9057a11d406c846b208616cc5108b9509c61a1466c41a3838613dc676413b805606941788cc502761ddc3b693190af2068c0e1c5b3198d068e27b837d191d04ee18a93cf0b823f340cf412d805606942f586b9062a0c140968fcf03d904b6182802b034a068c2e0813b0259068e182802b034a25ec3f4880d0bee18b409dc2712129))))) (q (q (q (ReplayFast.packedGroup 6 0xd92048c32318d501fe189802880f300b400d405b8bfe2264405862a803702444d98079136a006c02d89ae80f302444d9807f1352269408b89af134e0df489d8078822f01fc4d38003134a32a436589a9012226cc2d589b10bfe0e540938345022e1aa4938812100e5049e4d48091136626ac77a86ef08b1045e4d289a901220d1408b81218aba027a08bc9b1072a02444d985ff00e6493207cc6cb000501fe03f866b134e000c27a84c90d96142c4d5407f812226cc4da801b0ce626bc4d288830d2e209c376807f159e17e407c407f8006269c726807e8123024400d85bb1369044e2fc8d408037006c4d18105804e03ee87e800280b72694441869d104e1bb44d380f90bea016c314807e80b72b3c2fb805a81f3023c4c389770c56268c21c8315135a08c43698fa1159d03d6534832314f903ce2238002803b17e42f9801c81c300b456840dd962e385c060cae5018217bc357866d162e13dc59591a12345030606091a4819b0c8c57240c180062cbc87e80048137030c04d40bf8bf2173a04ac44701b902462db89ae80ff13d44d540798b6626c2035c5230005016e2d689b080370c8c4d0401799720f840dc82c70036005a028c31b010202fc3c9403f8cea06b42c9401f805e007c0e8402b8d924bda008cf751f5d00368b280110056479c295800d23ca104c0ad806705d620bc881802b0022479c295815b05d609848f6948b007e421c059805123c20044175831f0f3e11e48c991e280a300ac00891e70a5600348f282eb019a3dda015c01102b600fc84382eb00f200ac80a870101061c0c27e9345022500ae02d801102b600348f2803f210e00ac8f18289268a0142015c07f00d6016c00691e50022104c0ad80670056390c7228095268e03ea03cc00d23ca01e48f083550022104c6fe8090812b107c1fc814507221b0c22686c909a1024602d800d23ca0044209815b00ce4c5203fc00d23ca01e48f08355002200fc843914d09ca3e6439b82371d990146028811280d7016c00691e500f24784008841302b6019c8f4806b1eed016e7bb807f08f201e402d9353083e0eb42ce826123d9016e03c809100fe11e401f908723c2010c175805b0df21cfc08f80f509a501fe03f910281233ddc8f0803f210e0bac8f4812708e60f044fa407f807e421c18f8f7703221be40794079a206004403c8105012101e623c84830306478a008c00d23ca00fc843801123d20304208841523c647b403f8f77006a045c379933300f247841b09103012a0c7a03cc011001a4794060841523da01fc8f4803f210e3ddc01a81170dea1d14239807880ff01fc8f440c1802247a407c91ed018201fe03f8f76818303e48f68159002247a48f5800d23ca019c01f908700563ddc01a811701821bd437c825927061cfc004812101c205a480a8533229a479c38c83f723c104860ac803f210e0bac09082450e4a05c410f91db067618e207cc03f210e09840ac801123d200348f280671eee4dac106910281834cb408b406b87824cb4035409187ee4052008d1eb00220304048845481df1f747db8766812347ac00691e50022478c20880670056108429b844d0c4e024431f863523b647b412a93f4818347ac00691e50022478c208835b018204b4077873b0e4200fc843806705d6024498a910301660c9407c412d801a479400891e308220bac291853723ce10ec3df873f2196440a077c707001a479422183d2818300448f1800d23ca00fc84384791f3604ec88140118056004424780c11cf616cc05340a98a3e145a053c48f09a100462158537089a16c473d400d801a40548b2812101de02a2006d165001a47ac0ad83ef23ce0044006c00d23c6404c0544011a2ca0bac8f58011028500368b2800d229a055403183ef23ce04b41758f43014e098412c91ed0ba604fa053c40b0a6220ba006c15d02d60fbc8f3812d23c20ec4205916507e602a403782eb0056390c7228169014e09340a286c30a722c2423c910302ae00320aec3ef23ce4594175815c82d70fbc8f3916505d6109c0aed1eb0022056c0a1c52b02e504ee957831e80231ce409d81430e7204ec0ae82eb23d60044881415d825a47841d881438e22478a09dc479025a4784054931d26663b8c8f1848f01f647aa096c3f1025a4052054c14323ce47a409d901507e2478401f80a9210d050e09d83ef202904ee8f4803f210e0bac09083eb23c211cc3179102825b0fac090d1e7007e421c17591652206055c2988082823316c473540fb807e421c175847901f6440a07ac0f522c9041601f9087063e40ac39040ef807e421c1f583ef01de478480a87030e0a4d1439f8121229a041408c8368824300fc84382eb016a3fcc2798870820b00fc843810502d2139c28c811988f2044e18f9102820b478c01f908705d647ac0ad80511e46440a07ac2eb0a4614dc0b9815b23d503ce01f941f210d03be01f908707de1c0480a40c181820d8474383a7085603bc1e486b90a8903be1b080490b1d038617580e1220503068f0803f210e11d429180c1220503360b587bd03b903068b2803f210e478402181048153440c059916502ae044a035c039022d00fe175806b23c202a48f3803f202a45940a0914d02aa000c29181730e7a4e7c0b58f76815301ac8f0803f202a45940a0914d02aa051c001852305d6390c7228f770072) (ReplayFast.packedGroup 6 0x4f609e820b9152077619188a4827b1b2c033806100ca085c06c84f503ba239444588db041616dc47b89550eba1d8c09e8e1d11e1085e030806510ca216443084810f060f4421a895510ea16dc43e421581b207744458e09041508360318065112a238437281a50b7224c2105c06100ca036411681dd11d1078e0df81e2831f1f540c741ed8bca382449c81ed1261078e0f180030416260476a8651127e13d44ad82851c1d082e01688bb041625cc6ec88030f0a120447e420b811e078e45181e31302000c369806100ca00b445d820b0eba1dc4115827122860d3c176888111aa326449f420b83da25cc2db898500ce01943b18e1c83db018403283a083c7228c001806100ca08c44b9802d21fa22ec21e88d483bb389c24041d9805a2baa0cbc0a5032d025e26c84c31d3501be2f593d280db01b403780970132352a0e8c06f1221073e90c833d22fd071645380228387210c42441bf860a04ba0ded337282106e61c48049229d06b62318498833f160493d418991a2345a0bdc02d163505761be913a825f423c00140bf805a05ca05cd319159d01f60168b12805f00bc04682168047000c01185b900f1008e016801b017e277423089d1024e01e44ec812f034a008c26489d3095a16cc4ed402380f21b2c335850b0046274c4ef84ad00f9008e05c87e9101a17e47ed89770866008c4e640bf817e27642db80790d96118409ec55d0b56027a05fc12f024e02fc1be89d0825f01e42dd815513bd02fe2b7802d003601e410f940b10de1fa440689d109ea27543ed8013139a10cc223927d13bd00a618d802881734c6401681a5003501f62d789da80f302e40cf89df000e17fc4ed85630bea428c2304007817e001c4ec89e10ce64a4403e8078817f067c4ef89e102ba209c376862b0866207c942813d13a623cc4ea8e49017101f64f0819f13be057405c881f250a04f44e988f313aa209c376862d04e250d427d819b00f902e600389d902ba207c94288270dda20843fe87e9033e277c09e89d313c227742a685f911f64c64860862d0a0a141c029817f05ad001e0ae881f250a209c3768787033e277c09e89d313c2218409384af02f6277447d85fb017202fc6f8850704a61eac38a86f3046e06247e0812f07a60f1c0038058831321840ae88270dda067c4ef812702f627742fd881f250a278409e89d3095e37c412988fb0a0e20f43ad80b913aa1abc2f785f9000619b441087fd0b8a38742ac93f912ee46844e6417b8aba16fc09389e1027a274c257815d103e1dd494288270dda067c4ef886108b6275431483e320fa15fc2fa887908ca06244e884d511ce141428381ad07ae1ecc047821504d206e40bd8295221618b41ca9398837304f44e9848304d2003c28741ada4d6120c89e419f8b6e000c4ec89e1033e27740d6807980f2262a0d6c15d104206ae1478492833f17844ec815d103e4a1409e89d313c201e44c5807b13aa23cc2fa871280f322dc03c415da796278209ec15d13ba04f44ec89e100d616dc4ef89d108f2218409384bb017e1b846f8843702ce094c8b8415d80062744726815c827b00b44f0801b116e262c9e588270dda215c0cd9157051e277c09e81ae82bb13d44ea41558b7605540cf8dd302ba17cc09385b30dae06ac4ed832313dd06ae0d589d30646279a0d5c13b0e6a17fc1ca913b00b6140c926837506fa10cc03992bd1409067e0aa8dd305ea24f20aec6cb0d1213247fe92c912790556365815513261a2426492c91ffa2634193898882ab049c2dd899d13220df489d85b31331049e09382fb02ba067c0aa898f0356278c01d801b116e28020aac1ab13c6049c17d819f14020554013412780f2067c5008127027e4f2c41386ed116e263c375886910ae066c4e7832313c60ccc176905b03d227ea093c12713fa178c33686ad000646840d6419f8b7219ac0d686cd024e27f403f898f139e00ec00d82a3027e41044a34127833e16e40cf81271ba606b64f181ab8646273a0d1c5bb05f5049e4c7802d003604fc0d182fb024e273a0d1c5bb033f01e40cf82fb0b6e280409f93cb116e209c4c7831b0bda0a3c2d88e750c0a27ea0cfca01033e04fc2a6861b116e25fc0cd915b131d067e500856f279625fc413881f04e21bb4942823b13f219fc4f183270139064e3ac85908323215421641178d96045a064c5e30191063e3578306831b179c12441858cee401a0b9c0dd166105c630b907882d7040c32d41698cda0bf20aec5b7027d027609f815d0b72000c0b485230b6e023c0b885ad0b6e0bec9e58821104e207c3bf86ed250a05ac24082fb02e60c8ca1a8331183e0274475417385f617fc1918c1e82e30bec18a86d304620bb42d682351b5d05ae5d88a5704f2436c2d68bce82d331dc33685ef09ea322435791a10a4d05760ae813e82bf0c54373415d8b6e16e42d682fb16d62d949e58755104e1bb40ae409d881a02720aec4fb0bfe023c520897711d62d242198525126a2d820aac6d1036104fe0aa8c1d179a04fc001415586462f320a1c4c91ff904fe09f832f15ee2d8a09fd0fd179504ee2a585ff106e20e441d87e90f621bb4a08857b076218aa021c1a50a9a0a8c10193cf0dca368c3bb804307a21e2c21a85c70b96098420a815f26e504b60f4800c824f426c0d290d282431aa47c940d3835e034c9de41178d9a)) (q (ReplayFast.packedGroup 6 0x7243ec41b994c2301c13c8bba82f737a405a409f9e82027c6749020816702cc1234131910e06e2000c001069d01fe340849c80d704c4035807f0b72337203fc02d163601fc550806b0fb633847b08bea80ff01ac366866b02f601fc670417b80d616ec67185b9003a3372035c17b052e076466e8027279620840358cd9198a467455041d98bde328c336800309ea334c35791a102632fac1918c3a823710340b3811a816b00b409880b5185904c657582331866016c61a93cb104e1bb44108773025604c41ba81af03364f3c5d941318256016c61a93cb10421dfc3f4857903361e4c1008bb322d2378202dc05b0b6630ba095c05b185e16cc05a8c2d14da30d445b81d8816b117402dc233186617fc05a805b1869046e08d8338816b474c9e588270dda20843bf8773046630cc3aa816705a22ecc198822d14da436c475840d005a082c10c8aeb25e61ccc773879105463ef40b0819d044200fc1878555016a04ac098422d97664f2c410877f005a2bac773819b031f01443c8405b80b616e4616405b80b6305a09dc5ff0a960b449e5803f0eaa436c431882702c21e2437693a90af623ac205822c80b708cc61985ff0a9600b409d8aeb0e6a059c001805b186a4f2c01f90db116e209c12e86ed04ae23aa02dc233186617fc8e9802d15d61b2c9b784c9184e44ec02d818f06ea10cc7a18a6c8467000c11985b7052216ec61a4291805a22ac616427f83d2407a08dc27f041500864608bda800f00b452b800700060df451782f7004612f406c82f50b6614d453184b314b5001e52b837d005a28bc53484bb0d3a00844108a6302361fa49b1857114ca1524322910d117e161c2fa866701b209bc003418594ae15bc0c28a65088e21bc009811a851b295c0168bd5027e22dc56b422f867e08bc0ac8d3c81df0cbc56b406180c203ba144c0610a190a16030882e84f70184770426d80c242fa135c0611f6d0996030907a84c70184997425f80c20d020f8c06103e10966030931684af01847d6424980c25072123c0610c19091603086a4848301841ae423580c24e42116c0612565089603086da8447018438a421980c2395a10ac06126290836030936a8417018441e41ed80c21c7a0ebc06125d506ae03087e2812b0b4404e407b80f643f404a81a5046629ac068c32314ad025604a85b1005a2c1422380211c9245e204ac5b100f600b49e58821104e1e2404a81a501a208cc54440d180f606a40d081a50ffa1fa42a6936301a206ac54340d180c20b4430288451fbe171c1aa825d03ae07c43a580d126f21e449fc4095a79620845678b050c0a17ac04a407b820615bc01681ed15fa220c3398d11159e111c27a8b0100f60f8c1b9801283db4f2c77388210fc203645e241e380e6095c21183eb2201077680c8296831f1a04270414596422aac45b8cf2827b0fa493c4121961a339a060c1211f39027e7a08223044a46d2033c6b70d7e0d2c41240658b3a16f2031c7fb058e20d2021c06100850146067805080c3018c6eb806501820184116819b00ce00b404f4067828a0f8c3bf87730fd20ad415c820d0c8e325c65c4061845a0514033806107c602046c69156813f077404f40c1811e019609e82150ebe051404f806300c201940c78003086a255401683930182111c202418f831e1dfc11a413d8efe00b41208061013e1d7c0328955013e0cec2db813c828b051403181e303da018a0a2c063028a07b69e5824510410516105809f067604f42db809f064623a204fc1ed028a20843bf809f048e092412c802d0efe08343bf87fd1bb208642f086d11062194432788bf00c50966410822d805a1dfc1c98259090208b212cc77f11c212041c9424980c61a5447b8481017d091e123802d10421dfc24080630d2a16dc0b942478b6e23da116c4f511c9027e0a2822d10421ff403380651c3a208404f8245805a1dfc10c409fa786027a120c885046b1204445409f813e00b411a409f80c6009c410877f0902090447288210efe1204031802711d2189c2ae85ad013d090627a85e5126219b411dd1a1000508d60318027116a157431385ad115e13d4458809f80061b4c04f422d81f6051210ccacf090223c210bc417000508563bf802d041b121445a420b80c6019c032860b279505160f688210efe05120f6d3cb00c5078e2188dd8828b00b40a2418f805a22120a2c8a90902236a09ec8f706462462031c06303c6247419188fc80c7000c33586cb00c60f3c639806700c20194357846d010235cc0c78d8080c71b2c033806100ca018c23693cd1ae639a41f791110a89018e0f1802d041604f410c80630d9636ac10b8215028a1e9436581ec827b086403187a50d9604f410b8215041904f636582f710ba1d3c27d8145027a12043c087830f5e0f4411688c5063a241a116c06500c217ac34385b5045a06ec4858955129d08b603080651206255417d413d80ce018447088df11c6128c1f683f92075018e0308065027a36ac0a2822d11c2237c47184a300c616ac474837d171108b63a784fb00c2019424087810f061ebc1e88435045a242c4868903120e06ec2d585b4845b018403284810f060f444aa806100ca12043c183d1086a08b20a2c88f0646222a09ec13d0419018e46f88e300c601842da82c9072a40e40a29154845b16ec2dc896e8433133c09e820d115d) (q (ReplayFast.packedGroup 6 0x3a601b802f0156016437986f526664c949c180e9204636ea074d037011235ba068c41f0179019e067802f0c9a194c06885a30de20b9401c806681a300bc02b80b1020604742cf80d1076a3a3a068c02f01d239e40688ea481d300bc0748dfb1d1236ec20c8261035503a66c786f301a2380c75a841904d503461fb8d8f0dea4e0c01b80891b5a359a058c66b09b2135429b80bc815b00bc73c8e07100a35ea032c0970066015c0328e29076a38941f583f71c5a35ac2088db3005e387c129866d0cde058c88c904521f63642032c5a31c3236cc11f810b1be500f603280970b0a00cc0178057015a00f46aa8e831d820ed475683f71b0a3a6c1cb81f51ca900f602b8033005e02c469f8d4904a60ecc6a383eb07ee35346908411007a089c3f280c782b234ba058c057005e1afc33586bd07820eec7528e7907ee092c6bd822703ee040c06340ad9a6638a41dd8e3280cb00cc336805700ca34cc71983c11c4a0d84871822080cb025c2d1859d015a015c04b8585005e19b40328d3f1d1238fc1e093971cee4c941fb836121c61bcc6ba81151b31019604b80570b0a19b435e806507920e8c08480d121c602c41e08d37072e3482068cd93072e31ba058ce47072e35e2032c03300ae0fbc09980650162391c1e08d3681631af432785d70b0a194c337817d206a1d2c99287070e8a1bcc0688d471aba35341aa8415044a0f5405880ef09760e0c08480e91a4a09bc02340ef8cd6205c25e84a301fe34a2068c66b0782363c75a84c7097a205c66740ad805e025c2ce85a30b0a3a0c76e8e5504a64e5c1cb92f31b0a0fbc767841504f6373a04bc66d0cd616f2032c1811a8e01146994039820600bc08e8d251b32364c1868d8a806707ec0f780391d1a350c0178e730cda19bc00682511a4e221c74783eb012e007c7498033043e10440fb87e51bfe05b43f540399a8600e40328ea1005e39cc33581ef001a02b402b83c11d36034438884d109aa3a4c29b8103082a3a746ff815b04d903466a1802f1ce63a842478e9d1b7e106c0b280d104d902b6336864f0c9a19ac3a8406580ca350c74780a1876a015a032c66d0cd60192017c15f005e028435e83c902661c4465c802f01421af438883c902660ff4393866d0cde007c056402f83fa3a3c0fe805707723a5c02b83b503fa00bc06881f7012f3a341fb8d76805f07e410f80a1012e03e4393871103063fd42c280ad1a66351c6a681f320ea34dc6ae802f272e34ec75f874a815b028407c81830302028433581fd03e618fc2ca80ad020612c47b740ad8a4637fc056864d0ca619ac0bc833b053a03bc16e892e830300e401b8e2481f31afc35b81fd0c7e41341a48638812f025c0fe8e96812f025c08180570cda19ac0fe81f3037e03e20afc1fd1a8503f660a85f9182503460c08dbe814307cc0508287030a015c07e809901460e940e681fd01a103f6050815f266203f20afc18500ae083c050809702060c0c0af911703b23a5a04bc0970a4607e40fe8e231a86169c6ff40978cd607f404b422182123642107c299014107660fc81bf8b0a350c0068e230772363c74786f30b3a4c949cb8ea0814306fc336866b01410736327864d1bee0e720dfc1850ca6068e0fe879a830b19ac33680f981f216f2077c64f0c9a194c35e80ee8303350c0858dfe82bf1afc70941278c0a049a09fcd150bf2345a093c5ff1a3103e60fe86bd1a8618fc74b8057077e0ee47468e8f1cd604cc20040ef9e5e0b7401240d19a86027674b83b91d1d01ee1078f2f1021015e03d81bf0346015c60f8323179d025617a8ea280af0254197805714ae025416880ee812b025402b809d14ae29040688a6b024e01ec07c815e81a3015c04e80d081f301ec3578a8306462bdc535409d8bfe189c2c2812700f619ac04e831b00521b0c0398ea305ea03be03d8dd31235027607c807a80af04fc0c282fb01de01ec04e9041034a0a7c1518b350d160bd402b413f805a03bc03d8ac315ae0c8c574812f85e204ba077c181027e00b443680ee824f049c0ec802d039907660ec85f3024e088453585e518422dbc1518bb084431acc03d86c1044223b417d4221844217cc068422189ba0c8c2fc85e517a108662ff84dc83b317bc09f41a38b6601ea0c2c5bb00f506062dc807a824f06fc03d4095834601ee0ec8127005a000c04a813f279620843f487fd00f602e456786730a9a18c45198053051a0bec7ea83230bd6111c2fa818115d101ee0ec81270006025409f867310ae22dc9e5881f00f62a2453f88cb051901ee0cd813f01d222dc9e588270dda20843b987e900f6034c17d409583b2049c00181850b6e0bec336856f0bde086404a802484331b4c18a88311f4232120c2c02d159e16dc17d81850da60c547d04185805a023c5198acf0b6e0bec574827922be0882093c00303b2086411490fd005a07340ec8219027e049c45b8185027e0bec42b819b2796208441386ed0ee61fa406942138e2211ec2b1836c824f086409f81d9000a076410c812700050616146832314d5049e116807b827e01ec09386cf0b9a084c1498a7f030a0c8c58a8a6a845b4f2c410802d0bc204fc10f8003198a45e422383e310de142210cc21905a215bc04e8219005a3d641c38ae8844316b45824219800608c448d41d997aa076400190fd16cd07661918c248393) (ReplayFast.packedGroup 6 0x2fdc1518b6f064633f462686ad0bca08ea027cbf706ea013c5568f4b00c1013e02e880d00be2fdc00e8ef919fa175410880630bfe0a5c027802d007a2c8a027cef907c20f74a298081063625740278e1500ca019e1978b9080cb002434781b5018a032c0a7406380ba007467e8211101a017c77c83e101020dd45fb862d04e2455c0cd804f114e2f24591405d86ea01740cd8bf7005a229c591405d86ea2fdc4068793155a044c67e85e500ba018c19789770c5a0fc45c88c4d04e20bb404f406397ee20dc406805d1abe0cbc31589770ac62e4462681eb21fa1cd42928cee80c300b4591405f86ea10cc1f589530c56280c67e85f51fba0a5a02ec5f50bfe077201ed097066900e61be8056806b2fbc2db8bf4806716dc58f402f89ea02d200cc3b700ad002601780030012015c00c83bb078600cc2238ebc805f002402b8019000600cc223802f0d6e1af43209071207d006601980f30012015c019802f0d6e1af43208d51076e0ef46a490711a8d002600c8d430032355401a866b00c2352402b80091a8e0ec46a8853709a234a401986351aba10640178d3f04aa13640818479023a34bc0598d2480130064694866d003200bc69f80330d6e1af401c83f700920fc43208d510712409c01e8d331a9a10240178d3f0066189c004909f1a7609f43b7827a801300d40198627005e1afc35e821f0b16090c0eb8153001100e600c802f1a7e00cc3138d210072357412a8e85204e34ca01ccd210cda00bc69f80330c4e1afc35e863508020d8c44381311a663a14128824f1a6e00e469d4019805e19b400c805f00c23a0c756813306c2361487188871b9e36a402e8e3280c300d4019802f0d6e1af424780610a6e41d4320405f8032015c01a802f0cd60efc02f80631d06123c29b84d080c700640198119006a006402b83bf00be00cc22380610c6a3b7476784151b9e095474d81fb1c6606ac70840618cd6029a02fc035006600bc35b86bd0c823f5c76b401980ae00cc313802f0032017c1df83b51d7a39e431a8ec704aa37140308e291d0a35ec1f78eb9082a06ac7034061876a07ec747405f80ae018c01a8033005e19ac02f8e771d4a14dc31a84d109b23ad423c810304aa10646e18f731bc6370c0178e77006618d475a825500c238940d58e0280c300d40308d790282247a030c6bd00e203dc2014019806a00bc336866b0cde00647608e7900c214dc1fb84d91af6040c0fb821f044e415c7144061805e39e43358ebd00c2134426c8479020637140328eb90812019c725824502ae381a033c1f51d1d019602b866d00c90186336805700c23ae4032c36307e2221c056806680c3381c2918ebd006600bc73c862708124aac13587ba8033015c01983b90032111c0328ecb082238340178e7f0066189c03040659c1a00bc73f866d06c6438c4438da51c62044454640198cda015c1dc8065005e19ac26884d90206006473f8dcb012e3b2c1b183f1110e360c48b8e30812f015c1dc8411005e39fc0818479012e394412281571c19006602b83b900ca0fdc01a866d06be1afc08783f707d619ac26c8103006a134433686bd003200cc26d8515088a09340548be71afd02a608184111f821ecc11b939f0446355c6b081571acd019601a80330c9a194476b8421088e0fac24c80a880c7341c4284035806603cc01a405d844e039a01ac035006600bc35b86bd0c82015c02e907500ca411c35b866b00c5019602e80350d6e19ac6aa80638a8a134202fcea51d520ee46a3405d8d7a00bc01985b1017a39ac35b864120e20ff201ec25100ca34da01ac49f006900ce0198056806b344c0014033806a00f4019866d0cd601746a88d3704a2017c6a380631a6616f40be8585206a0e5c9798d2102663524205827b1a51018e02e902680bf0174813803300ba35441d88d490cda19ac2de859d1aba103c2c28035007a34dc69980c70491017601a803d006619b4335805d1ca216f42c28e9703f638c46e59037264a1bcc6c7810b1c19017601a803d077e0ee402e8e471c9604cc69390711ade386472e82551d6501761dc83bf00ba07ec7468d271d1d017601a825107860efc019866d0cd616f402e80671c4a38cc1b0813320e210fc8718d6b1c7238d46d98d91081e059488c405d8b0a09441dc83c3077e19ac81b874b264a4bcc9c186f31b1e040c02e80bb1d5a167426a8eb5091e370c20782351d610176081866d0cde4324044805d1b3e041c6e2405d820619bc33690c9026631bc0838d60806b00f4019802f0cda19ac73f8d3f1c7e00d4379932500ae0efc1dc8e771cf2349c83885bd1c3e40f47f44035805e19b40558d971f6a017402f8e1f1aea00d40818d991ce6020403140ab805e41dc73b866d077239e41b0813321c6366424b81071b75025e0fa8e96807b00f404b409d8b7e01ca01ec0650066168c0fa803c80cf412c718403d813a015a01cc5d3021900ce01e8039006634cc0178d3f012e1614697815900ca34dc1cb82491a42101c05583ef089a353429b84131ab101960fa8d428073019401e80970b0a00cc017806701a2148c29b8039023e1bc40584039805e1afc35b834b0c9a194c0fa82e5104a040c01c80e91b1e1bcc37c93250e7e40dc72c8df502ce05da074c02f1bf638fc0f08dba81a319ac26c84d102d6047c23c81f5007203a422692a901a1)))) (q (q (ReplayFast.packedGroup 6 0x2cc05d82f7103902ee4f380b30d96015c0168aed016e30e405a8873034a13d453780170d5e01da05bc5b90167015c0168aed188202cc4f380bb1042207c3b99285016e30e42db85ef011e30fc53780b51fa613d400b8bb5279e17240cd8c3d0b5a00ec179855d0afe1ea416240b7988202ec410877f0ee600b457688b7016e29ba05dc05718823f4c96840b780a22ed2059c02d15da4f2c4108773016a03649eb8bb4801300248ca40b18012067a014c009005102b60048830815700243da408580120212053c0090bb9025e0049098812b00248624077801231ca032c00919ad018e00480c480bf0024958404f80124a8a021c0430c6d00fe2a982d1129a17dc8af817f007e08141d7403b8076009c0018009004a17bc8d0865f0caa197433080b70d6a0fc403b403b8076005c013808f00be13d49e588270dda013c5bc8a43000608c477892090b5a2dd2027c0270076005c27a80030462259201dc6730d32009c01d804f23a500ee41386ed004e157402f907d07c6023c3ef819500c6113c85185f5040241cc1ba85ef005a1a5402b84bb0b0e000c11885ad18da445409480650c5a025476d83270075025634a805f004e157483e907300ae12ec1f1808f0fbe06540318003046217bc22f90a303c61cc42a084d50206209c3c380db00be009c1f185ef0aba31b4203907d011e1f7c0ca806308be428c2fa907306ea015c33882530632059c13183c680cb20843bf81731bc230a45a240638012428c356859b0595017e2db8026807708c411e4027800a009c8364033864e2dca013c057006600ec0318009004e0c54032899700061b4c3da8a2700be2762032c027235a009c0328067a3662dca032c673004e4b4441087731c6e326459f4063920a000a01dcf71000500d627a8016806700ec0138acd065e2b7a00bc017006600d49ca40178006393c00b405b866e015a01ac035025e005a01ac01700ae00cc0338c470b76312c01a8c3700b616e40ae8c44806b015c019801705ea16ec6258535188610e40338c4700b600d42dc8c44806b015c1be8a02806700b404b8327002e00cc01a806185ee000a01ac0330006005c42e874f0b7616cc21984fb171e4aec5c54033806a018c03081a50066019c032887300ad01960318cb1043232b2031c00300c60192033c5b3002d018e00b85b300c6005c36581430012018c01a8067002e1b2c01485bb00ae33ec67c8cd5095a32c2033c009002e1b2c014862700e6019c00e8cf680cf002400b85ff012a31ca031c009002e1b2c19d820718e501861918022806b005c2dc8066806716ec00bc017006600d445b80ac806b01842db80a6806700d40318033011e2fba019c035002e4f2c41087730162018c016803300c1018e01a806301da005a01aca5d006a0c8c5384063806a02cc031801700c202ec2db80a70bc21ab401a8003116e217c05540bb806a31241918bf28167002403080b31e9e021400140b3816600b405d40b38166005a05dc03506462bba059d3cb01662082028d3cf27ae066c028406380ca29c2030c017005a01840318145005a018c5908017279620845fa80b38ee602c615182b90153066c01e4063806a005c05480ad116e02c453893cb10421dfc031818f176d02c600b80a9015a22dc03280a9002e02b49e588270dda20843b987e900c6034a056c035005a02ae04b8aee81530184053c035188a019e1918bee80c7066c016806100c6019c04bc32315b5019e00b8ee710ae2fba031c01700c200b401a8c4510ae2bba030c03500c6312c01a8017005a16b46238057016a19d425d93cb12be1d542ff90db1042209c21b843902ce094c3b987890416097c8488bb700c24bcc197816080c7018c1918bf480c7023c2d6806300cb0c8c52e4063802e09e419190db17e1018601a8aef279e2eda01ac03500c204847b8803500c22aa40018009006a01845f7802d163e005c18a86d30f6a017c6784061820a005a02ec28b005a3ee445c4035809e017400b87470ade00b418a85b716422aac67d803500bf4f2c410877f0f221d5c80e405d8006005c016805d0ce60c543698fa1143a2b3c5f98e37195d017600b86730006000618186d3228600047c18544809f08c40014017802e33fc02785b719e9013e5fb8067002e33fc02786d100ba06c4556405d8012013c00b8cff062a181c67e86d10bd61b0c5fb82031ec22c8c0a582e71cc5012e2d8928509f60b8200bc01719ea017c047804b070a17bc67e85f9155a189c5fb820300ba16b403980e51ce10176004805c8097002402f8cfd002e33d40478aad0bde012c32e855f0ab6205414b807117ee1e8c10188030eca000c4aa91a11899012e00b8cf500be33f40478aad0bde160c03080a51bbe2fdc10181350096013e0278bf680c32fdc00b8cf5011e2ab402f8cfd040617bc2c18f27033600b4591804f0dca0c5409481fb25860c5402b801719ea189c09a841719de113421c920e80bf0024356801719ea17bc5fb805d80064684027404b862a085a00bcbf700961ff400b8cfd21360074556401780961dcc3f48017155a00b46628b22802f005c0cd805c802f257400b8b23212e438202ec0810dee013a00bc57906ea005c9de404f86463132025c80d009e017400e8cb9035e3d0c67e84330c5617d489393bd00960744061913e80bb00b45918aad0012) (q (ReplayFast.packedGroup 6 0x4e0108001002600ec01240138042000401d82d12796209c376878910421dcc01080010b6e013427a8017002600fc0208a6714ca16b44bf8db512a6298c206832b129a061c7ef4041a796207c94288210ffa014447c8c110bde16b4606804112921964331866708ce08040e4819902d101469e588270dda482413c897f0b5a302a01fd3cb104e1bb452a8bbf178225fc6da895304ea046a009c02109ea005c9e58821103e1dcc33980010b6e01349e793d71c6e0c8c0cd846b08e216b47be80570bde15240e48583070a004c05b805300a229e401f8a7680a7318c2a98c6680a3172463089f105e6040201dc6d309ea005c35781e48043008405a8051128200ea028c02121fa02d2010c0010b6e00042d693cb104e1bb41918bdd14b248245f040158d9e01ba000c02d002a00040028c2d0646008200ac00321fa00140338001804e000c87e804d0006000406d80d501b24f2c4108773000a1a5402882f300ae005453a8bbb279e067402980b30b9a42dc2de40538ce6001425d93cb104e1e1c40f82d108a23df40298c5903d200340ef874b264a08943798359071a01641e34053a796207c3ba8005020206ec8998c5c802b014402680030002015c191800527962084530867305e6036c06a80d910561e5440f87750ebe148c27a846b002e076c5f48053067e08bc0ac8083056e08aca0082010a9241f460280150aae300c043812c80a700140dc88890b6213ec0dd8c0280a30014026800101b200b44ec83230d5500069e588210ee601349eb87c505760afc3238649011a13d423b801706ea000400180050d2a29840288c070d9e111c37485a90a8d01469e588270dda00140298c0521fa4af44668bba80034f2c41087c5011a13d400b86af009a1dcc15d864908ee0dd43218647057e4f5c41386ed000600141798a6100a2301c00080531776301436f927c80a3111c04b8d6526f622243848057028e404c391404d800600b4026808f00ca28d402880dd01362b3c4bf827104f219fc05a409b805a014406e804d011e019451a8231025609e486d85ad00f9019601a8003009a00b402880dd00ca13ec6da8acf0aba4424026800300a23bf4032c02d01ba01d45678065011b12ec02b40759dca4d3404785e30aba07241f381b7124e16b401d861d054e1ea432c82e480cb4b4441386ed1dca4d3401685bf0bf225fc3158271086619fc012863b06ee16b4018819904023754570832315e901360018005005a014456f804d00ca1b4c03a4065805a03740028acf12fe09c433f8af300bb0c8c56f4051800a000c2db838f0d9e00b427a80170bd62b7c056804d86462bca009d30f113a371c0324005800a4f2c41087fd0a9a004c02e885703361fa4078400580ba215c9e588210fd2001441386ed0efe1dcc00980510119001602e82d90136041402e8005279620843bf8773002602e408180510f264ef410882f3009a037c0718be101ae10cc02b805d2796209c3c388210ee6004c10f84bb06fa13d476483c50796005c0d481a103ee0f8c05f8175054a035415d40bfa4760fdc81640b9802617cc04d806d020a01749e588210efe1dcc34a831b01020144014818d0daa01340a4896d0a761bf48cc409ba2c2004a046c19b22ae0a3c0698c1080bb00b49e588210fd2017405c819b0ffa2b3c009854d01e101ee17c8f0480bb004c356805d0d2a013405f8079810a000a026c013000a0abc9e588270dda20843f4862700261ab403b8081063617cc34a806d0daa01e40cd9157035e09c431685f5011602340a8814d009a026a03cc081063617cc2b985790a920dd403d8f43035e100c4b681c103a204dc0a6405d805a00149e588210fd2004c14591570336017405c4075862a02aa017c4eb002d004e082802d005e01e400993cb116e2084413882b01ba1d7c376879524fa09e44bb80eb0bea103c1308159241225fc1918acf15c2179410a90190fae4e0c10081a700ea2552017c02d00f200bc00b80e5000a4f2c41087fd0026037456a813b21362bd45678563117e199c13f40e5916e01e603c817b00f200b45188a55000a4f2c009881f14f619cc09d8a7703d202d40738e370ac6263445f82f3058901e60168079064628ba03cc01310ae06840d493cb10561e5441087730fd2000c291832314ce01e419f88ef06560ca430180ec80f31a540098005279620843b9881f250a215c19181a114ce04ec53181e90ce606a43f482d104ee03a4363832b0c0607b4006805705e60de403c825901ca22b2076c28501ca015c15d8379054a0962074c0130d2a000c2918005279620843b988570646299c13b813b14c607a40d081a9104e1bb43f482d106561b143158265081a1eec0f68215001a0bcc03c80e505760a9411283790875039606c8a58802700b407280132796207c6eb87fd0fd2000c0748a65145e296433993632632192c1ba837b06fe0a9412d870881d3039400993cb103e00b419180e794aa28c453c80b50ce6232a072c02d0006375c66280130ffa1fa4567936306ea1c241e68f85108a16c4570401380060394223886f0ade004c00b84f506460a42072c44710de1ab42f0885f0ade2304009803481a3128c02b40cb8dba354c19d80cb17460cbc60440cba1fa317a02fc5f300bd031e5d6832f1825031618d87f8817b265c0aa899c817706940c840b38006) (ReplayFast.packedGroup 6 0x4eac027820d001e4482018c1ef001700042dd8001002a00ac02884cd0062074c0ff85b30b72002c83a83ad1d0e495c04c80a501260152005c001006216cc8df8fa9006e01240be800a80ab028c91e829d00a6179c109400b9f52493c923835b08224eac02c86f3264a1e5c00583d5013a495a024c001005601442668711248e46fc018817d0042012490d91212306055c144925700e60b0c2df8209241d01260008015005601442668711248e4eac7d4805b07e240bc0fb8d57043e1bcc13393250016495a018c00d000246fc9d58fa903e616cc2dc921b1b1e1bcc37a87972706018c923805b06be4164044902f00d201241f883fb0062493c1a8836708220f5403280550e1e1102032c5bf03ce0874039844080c700040158051099a4a843889257249e09540278dc880a300042d99253005601447358fa901aa48f428d8e87085601e4074800121a21ae478d840080a7001401c871a80a30144929404f82b2460a015c04f24a600ac028d24701be3ea2015cfa900020084735804f24a64eac06a923d0a363a1c1b090710126028c215853500564bdc92b92550d76460c0e5852909fe1442027c001000601442919183009e00b42dc9059277a44847f891bf0e1a3ea2028c0010006008436585451cf6016a027c001005a3a64026869f009e16e42d98e6b07fe0ff42f28009008d013e0168e9900b6013628090c900021a7c025c57d00c5010e17a800080833a1c7fa90a901ba42ba01fd1bd237602847b1403d8cf619f4035403b8b72000201ac039132100be78680e32155009e4c481a5138500960e780cb1de500862d98000803b16ec000401588ae000a000c00308ae00b402980210002157401280150bca00740418323016a13d42d680170f521cc40ea802e800300940008027034a026a013c0250002007415180210bca020ca0180970d1e158c0f4802709ea005c0ea80a6804f007419180b4804b008400a85e500da1ab4016801d0106013404782a3000200f40cd93cf28061dc404b877d0d1e158c89f93bd0252018c6f0820100f50086016801d00420094026808f05460004054934e804b0084016801d006a020c16880150136014c01280270a9a00fa013c01d006a17e4021803e804b0a8c0108097010e154c3d1931b0ffe1ff414d87b1101a4f3c0ce862b01ca36847ef401d805a009c0378015006a020c032801d0076009405680410b5a13740004041804201bc16880970aa64824406880f09ea1ff43d88949108a15ec1668fde804b00ec032806f004a01c402080970bfe1374000855d04f2482440684f50ebe005c05b822a80831794037803b00820192012c03b00de019401285e5008316b40288000804b179404b85ff09ba00042ae80c918da13d400b401d80ca009c01a808305a20c6c04780810002007404b867b0bfe1e9c6be819b0352455c138862d101a203c3b987b126b60aec3a1837b054a07c200ec08f0002009c01a8083004a000c020801d004101060d981c103d202042f9831b0d5a44fc9de80c501860bcc06b81d1058a013c27a802e804b020c013802522ae0a0c3c9913f03463fec0b884f501163e0201ac015012200d200ac003008203f4020802d002a0c8c03240158b6e000402080f1002a1ddc3b6832301f6502c01d401580820c8c02085b7000203c407d803b034a005415c87f11cbd00563b287950b6e000429181a5108e0ae406c80db0c8e08bc2bb82710fce22240258014808300b4033806f016a03c400185b7000213d403a80851e960102078c0ff01e202d207fc0f101fb0c8c01340fb810a13d403a40f18b6e03c207cc01718d903ae07590a881ef036405d40f5a4c2499c272915281d303a492740f39e52448c06f911c81e300e400040efa486028492640ed81421f248bf40eb9e1a0284855407980f200ba074d25509ca454202bc3c700ad039e1e2805681cb10dc02b40e38772015a06fc3bb00ad03761df805681ab0f0402b40d3897a015a067c43900ad032e1d98056818f0e5402b40bf896a015a05cc4db259d005e1f18016811704e400b407988be005a03ac6af002d017e2f28196809b017c0b980790d5e013202fc04d0116019403a85f50d5e189c047800101020f8c4048ef906ea10cc211862b101a1fa42bc819b0646455c033805f222501d603a808b8042023c00e800080eb0c6c0268075011501360268016816f08046af405380ca0cbc0298003064643f40334051834a13742fa9019040249e409e83110ec1013627a8050807f16b4000402180420134191803e8003000406540ad800203f2048c0010121026e00080f4812f000414b408d80022a8a043c0011a35020e000892e80eb000445e406f80022f0a033c00115f501960008ae680a70004569405180022c62026c00118d101060008a7c807f0004609403b800229a201ac0011829009e0008be2804b000447f4021800203ec0634005824e04fa000c005011e0002002c021004a001401389ed06462762013c04d0ce6009c27a80170d5e000c0008085097e4b4441386ed10421f14449819b1c6e03640028c071202192482481ae804f0094002906e804b000c7b880008043000404793cb10421dcc0268021057e033c9de80008043009c17980010336455c009c1f305b500060018021006a009427d8013000216dc03a40258002004c2ae91090ce1))) (q (ReplayFast.packedGroup 6 0xa00bc3270bfe007406b401588d611a40de82ba80030284000401380960002008c0910001003e0fe8000801b07ec000400b80b20002004c037000100160218001803a0044004800106ea00e40028877002a003c01090bb0c4500161ba80030076008404d8073000a3ebc06e80ef1fea002a000c00f03160044004800d0006025c04780af0076008400d801f000213d400380250bfe005c00980270436036490980230406289a00bc011001e023c057802100e6005c7aa87de804f003404b802d2486432485940258006003404b8009004200ec0088001000e1d34034400791a2069406c81c48003026c01e800d012e003c24f800101b200940358ab908a211dc9908006804b003c04d800d093e17fc0128a9f08a2031c23b87c70f961e243bc863d0b210096a08860f000d007e0088009001e00ec016801f147201541918006803f006c001809b004200f401d802d003e01ec1918ae0803f026c01685ff003e0174037401fa822152c3f387e90eb220342c88977018e022200dc00300420044004803b005a006c06680708037026c0068097012600b400d80e30002023455e854b01b2299c51d807f0ee1006e04d803d001a025c00f80d90036062200fca29034a071200dc09b001a148c24f80d901ee021466f8451018e11dc3e387c30f961e1c3ba879501ce015c2438489081a141c085824104e60cfa00ac00909ea004e008805f004200ac332801a8023000c049818b00ed0026001803b0042026c016808700122c4458b807d161617fc01e854b018e15ec39787f50f62066c3f4880f282225dc1ba81af1469002600480030126008405180730e363a8c03b40098006021c01d8021001a025c0048a0b141e282410c89908013000c043803b0042026c291801500122a5c54a8a9b151e152c063857b1f861ec428385030a0a203c30084f9042900260018021013600440098009008200bc06180ea8013003c0c58093007600840068097011e00b4023814701560022009c003002200940078013003d0096007809b011e02bc01d8021005a08e47f2804101d5007e0ff8269013d005600180250006008404d800d00222a5c5478015018e3e92008c003003e021c01d8021013609e47c981f903e601240568f63075a00440d28cbe803f00ec010809b005a0c5c6618a9b1f4a06941d5801f1ec5009604d8021007a00ec006849f0222041c01283171992330c54d8ca7034a33143e7848b0e5d0096043803b004200942ff8cbf152e33143c74025810e0e641918a588037003c04782de801f000c010809b001a02cc007802d012e01349ef80a6801f008404d800d001e00560498ff50f59003e010809b0166024c03b800d012e00549ef803b016a003404b802d002a4f7c00d80210076007402d85370866003c0128989137a018c01c88c2801f003404b8a0f0072003a012c00d012e00549ef8021004a0c9c0364025801a00549ef80210076007402d85370866003404b802d0036003c4368034802b0034010803b003a016c29b8433013602cc04b80930a4600b458e800f002a3e2c0128029047200fc02280ed1f4a3ca42418089004e00e41938b6c804f02241938b7e804b01cc02990ea802b003404b802d163a024c00d8077000208e401f81a5002a009a007c09b001a025c833911b24724904241806b142a280c50c400d81620304006808900ce027401d8021024a4f940368083018e152c2ff81c70c55003604e800b00420074006809b001e4a7c064400f801a026435c801d013a002c04d9117011600ec01080cb001e10742108079035a02e405e80a901e9003e04e800b003a444c012800e8197107c73589088193022c14092a90929003604e800b00423fd400680db039d003e90b833d22f9003604e800b003a07cc0649113080e027400593e500423fd4079800d02c6003c12e820c8193027400580211fea019c049854309f604949f280f3001a0b5495d89c480cf000c00e80210192019c5d340c9803a026c04e800b00423fd40648067864e019a064cb8516f2031c068924880cf02740058021003a019c001809b1fea0224063924901a2021a04ec433013a000a061c3f70015030604d8002816302c400140a18186032c06080a10191032e06580d51f2d030e7ca922101be489205fc093000502f606180bf014902560498d890179012e04a804b0a01038e03b8aba817b3c6429f4095a1920b0404a40a9814a00e40544001817a000200ac0152395036e00a83188183030400040d7802a44e2064c123000103160aa80008187045c00040b7802a1daa05ac01523b902ce00a871c81630c8400040ad802a099a054c01520d9029e00a893c814b00548e940a3879e000204ec4250001026e29a800081334bdc0004097899e0002049c6cb000102463508000811f1a2c000408b8d120002044c0150165021e00a80b4810b005462e4083802a27b2040c01513e501ee00a8af480e3005457c406f802a2bca036c01513dd01a600a8c5880cf00546314065802a2d52031c0151371018600a8b5280b31aa40004055802a28c2028c01514ed013e00a8a7a809300543b4403786120002018c01521ca3b6a015c5e501f1002e000800b00c200aa005c001006e00c4005802b00a2133474c802d0d3e16cc2dc83ad00b602c41598886806f07e40054031880e486c018800d04a2) (q (ReplayFast.packedGroup 4 0x140018001000e0c9c5ce4007801200440008039001a13d403a800b000e2932006c3270005002e05f8076800702fc00180870002004400580210012001403680650072034c0e1870b00ee0142001c001004201a2000c03b000a004400580bf003a004c3858001000600345d08b7901b200e405d807714a10036000800b00261c2c00e80bf007600441938087010a00e40e18077009d000e000800d001e007401d80050012004450789c9145200e442591571339000601d80050012004400b8001002a018c4e184dd018a000a00ac015000200ec0028009002202d40028009007221b450180c5019e02da00ac001000a00240b740018016004c38580bf000a004400080190072005200cc017010e137403b83271485000600b80bf001600ec002801100060004043806119321ddc3b886ed250a18ac42087348003004c01d80050b0a00cc006800f00760014004801101b20c9c000827922ae292a000c00300161c2c85280010f6e025200ac0d907b2192400a4013803a004c069801b0026034c01d8005001202d400b867b0072152ca088a030fce00640c9401b800a002400d89c8802700140524011800a00c2000c01100164294009800080370c9c0404017800a005c30285ff0012007401d80e113922eac5d08b7901b200e405d8a510146) (ReplayFast.packedGroup 0 0x2d007600840038001000600141938b74800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39698 : (runProg 6 (evenMask 217) (s39698,get4 s39698 0) p39698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h3 h8 h28 h30 h31 h46 h63 h64 h68 h75 h78 h80 h84 h93 h100 h102 h106 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s39698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z6938 u80 80),(R u1 Z4 1)⟩,⟨Z1023,(R Z4847 u100 100),Z7627,Z1023⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5570 u93 93),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2832,(R (R Z6312 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4043,Z7092,(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5249 u100 100),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2204,(R Z5677 u100 100),Z2204,Z2204⟩,⟨(R u57 Z3032 57),Z6516,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4422 u100 100),(R Z7211 u75 75),(R Z519 u3 3)⟩,⟨(R u84 Z1435 84),(R Z5355 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 Z2407 63),Z5838,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3373,(R Z6732 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z819 1),Z4715,(R (R Z7447 u28 28) u80 80),(R u1 Z819 1)⟩,⟨(R Z1734 u38 38),Z5476,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2602 116),Z6080,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3593,(R Z6814 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,(R Z6982 u28 28),(R u65 Z24 65)⟩,⟨Z1077,Z4884,Z7705,Z1077⟩,⟨(R u71 Z2012 71),(R Z5594 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2875 u127 127),Z6360,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4246,Z7122,(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5280,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z5754 u106 106),Z2243,Z2243⟩,⟨(R u116 Z3106 116),(R Z6566 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),(R Z4478 u100 100),(R (R Z7252 u28 28) u75 75),(R (R (R Z594 u68 68) u75 75) u80 80)⟩,⟨(R u31 Z1556 31),Z5394,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R Z2453 u127 127),(R Z5954 u68 68),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3424,(R (R Z6750 u68 68) u75 75),Z3424,Z3424⟩⟩,⟨⟨Z873,(R Z4785 u93 93),(R Z7479 u80 80),Z873⟩,⟨(R Z1791 u3 3),Z5496,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2647 116),Z6144,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3647,(R Z6838 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R Z7039 u75 75),(R u1 Z43 1)⟩,⟨Z1123,(R Z5210 u100 100),(R Z7745 u28 28),Z1123⟩,⟨(R Z2055 u8 8),Z5623,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2928,Z6408,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z405 1),(R Z4322 u100 100),Z7152,(R u1 Z405 1)⟩,⟨Z1317,Z5314,Z1317,Z1317⟩,⟨Z2259,(R Z5775 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3208 126),Z6638,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4590,(R Z7284 u75 75),(R u78 Z683 78)⟩,⟨Z1643,(R Z5426 u93 93),Z1643,Z1643⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z5988 u68 68),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3475,(R (R Z6769 u28 28) u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u84 Z902 84),Z4806,(R Z7527 u28 28),(R u84 Z902 84)⟩,⟨Z1833,(R Z5518 u93 93),Z1833,Z1833⟩,⟨Z2735,(R (R Z6196 u28 28) u75 75),Z2735,Z2735⟩,⟨Z3696,(R Z6865 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3995 u93 93),(R Z7069 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5229 u93 93),Z7804,(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2123 121),Z5643,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),Z6452,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4383 u93 93) u106 106),(R Z7184 u75 75),(R u78 Z472 78)⟩,⟨(R Z1391 u75 75),(R Z5335 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u46 Z2304 46),Z5807,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R Z7407 u80 80),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5447 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z6034 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R Z6795 u68 68),Z3530,Z3530⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z4824 u93 93),(R Z7589 u28 28),(R (R Z942 u3 3) u20 20)⟩,⟨(R u102 Z1903 102),(R (R Z5548 u93 93) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2800 126),(R Z6256 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3760,Z6893,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z6942 u80 80),(R u1 Z12 1)⟩,⟨Z1046,(R Z4862 u106 106),Z7640,Z1046⟩,⟨(R u7 Z1981 7),(R Z5575 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R Z6324 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z4198 u93 93),Z7099,(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨Z1217,(R Z5254 u100 100),Z1217,Z1217⟩,⟨Z2213,(R Z5685 u100 100),Z2213,Z2213⟩,⟨(R u121 Z3047 121),Z6530,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z550,Z4434,(R Z7222 u75 75),Z550⟩,⟨(R u84 Z1440 84),(R Z5361 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2423,Z5843,Z2423,Z2423⟩,⟨Z3380,(R Z6736 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z827 1),Z4769,(R (R Z7452 u28 28) u80 80),(R u1 Z827 1)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5481,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2629,Z6100,Z2629,Z2629⟩,⟨Z3610,(R Z6821 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z6993 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4891,Z7712,(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5609 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z6374,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4263,(R Z7129 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5286,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,(R Z5759 u106 106),Z2247,Z2247⟩,⟨(R u116 Z3117 116),Z6610,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z599,(R Z4506 u100 100),(R Z7265 u75 75),Z599⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5399,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2461,(R (R Z5962 u68 68) u75 75),Z2461,Z2461⟩,⟨Z3430,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3430,Z3430⟩⟩,⟨⟨Z884,Z4790,Z7489,Z884⟩,⟨(R Z1814 u100 100),Z5501,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2693 116),Z6154,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3654,(R (R Z6843 u28 28) u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3943,(R (R Z7043 u28 28) u75 75),(R u65 Z68 65)⟩,⟨Z1127,Z5215,(R Z7750 u28 28),Z1127⟩,⟨(R u102 Z2071 102),Z5628,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2947 57),Z6420,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4342,Z7157,(R u65 Z430 65)⟩,⟨Z1336,Z5319,Z1336,Z1336⟩,⟨Z2274,(R Z5780 u106 106),Z2274,Z2274⟩,⟨(R u126 Z3301 126),Z6652,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4602,(R (R Z7297 u28 28) u80 80),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5431 u100 100),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨Z2507,(R Z6002 u68 68),Z2507,Z2507⟩,⟨Z3498,(R (R Z6780 u68 68) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z906 84),Z4810,Z7543,(R u84 Z906 84)⟩,⟨(R Z1843 u52 52),(R (R Z5524 u93 93) u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6212 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3713,(R Z6871 u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4003 u100 100),(R Z7074 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5233 u93 93),Z7814,(R u71 Z1167 71)⟩,⟨(R u46 Z2141 46),Z5648,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2964 121),Z6472,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4399 u93 93),(R (R (R Z7192 u28 28) u75 75) u80 80),(R Z490 u106 106)⟩,⟨(R u84 Z1422 84),(R Z5340 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨Z3327,(R Z6717 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z746 71),Z4675,(R Z7416 u80 80),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5451 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R Z6044 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R Z6800 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z952 84),Z4830,(R Z7593 u28 28),(R u84 Z952 84)⟩,⟨Z1923,(R Z5553 u93 93),Z1923,Z1923⟩,⟨(R u126 Z2809 126),Z6272,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3776,Z6898,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,Z6955,(R u1 Z16 1)⟩,⟨Z1056,(R Z4866 u106 106),(R Z7648 u28 28),Z1056⟩,⟨(R u7 Z1990 7),(R Z5581 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,(R Z6334 u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),(R Z4206 u100 100),Z7104,(R u71 Z321 71)⟩,⟨Z1222,(R Z5269 u106 106),Z1222,Z1222⟩,⟨Z2221,(R Z5690 u100 100),Z2221,Z2221⟩,⟨(R u121 Z3060 121),(R Z6544 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z557,Z4451,(R Z7234 u75 75),Z557⟩,⟨(R u126 Z1539 126),(R Z5376 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2434,Z5848,Z2434,Z2434⟩,⟨Z3386,(R Z6741 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),(R Z4774 u106 106),(R Z7464 u80 80),(R u65 Z847 65)⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨(R Z2634 u52 52),Z6114,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3616,(R Z6828 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z6997 u28 28),(R u65 Z34 65)⟩,⟨Z1103,Z5195,Z7719,Z1103⟩,⟨Z2024,(R Z5613 u106 106),Z2024,Z2024⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6382,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,Z4283,(R Z7133 u28 28),Z387⟩,⟨(R u121 Z1277 121),Z5293,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,(R Z5765 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3195 126),Z6618,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4567 u106 106),(R Z7271 u75 75),(R Z621 u14 14)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5415,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u46 Z2469 46),(R (R Z5972 u68 68) u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3445,(R (R Z6759 u68 68) u75 75),Z3445,Z3445⟩⟩,⟨⟨(R Z888 u20 20),Z4794,(R Z7502 u28 28),(R Z888 u20 20)⟩,⟨Z1819,(R (R Z5509 u93 93) u100 100),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6176 u75 75) u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3663,(R Z6856 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3959,(R Z7048 u75 75),(R Z87 u68 68)⟩,⟨(R u7 Z1135 7),Z5219,(R Z7755 u28 28),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z6430,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z443,Z4358,Z7163,Z443⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5786 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u126 Z3305 126),Z6660,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4614,(R Z7357 u28 28),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1659,Z5436,Z1659,Z1659⟩,⟨(R u57 Z2516 57),(R Z6010 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3505,(R (R Z6786 u68 68) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z915,(R (R Z4816 u93 93) u106 106),Z7557,Z915⟩,⟨Z1888,(R (R Z5528 u93 93) u100 100),Z1888,Z1888⟩,⟨Z2758,(R Z6220 u75 75),Z2758,Z2758⟩,⟨Z3719,(R Z6880 u68 68),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,Z4022,(R Z7078 u80 80),Z247⟩,⟨Z1182,Z5239,Z7829,Z1182⟩,⟨(R u46 Z2149 46),(R (R Z5666 u100 100) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3018,Z6492,Z3018,Z3018⟩⟩,⟨⟨Z500,(R Z4407 u93 93),(R (R Z7197 u75 75) u80 80),Z500⟩,⟨Z1427,Z5345,Z1427,Z1427⟩,⟨(R Z2346 u110 110),Z5824,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3341,(R (R Z6721 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z4686,(R Z7427 u80 80),(R (R Z779 u8 8) u14 14)⟩,⟨(R u65 Z1704 65),(R Z5466 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6052,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3563,(R Z6805 u68 68),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z1001 84),Z4834,Z7607,(R u84 Z1001 84)⟩,⟨(R u102 Z1957 102),(R Z5561 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2816 126),Z6292,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3783,(R Z6904 u75 75),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z6965,(R u65 Z20 65)⟩,⟨(R Z1073 u93 93),Z4873,(R Z7690 u28 28),(R Z1073 u93 93)⟩,⟨(R u7 Z1996 7),(R Z5589 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,Z6350,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z326 71),Z4226,Z7110,(R u71 Z326 71)⟩,⟨(R u84 Z1226 84),(R Z5273 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2239 u75 75),(R Z5698 u100 100),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6552 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4459,(R Z7244 u75 75),(R Z569 u28 28)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5380 u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2449,Z5857,Z2449,Z2449⟩,⟨Z3413,(R Z6745 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z859,Z4779,(R Z7469 u80 80),Z859⟩,⟨(R Z1787 u3 3),Z5491,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 Z2640 116),Z6126,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3633,(R Z6833 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7018,(R u1 Z39 1)⟩,⟨Z1110,Z5202,(R Z7741 u28 28),Z1110⟩,⟨Z2047,Z5619,Z2047,Z2047⟩,⟨Z2914,Z6398,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),Z4306,Z7147,(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2255,(R Z5770 u106 106),Z2255,Z2255⟩,⟨(R u126 Z3201 126),Z6630,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4575 u106 106),(R Z7275 u75 75),(R u78 Z629 78)⟩,⟨(R u31 Z1574 31),(R Z5422 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨Z2486,(R Z5980 u68 68),Z2486,Z2486⟩,⟨Z3469,(R (R Z6764 u68 68) u80 80),Z3469,Z3469⟩⟩,⟨⟨Z895,Z4800,Z7518,Z895⟩,⟨Z1825,(R Z5514 u93 93),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6188 u75 75),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3670,(R Z6860 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3983,(R Z7058 u28 28),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5225 u93 93) u106 106),(R Z7763 u28 28),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u57 Z2095 57),Z5638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6438,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4370 u93 93),(R (R Z7178 u28 28) u75 75),Z456⟩,⟨(R Z1365 u28 28),(R (R Z5330 u93 93) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2294 u100 100) u106 106),Z5797,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3318,Z6680,Z3318,Z3318⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4642,(R (R Z7401 u28 28) u80 80),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u1 Z1669 1),Z5440,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2525 57),(R Z6018 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,(R (R Z6790 u68 68) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z935,(R Z4820 u93 93),(R Z7568 u28 28),Z935⟩,⟨Z1897,(R (R Z5544 u93 93) u106 106),Z1897,Z1897⟩,⟨Z2767,Z6240,Z2767,Z2767⟩,⟨Z3753,Z6888,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z4035,Z7084,(R u102 (R u78 Z288 78) 102)⟩,⟨Z1197,Z5243,Z1197,Z1197⟩,⟨Z2189,(R Z5673 u100 100),Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z6506,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4412 u93 93),(R Z7203 u75 75),(R Z514 u3 3)⟩,⟨(R u84 Z1431 84),Z5349,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 (R (R Z2370 u14 14) u38 38) 46),Z5829,(R u46 (R (R Z2370 u14 14) u38 38) 46),(R u46 (R (R Z2370 u14 14) u38 38) 46)⟩,⟨Z3355,(R Z6726 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R (R Z784 u8 8) u14 14),Z4702,(R Z7439 u80 80),(R (R Z784 u8 8) u14 14)⟩,⟨Z1715,(R Z5470 u106 106),Z1715,Z1715⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6070,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3570,(R Z6810 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z4842 u100 100),Z7614,(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1966 102),(R Z5566 u93 93),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2827 63),(R Z6304 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3789,(R Z6913 u75 75),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R Z6939 u80 80),(R u1 Z5 1)⟩,⟨Z1032,(R Z4859 u106 106),Z7629,Z1032⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5572 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z2833 63),(R Z6318 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4190,Z7095,(R u7 Z314 7)⟩,⟨(R u84 Z1209 84),(R Z5250 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,(R Z5678 u100 100),Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z6518,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,(R Z4423 u100 100),(R (R Z7217 u28 28) u75 75),Z546⟩,⟨(R u84 Z1437 84),(R Z5356 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 Z2413 63),Z5839,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3375,(R (R Z6733 u68 68) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z821 1),Z4722,(R (R Z7448 u28 28) u80 80),(R u1 Z821 1)⟩,⟨(R Z1737 u38 38),Z5477,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2611,Z6082,Z2611,Z2611⟩,⟨Z3594,(R Z6815 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,Z6985,(R u65 Z25 65)⟩,⟨Z1079,Z4885,Z7707,Z1079⟩,⟨(R u71 Z2013 71),(R Z5595 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2876 u127 127),(R Z6362 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4247,Z7123,(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z5282,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R Z5756 u106 106),Z2244,Z2244⟩,⟨(R u116 Z3114 116),(R Z6568 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4479 u100 100),(R (R Z7253 u28 28) u75 75),(R (R Z595 u75 75) u80 80)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5395,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2454,(R Z5956 u68 68),Z2454,Z2454⟩,⟨Z3425,(R (R Z6751 u68 68) u75 75),Z3425,Z3425⟩⟩,⟨⟨Z881,Z4786,(R Z7480 u80 80),Z881⟩,⟨Z1805,Z5497,Z1805,Z1805⟩,⟨(R u116 Z2649 116),Z6148,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3649,(R (R Z6840 u28 28) u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R Z7040 u75 75),(R u1 Z44 1)⟩,⟨Z1124,(R Z5212 u106 106),(R Z7747 u28 28),Z1124⟩,⟨(R u102 Z2058 102),Z5625,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2941 57),(R Z6410 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4330 u106 106),Z7153,(R u65 Z418 65)⟩,⟨Z1325,(R Z5315 u100 100),Z1325,Z1325⟩,⟨Z2260,(R Z5776 u106 106),Z2260,Z2260⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6642,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4594,(R Z7287 u75 75),(R u78 Z684 78)⟩,⟨Z1650,(R Z5427 u93 93),Z1650,Z1650⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z5990 u28 28) u68 68),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3488,(R Z6771 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z903 84),Z4807,(R Z7530 u28 28),(R u84 Z903 84)⟩,⟨Z1836,(R Z5519 u93 93),Z1836,Z1836⟩,⟨Z2738,(R Z6202 u75 75),Z2738,Z2738⟩,⟨Z3707,(R Z6866 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3998,(R Z7070 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5230 u93 93),Z7808,(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z5644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z6456 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4387 u93 93),(R (R Z7188 u75 75) u80 80),(R u78 Z477 78)⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5336 u93 93),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2306,Z5808,Z2306,Z2306⟩,⟨Z3323,(R Z6713 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4655,(R Z7412 u80 80),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u65 Z1692 65),(R Z5448 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2544 121),(R Z6036 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,(R (R Z6796 u28 28) u68 68),Z3531,Z3531⟩⟩,⟨⟨(R Z943 u3 3),(R Z4826 u100 100),(R Z7590 u28 28),(R Z943 u3 3)⟩,⟨(R u102 Z1905 102),(R (R Z5549 u93 93) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2803 126),Z6262,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3762,Z6894,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R Z6945 u80 80),(R u1 Z13 1)⟩,⟨Z1047,(R Z4863 u106 106),(R Z7644 u28 28),Z1047⟩,⟨(R u7 Z1984 7),(R Z5577 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),(R Z6328 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u93 93),Z7100,(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R Z5255 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2214,(R Z5687 u100 100),Z2214,Z2214⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z551,Z4435,(R Z7223 u75 75),Z551⟩,⟨Z1443,(R Z5373 u106 106),Z1443,Z1443⟩,⟨Z2428,Z5844,Z2428,Z2428⟩,⟨Z3382,(R Z6737 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R Z4770 u93 93),(R Z7461 u80 80),(R u65 Z840 65)⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨Z2630,(R Z6102 u75 75),Z2630,Z2630⟩,⟨Z3611,(R Z6822 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z6994 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4894,Z7713,(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5610 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6376,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4266 u100 100),(R Z7130 u28 28),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5289,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z5762 u106 106),Z2248,Z2248⟩,⟨Z3120,Z6612,Z3120,Z3120⟩⟩,⟨⟨Z615,(R Z4554 u106 106),(R Z7267 u75 75),Z615⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5400,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2463,(R (R Z5964 u68 68) u75 75),Z2463,Z2463⟩,⟨Z3437,(R (R Z6756 u68 68) u75 75),Z3437,Z3437⟩⟩,⟨⟨(R Z885 u20 20),Z4791,(R Z7491 u28 28),(R Z885 u20 20)⟩,⟨(R Z1815 u100 100),Z5503,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2694 116),Z6160,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3656,(R (R Z6844 u28 28) u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R Z7045 u75 75),(R u65 Z69 65)⟩,⟨Z1128,Z5216,(R Z7751 u28 28),Z1128⟩,⟨(R u102 Z2072 102),Z5629,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6422,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,Z7158,(R u65 Z431 65)⟩,⟨Z1337,Z5320,Z1337,Z1337⟩,⟨Z2275,(R Z5781 u106 106),Z2275,Z2275⟩,⟨(R u126 Z3302 126),Z6654,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4603,(R Z7299 u80 80),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z5433 u106 106),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u57 Z2509 57),(R Z6004 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R (R Z6782 u68 68) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z907,Z4811,Z7547,Z907⟩,⟨(R Z1844 u52 52),(R (R Z5525 u93 93) u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6214 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3715,(R Z6874 u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4010 u106 106),(R Z7075 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5235 u100 100),Z7819,(R u71 Z1171 71)⟩,⟨(R u46 Z2143 46),Z5650,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6476,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z496,(R Z4402 u93 93),(R (R Z7194 u75 75) u80 80),Z496⟩,⟨Z1424,(R Z5342 u106 106),Z1424,Z1424⟩,⟨(R Z2342 u110 110),Z5819,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3328,(R Z6718 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z754 u75 75) u80 80) u95 95),Z4678,(R Z7418 u80 80),(R (R (R Z754 u75 75) u80 80) u95 95)⟩,⟨(R u65 Z1700 65),(R Z5452 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6046,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R Z6801 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z969,Z4831,(R Z7594 u28 28),Z969⟩,⟨(R u102 Z1951 102),(R Z5554 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6276,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3778,Z6900,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,Z6959,(R u1 Z17 1)⟩,⟨Z1062,Z4869,(R Z7651 u28 28),Z1062⟩,⟨(R u7 Z1992 7),(R Z5582 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2854,(R Z6336 u80 80),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),(R Z4214 u106 106),Z7106,(R u71 Z322 71)⟩,⟨Z1223,(R Z5270 u106 106),Z1223,Z1223⟩,⟨Z2223,(R Z5691 u100 100),Z2223,Z2223⟩,⟨(R Z3069 u127 127),(R Z6546 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z559,Z4454,(R Z7240 u75 75),Z559⟩,⟨(R u126 Z1541 126),(R Z5377 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2438,Z5850,Z2438,Z2438⟩,⟨Z3388,(R Z6742 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),Z4775,(R Z7465 u80 80),(R u65 Z849 65)⟩,⟨Z1771,Z5488,Z1771,Z1771⟩,⟨(R Z2635 u52 52),Z6118,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3617,(R (R Z6829 u28 28) u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z6998 u28 28),(R u1 Z36 1)⟩,⟨Z1105,(R Z5196 u100 100),Z7723,Z1105⟩,⟨Z2030,(R Z5614 u106 106),Z2030,Z2030⟩,⟨(R u116 Z2909 116),Z6386,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4286,(R Z7136 u28 28),(R u1 Z389 1)⟩,⟨(R Z1282 u93 93),Z5294,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2252,(R Z5766 u106 106),Z2252,Z2252⟩,⟨(R u126 Z3197 126),Z6620,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4570 u106 106),(R Z7272 u75 75),(R Z623 u14 14)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5418 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2472,(R Z5974 u68 68),Z2472,Z2472⟩,⟨Z3446,(R (R Z6760 u68 68) u75 75),Z3446,Z3446⟩⟩,⟨⟨(R u84 Z891 84),Z4796,Z7505,(R u84 Z891 84)⟩,⟨Z1820,(R (R Z5511 u93 93) u106 106),Z1820,Z1820⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6178 u75 75),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3665,(R Z6857 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R Z7049 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5220,(R Z7759 u28 28),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u57 Z2089 57),Z5634,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z6432,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z444,Z4359,Z7164,Z444⟩,⟨Z1355,Z5325,Z1355,Z1355⟩,⟨(R (R Z2290 u100 100) u106 106),Z5791,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u126 Z3306 126),Z6664,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,Z4630,Z7373,Z705⟩,⟨(R u1 Z1663 1),Z5437,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6012 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R (R Z6787 u68 68) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z917,(R Z4817 u93 93),Z7558,Z917⟩,⟨(R Z1893 u38 38),(R (R Z5529 u93 93) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2761,(R Z6224 u75 75),Z2761,Z2761⟩,⟨Z3722,(R Z6884 u75 75),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z4026,(R Z7079 u80 80),(R (R Z268 u8 8) u14 14)⟩,⟨Z1184,Z5240,Z7837,Z1184⟩,⟨Z2151,(R (R Z5668 u100 100) u106 106),Z2151,Z2151⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6494 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z503,(R Z4408 u93 93),(R (R Z7198 u75 75) u80 80),Z503⟩,⟨(R u84 Z1428 84),Z5346,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5825,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3351,(R Z6723 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z4687,(R Z7430 u80 80),(R (R Z780 u8 8) u14 14)⟩,⟨Z1706,(R Z5467 u106 106),Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6056,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3564,(R Z6806 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z4835,Z7608,(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1960 102),(R Z5562 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6294 u80 80),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3784,(R Z6909 u75 75),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z6967,(R u65 Z21 65)⟩,⟨(R Z1074 u93 93),Z4874,(R Z7692 u28 28),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5591 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2872 u127 127),Z6352,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4230,(R Z7118 u28 28),(R u71 Z327 71)⟩,⟨Z1228,(R Z5274 u106 106),Z1228,Z1228⟩,⟨(R Z2240 u75 75),(R Z5699 u100 100),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6554 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4462,(R (R Z7249 u28 28) u75 75),(R Z570 u28 28)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5385,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2450 u127 127),Z5864,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3415,(R Z6747 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z864,Z4780,(R Z7470 u80 80),Z864⟩,⟨(R Z1788 u3 3),Z5492,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2644 116),Z6128,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3642,(R Z6834 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z7023,(R u1 Z40 1)⟩,⟨Z1112,Z5205,(R Z7742 u28 28),Z1112⟩,⟨(R (R Z2052 u8 8) u38 38),Z5620,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u116 Z2916 116),Z6400,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4307,Z7148,(R u1 Z401 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5300,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z5771 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3203 126),Z6632,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4578 u106 106),(R Z7278 u75 75),(R u78 Z632 78)⟩,⟨Z1606,(R Z5423 u93 93),Z1606,Z1606⟩,⟨Z2488,(R Z5982 u68 68),Z2488,Z2488⟩,⟨Z3470,(R Z6765 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z897,(R Z4801 u100 100),(R Z7523 u28 28),Z897⟩,⟨Z1827,(R Z5515 u93 93),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6190 u75 75),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3689,(R Z6862 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3986,Z7063,(R (R Z163 u3 3) u8 8)⟩,⟨(R u7 Z1145 7),(R Z5226 u93 93),(R Z7765 u28 28),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5639,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),Z6440,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,(R Z4371 u93 93),(R Z7180 u75 75),Z460⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z5332 u93 93),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨Z3319,Z6688,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R Z7403 u80 80),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6020 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R (R Z6792 u68 68) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z4821 u93 93),(R Z7578 u28 28),(R (R Z938 u3 3) u20 20)⟩,⟨(R u102 Z1899 102),(R (R Z5545 u93 93) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2769,Z6244,Z2769,Z2769⟩,⟨Z3754,Z6889,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4038,(R Z7085 u28 28),(R u102 Z289 102)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5244,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2194,(R Z5674 u100 100),Z2194,Z2194⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6508,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4414 u93 93),(R Z7207 u75 75),(R Z515 u3 3)⟩,⟨Z1432,Z5350,Z1432,Z1432⟩,⟨Z2401,Z5832,Z2401,Z2401⟩,⟨Z3357,(R Z6727 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z811,Z4703,(R Z7440 u80 80),Z811⟩,⟨Z1720,(R Z5471 u106 106),Z1720,Z1720⟩,⟨(R u116 Z2587 116),Z6074,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3572,(R Z6811 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z4844 u100 100),Z7615,(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z1969 102),(R Z5567 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2828,(R Z6306 u80 80),Z2828,Z2828⟩,⟨Z3801,(R Z6916 u75 75),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R Z6940 u80 80),(R u1 Z6 1)⟩,⟨Z1038,(R Z4860 u106 106),(R Z7633 u28 28),Z1038⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5573 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u63 Z2836 63),(R Z6320 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4191,Z7096,(R u7 Z315 7)⟩,⟨Z1210,(R Z5251 u100 100),Z1210,Z1210⟩,⟨Z2209,(R Z5683 u100 100),Z2209,Z2209⟩,⟨(R u57 Z3034 57),Z6520,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z547,(R Z4430 u106 106),(R Z7219 u75 75),Z547⟩,⟨(R u84 Z1438 84),(R Z5358 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2418 63),Z5840,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3376,(R Z6734 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),Z4723,(R (R Z7449 u28 28) u80 80),(R u1 Z823 1)⟩,⟨(R u102 Z1744 102),Z5478,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2613,Z6086,Z2613,Z2613⟩,⟨Z3596,(R Z6817 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z6988,(R u65 Z26 65)⟩,⟨Z1082,Z4887,Z7708,Z1082⟩,⟨(R u71 Z2016 71),(R Z5596 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u127 127),Z6370,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4259 u93 93),Z7124,(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),Z5283,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,(R Z5757 u106 106),Z2245,Z2245⟩,⟨(R u116 Z3115 116),Z6602,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u80 80),(R Z4482 u100 100),(R (R Z7254 u28 28) u75 75),(R (R (R Z597 u68 68) u75 75) u80 80)⟩,⟨(R u31 Z1558 31),Z5397,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u46 Z2456 46),(R Z5958 u68 68),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3427,(R (R Z6752 u68 68) u75 75),Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z4787 u100 100),(R Z7483 u80 80),Z882⟩,⟨Z1808,Z5499,Z1808,Z1808⟩,⟨Z2658,Z6150,Z2658,Z2658⟩,⟨Z3651,(R (R Z6841 u28 28) u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3935 u106 106),(R Z7041 u75 75),(R u1 Z45 1)⟩,⟨Z1125,Z5213,(R Z7748 u28 28),Z1125⟩,⟨(R u102 Z2059 102),Z5626,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4331 u106 106),Z7154,(R u65 Z421 65)⟩,⟨Z1326,(R Z5317 u106 106),Z1326,Z1326⟩,⟨Z2261,(R Z5777 u106 106),Z2261,Z2261⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6644,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u78 Z686 78),Z4595,(R Z7289 u75 75),(R u78 Z686 78)⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z5428 u93 93),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z5992 u28 28) u68 68),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3489,(R Z6773 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z904 84),Z4808,Z7539,(R u84 Z904 84)⟩,⟨(R Z1839 u52 52),(R (R (R Z5522 u93 93) u100 100) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6206 u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3708,(R Z6869 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3999,(R Z7071 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5231 u93 93),Z7809,(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z5645,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6464,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4391 u93 93),(R (R Z7189 u75 75) u80 80),(R u78 Z478 78)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5337 u93 93),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2310,Z5809,Z2310,Z2310⟩,⟨Z3325,(R (R Z6714 u68 68) u75 75),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),Z4662,(R (R Z7413 u28 28) u80 80),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5449 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z6798 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u84 Z945 84),(R Z4828 u106 106),(R Z7591 u28 28),(R u84 Z945 84)⟩,⟨Z1911,(R Z5551 u93 93),Z1911,Z1911⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6264,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,Z6946,(R u1 Z14 1)⟩,⟨Z1049,(R Z4864 u106 106),(R Z7645 u28 28),Z1049⟩,⟨(R u7 Z1986 7),(R Z5578 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2842 63),(R Z6330 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4202,Z7101,(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R Z5256 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2216,(R Z5688 u100 100),Z2216,Z2216⟩,⟨(R u121 Z3058 121),(R Z6538 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z553,Z4447,(R Z7230 u75 75),Z553⟩,⟨(R u31 Z1461 31),(R Z5374 u106 106),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2429,Z5845,Z2429,Z2429⟩,⟨Z3384,(R (R Z6738 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4771,(R Z7462 u80 80),(R u65 Z843 65)⟩,⟨Z1767,Z5484,Z1767,Z1767⟩,⟨Z2632,(R Z6104 u75 75),Z2632,Z2632⟩,⟨Z3613,(R Z6824 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R Z6995 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4898,Z7714,(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5611 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6378,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4274 u106 106),(R Z7131 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z5290,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,(R Z5763 u106 106),Z2249,Z2249⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6614,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z618,(R Z4558 u106 106),(R Z7268 u75 75),Z618⟩,⟨(R u31 Z1564 31),Z5401,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u46 Z2465 46),(R Z5968 u68 68),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3441,(R (R Z6757 u68 68) u75 75),Z3441,Z3441⟩⟩,⟨⟨(R Z886 u20 20),Z4792,Z7494,(R Z886 u20 20)⟩,⟨(R Z1816 u100 100),Z5504,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6168,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3658,(R (R Z6845 u28 28) u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R Z7046 u75 75),(R u65 Z70 65)⟩,⟨Z1129,Z5217,(R Z7753 u28 28),Z1129⟩,⟨(R Z2081 u100 100),Z5630,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2949 121),Z6424,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z436 u75 75),Z4350,Z7160,(R Z436 u75 75)⟩,⟨Z1339,Z5321,Z1339,Z1339⟩,⟨Z2278,(R Z5783 u106 106),Z2278,Z2278⟩,⟨(R u126 Z3303 126),Z6656,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4610,(R Z7322 u28 28),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R Z1657 u80 80) u95 95),Z5434,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u57 Z2512 57),(R Z6006 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z909,(R Z4813 u93 93),Z7548,Z909⟩,⟨Z1871,(R (R Z5526 u93 93) u100 100),Z1871,Z1871⟩,⟨(R Z2745 u61 61),(R Z6216 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3716,(R Z6875 u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4014,(R Z7076 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5237 u106 106),Z7823,(R u71 Z1174 71)⟩,⟨Z2145,(R (R Z5663 u100 100) u106 106),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6480,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z497,(R Z4403 u93 93),(R (R Z7195 u75 75) u80 80),Z497⟩,⟨(R u84 Z1425 84),Z5343,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),Z5820,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3335,(R Z6719 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z764,Z4682,(R Z7419 u80 80),Z764⟩,⟨(R u65 Z1701 65),(R Z5464 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6048,Z2556,Z2556⟩,⟨Z3548,(R Z6802 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R u84 Z998 84),Z4832,(R Z7596 u28 28),(R u84 Z998 84)⟩,⟨(R u102 Z1953 102),(R Z5559 u93 93),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2813 126),Z6280,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3780,(R (R Z6902 u75 75) u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3832,(R Z6961 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1070 u93 93),Z4870,Z7663,(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R Z5584 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2855,(R Z6340 u80 80),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),(R Z4215 u106 106),Z7107,(R u71 Z324 71)⟩,⟨Z1224,(R Z5271 u106 106),Z1224,Z1224⟩,⟨(R Z2237 u75 75),(R Z5695 u100 100),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3071,(R Z6548 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z561,Z4455,(R Z7241 u75 75),Z561⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5378 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2440,Z5853,Z2440,Z2440⟩,⟨Z3390,(R Z6743 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),Z4777,(R Z7467 u80 80),(R u65 Z854 65)⟩,⟨Z1773,Z5489,Z1773,Z1773⟩,⟨(R Z2637 u52 52),Z6120,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3619,(R Z6831 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7012,(R u1 Z37 1)⟩,⟨Z1107,(R Z5198 u106 106),Z7727,Z1107⟩,⟨Z2035,(R Z5615 u106 106),Z2035,Z2035⟩,⟨(R u116 Z2910 116),Z6390,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4291,Z7145,(R u1 Z392 1)⟩,⟨Z1288,Z5295,Z1288,Z1288⟩,⟨Z2253,(R Z5768 u106 106),Z2253,Z2253⟩,⟨(R u126 Z3199 126),Z6626,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,(R Z4571 u106 106),(R Z7273 u75 75),Z625⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5419 u93 93) u100 100),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2479 u64 64),(R Z5976 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3447,(R (R Z6761 u68 68) u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u84 Z892 84),Z4797,(R Z7512 u28 28),(R u84 Z892 84)⟩,⟨Z1822,(R Z5512 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2703 116),(R Z6180 u75 75),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3666,(R Z6858 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3967,(R Z7050 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5222 u93 93),(R Z7760 u28 28),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5635,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2954 121),Z6434,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z450,Z4363,Z7167,Z450⟩,⟨(R u31 Z1358 31),(R Z5327 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2292 u100 100) u106 106),Z5793,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R Z3315 u127 127),Z6672,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4631,Z7379,(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),(R Z6014 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,(R (R Z6788 u68 68) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z928,(R Z4818 u93 93),Z7561,Z928⟩,⟨(R Z1894 u38 38),(R (R Z5530 u93 93) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,(R Z6232 u75 75),Z2764,Z2764⟩,⟨Z3743,(R Z6886 u80 80),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4027,(R Z7081 u80 80),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1186,Z5241,Z7843,Z1186⟩,⟨(R u46 Z2154 46),(R (R Z5669 u100 100) u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3020 57),(R Z6496 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,(R Z4410 u93 93),(R (R Z7199 u75 75) u80 80),Z509⟩,⟨(R u84 Z1429 84),Z5347,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5826,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3352,(R Z6724 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z4695,(R Z7436 u80 80),(R (R Z782 u8 8) u14 14)⟩,⟨Z1712,(R Z5468 u106 106),Z1712,Z1712⟩,⟨(R (R Z2584 u52 52) u58 58),Z6058,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3566,(R Z6807 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4839 u100 100) u106 106),Z7609,(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1962 102),(R Z5563 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2825,(R Z6298 u80 80),Z2825,Z2825⟩,⟨Z3786,(R Z6910 u75 75),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z6968,(R u65 Z22 65)⟩,⟨(R Z1075 u93 93),Z4879,(R Z7693 u28 28),(R Z1075 u93 93)⟩,⟨(R u71 Z2007 71),(R Z5592 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2873 u127 127),Z6356,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4235,Z7120,(R u71 Z328 71)⟩,⟨Z1232,(R Z5275 u106 106),Z1232,Z1232⟩,⟨(R Z2241 u75 75),(R Z5702 u100 100),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6558 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z588,Z4463,(R (R Z7250 u28 28) u75 75),Z588⟩,⟨(R u31 Z1554 31),Z5390,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2451 u127 127),Z5866,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3417,(R (R Z6748 u68 68) u75 75),Z3417,Z3417⟩⟩,⟨⟨Z869,Z4781,(R Z7471 u80 80),Z869⟩,⟨(R Z1789 u3 3),Z5494,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u116 Z2645 116),Z6138,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3644,(R Z6835 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7031,(R u1 Z41 1)⟩,⟨Z1116,(R Z5208 u93 93),(R Z7743 u28 28),Z1116⟩,⟨(R (R Z2053 u8 8) u38 38),Z5621,(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u116 Z2921 116),Z6404,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4308,Z7149,(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5304,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2257,(R Z5772 u106 106),Z2257,Z2257⟩,⟨(R u126 Z3204 126),Z6634,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z638,(R Z4582 u106 106),(R Z7279 u75 75),Z638⟩,⟨(R u31 Z1614 31),(R Z5424 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2497,(R Z5984 u68 68),Z2497,Z2497⟩,⟨Z3471,(R Z6766 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z899,(R Z4803 u106 106),(R Z7524 u28 28),Z899⟩,⟨Z1829,(R Z5516 u93 93),Z1829,Z1829⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6192 u75 75),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3691,(R Z6863 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z3990,Z7065,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5227 u93 93),Z7798,(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u57 Z2099 57),Z5640,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2958 121),Z6446,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4374 u93 93) u100 100),(R Z7182 u75 75),(R Z462 u14 14)⟩,⟨(R Z1389 u95 95),(R Z5333 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u46 Z2297 46),Z5802,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3320,Z6698,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R Z7404 u80 80),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R (R Z5444 u100 100) u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2538 121),(R Z6026 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,(R Z6793 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z4822 u93 93),Z7581,(R (R Z940 u3 3) u20 20)⟩,⟨(R u102 Z1900 102),(R (R Z5546 u93 93) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2770,Z6248,Z2770,Z2770⟩,⟨Z3756,Z6890,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4039,Z7088,(R u78 Z290 78)⟩,⟨(R (R Z1205 u8 8) u20 20),Z5245,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2196,(R Z5675 u100 100),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6512,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z517 u3 3),(R Z4415 u93 93),(R Z7208 u75 75),(R Z517 u3 3)⟩,⟨Z1433,(R (R Z5353 u100 100) u106 106),Z1433,Z1433⟩,⟨Z2402,Z5833,Z2402,Z2402⟩,⟨Z3359,(R Z6728 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z4710,(R (R Z7445 u28 28) u80 80),(R u1 Z814 1)⟩,⟨Z1726,Z5474,Z1726,Z1726⟩,⟨(R u116 Z2589 116),Z6076,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3589,(R Z6812 u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z4845 u100 100),Z7619,(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5568 u93 93),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2829,(R Z6308 u80 80),Z2829,Z2829⟩,⟨Z3803,(R Z6932 u80 80),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z6941 u80 80),(R u1 Z7 1)⟩,⟨Z1044,(R Z4861 u106 106),Z7636,Z1044⟩,⟨Z1977,(R Z5574 u93 93),Z1977,Z1977⟩,⟨Z2837,(R Z6322 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),Z4194,(R Z7097 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1213 84),(R Z5253 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2210,(R Z5684 u100 100),Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4431 u106 106),(R Z7220 u75 75),Z548⟩,⟨Z1439,(R Z5360 u100 100),Z1439,Z1439⟩,⟨(R u63 Z2420 63),Z5841,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3378,(R Z6735 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z825 1),Z4768,(R (R Z7450 u28 28) u80 80),(R u1 Z825 1)⟩,⟨(R u102 Z1757 102),Z5479,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2625,Z6092,Z2625,Z2625⟩,⟨Z3609,(R Z6818 u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z6989,(R u65 Z27 65)⟩,⟨Z1088,Z4890,Z7709,Z1088⟩,⟨(R u71 Z2018 71),(R Z5608 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6372,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),Z4262,Z7127,(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5285,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2246,(R Z5758 u106 106),Z2246,Z2246⟩,⟨Z3116,Z6604,Z3116,Z3116⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R Z4486 u100 100),(R (R Z7256 u28 28) u75 75),(R (R Z598 u68 68) u80 80)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5398,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2459,(R Z5960 u68 68),Z2459,Z2459⟩,⟨Z3428,(R (R Z6753 u68 68) u75 75),Z3428,Z3428⟩⟩,⟨⟨Z883,(R Z4789 u106 106),(R Z7485 u80 80),Z883⟩,⟨(R Z1813 u100 100),Z5500,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z6152,Z2665,Z2665⟩,⟨Z3653,(R (R Z6842 u28 28) u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R Z7042 u75 75),(R u65 Z66 65)⟩,⟨Z1126,Z5214,(R Z7749 u28 28),Z1126⟩,⟨(R u102 Z2070 102),Z5627,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4338,Z7155,(R u65 Z422 65)⟩,⟨Z1328,Z5318,Z1328,Z1328⟩,⟨Z2262,(R Z5779 u106 106),Z2262,Z2262⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6650,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4598,(R Z7294 u80 80),(R u78 Z695 78)⟩,⟨(R Z1654 u95 95),(R Z5429 u93 93),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z5998 u68 68),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3491,(R (R Z6779 u68 68) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z905 84),Z4809,Z7541,(R u84 Z905 84)⟩,⟨(R Z1842 u52 52),(R (R Z5523 u93 93) u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6208 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3712,(R Z6870 u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u100 100),(R (R Z7072 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5232 u93 93),Z7812,(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5647,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4392 u93 93),(R (R Z7191 u75 75) u80 80),(R u78 Z483 78)⟩,⟨Z1421,(R Z5338 u93 93),Z1421,Z1421⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3326,(R (R Z6716 u68 68) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4666,(R Z7415 u80 80),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u65 Z1695 65),(R Z5450 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6042 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z6799 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z948 84),Z4829,(R Z7592 u28 28),(R u84 Z948 84)⟩,⟨Z1914,(R Z5552 u93 93),Z1914,Z1914⟩,⟨(R u126 Z2807 126),Z6268,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3775,Z6896,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R Z6949 u28 28),(R u1 Z15 1)⟩,⟨Z1053,(R Z4865 u106 106),(R Z7647 u28 28),Z1053⟩,⟨(R u7 Z1987 7),(R Z5579 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,(R Z6332 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),Z4203,Z7102,(R u71 Z320 71)⟩,⟨(R u84 Z1221 84),(R Z5268 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2220,(R Z5689 u100 100),Z2220,Z2220⟩,⟨(R u121 Z3059 121),(R Z6542 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,Z4450,(R Z7233 u75 75),Z555⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5375 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2431,Z5847,Z2431,Z2431⟩,⟨Z3385,(R Z6740 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R Z4772 u100 100),(R Z7463 u80 80),(R u65 Z845 65)⟩,⟨Z1768,Z5485,Z1768,Z1768⟩,⟨Z2633,(R Z6112 u80 80),Z2633,Z2633⟩,⟨Z3615,(R Z6826 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z6996 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5194 u93 93),Z7715,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5612 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6380,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4275 u106 106),(R Z7132 u28 28),(R (R Z386 u68 68) u80 80)⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z5764 u106 106),Z2250,Z2250⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6616,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4562 u106 106),(R Z7269 u75 75),(R Z620 u14 14)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5405,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u46 Z2467 46),(R (R Z5970 u68 68) u80 80),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3443,(R (R Z6758 u68 68) u75 75),Z3443,Z3443⟩⟩,⟨⟨(R Z887 u20 20),Z4793,Z7497,(R Z887 u20 20)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R u116 Z2697 116),(R Z6172 u75 75),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3661,(R (R Z6847 u28 28) u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R Z7047 u75 75),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5218,(R Z7754 u28 28),(R u7 Z1132 7)⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z4351,Z7162,Z440⟩,⟨Z1340,Z5323,Z1340,Z1340⟩,⟨Z2287,(R Z5784 u106 106),Z2287,Z2287⟩,⟨(R u126 Z3304 126),Z6658,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4611,(R Z7355 u28 28),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1658 u80 80),Z5435,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2515 57),(R Z6008 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,(R (R Z6785 u68 68) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z910,(R (R Z4814 u93 93) u100 100),Z7549,Z910⟩,⟨Z1885,(R (R Z5527 u93 93) u100 100),Z1885,Z1885⟩,⟨Z2755,(R Z6218 u75 75),Z2755,Z2755⟩,⟨Z3718,(R Z6878 u68 68),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4018,(R Z7077 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1177 u95 95),Z5238,Z7827,(R Z1177 u95 95)⟩,⟨(R u46 Z2147 46),(R (R Z5665 u100 100) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6484,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,(R Z4406 u93 93),(R (R Z7196 u75 75) u80 80),Z499⟩,⟨Z1426,Z5344,Z1426,Z1426⟩,⟨(R Z2345 u110 110),Z5821,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,(R Z6720 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z777,Z4683,(R Z7422 u80 80),Z777⟩,⟨(R u65 Z1703 65),(R Z5465 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6050,Z2560,Z2560⟩,⟨Z3550,(R Z6803 u68 68),Z3550,Z3550⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z4833,Z7605,(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1954 102),(R Z5560 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6284,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3782,(R Z6903 u75 75),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,Z6964,(R u65 Z19 65)⟩,⟨Z1072,Z4872,(R Z7689 u28 28),Z1072⟩,⟨(R u7 Z1995 7),(R (R Z5588 u100 100) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,(R Z6348 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z325 71),Z4218,(R Z7108 u28 28),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),(R Z5272 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2238 u75 75),(R Z5696 u100 100),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6550 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z564,Z4458,(R Z7243 u75 75),Z564⟩,⟨(R u126 Z1544 126),(R Z5379 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2448 u127 127),Z5854,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3412,(R Z6744 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z856 65),Z4778,(R Z7468 u80 80),(R u65 Z856 65)⟩,⟨Z1782,Z5490,Z1782,Z1782⟩,⟨(R Z2638 u52 52),Z6124,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3620,(R Z6832 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7013,(R u1 Z38 1)⟩,⟨Z1108,Z5201,Z7729,Z1108⟩,⟨Z2036,Z5617,Z2036,Z2036⟩,⟨(R u116 Z2911 116),Z6392,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4295,Z7146,(R u1 Z396 1)⟩,⟨Z1296,Z5296,Z1296,Z1296⟩,⟨Z2254,(R Z5769 u106 106),Z2254,Z2254⟩,⟨(R u126 Z3200 126),Z6628,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4574 u106 106),(R Z7274 u75 75),(R u78 Z626 78)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z5421 u93 93) u106 106),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2485,(R Z5978 u68 68),Z2485,Z2485⟩,⟨Z3449,(R (R Z6763 u68 68) u75 75),Z3449,Z3449⟩⟩,⟨⟨(R u84 Z894 84),(R Z4799 u93 93),Z7515,(R u84 Z894 84)⟩,⟨Z1823,(R Z5513 u93 93),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6184 u75 75),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3668,(R Z6859 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z156,Z3982,(R Z7052 u75 75),Z156⟩,⟨(R u7 Z1141 7),(R (R Z5223 u93 93) u100 100),(R Z7762 u28 28),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z5636,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),Z6436,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z455,Z4364,(R (R Z7173 u75 75) u80 80),Z455⟩,⟨Z1361,(R (R Z5328 u93 93) u100 100),Z1361,Z1361⟩,⟨(R Z2293 u100 100),Z5794,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3317,Z6674,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),Z4638,(R Z7398 u80 80),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5439,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2524 57),(R Z6016 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,(R (R Z6789 u68 68) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z932,(R Z4819 u93 93),Z7563,Z932⟩,⟨(R Z1895 u38 38),(R (R Z5543 u93 93) u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2766,(R Z6236 u80 80),Z2766,Z2766⟩,⟨Z3750,Z6887,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4030,Z7082,(R (R Z270 u8 8) u38 38)⟩,⟨Z1191,Z5242,Z1191,Z1191⟩,⟨(R Z2160 u58 58),(R (R Z5670 u100 100) u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3021 57),Z6502,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z512,(R Z4411 u93 93),(R (R Z7201 u75 75) u80 80),Z512⟩,⟨Z1430,Z5348,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5828,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3353,(R Z6725 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R Z783 u8 8),Z4699,(R Z7437 u80 80),(R Z783 u8 8)⟩,⟨Z1714,(R Z5469 u106 106),Z1714,Z1714⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6062 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3568,(R (R Z6808 u28 28) u68 68),Z3568,Z3568⟩⟩,⟨⟨(R u84 Z1007 84),(R Z4840 u100 100),Z7613,(R u84 Z1007 84)⟩,⟨(R u102 Z1963 102),(R Z5564 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2826,(R Z6300 u80 80),Z2826,Z2826⟩,⟨Z3787,(R Z6912 u75 75),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z6972 u28 28),(R u65 Z23 65)⟩,⟨Z1076,Z4883,(R Z7696 u28 28),Z1076⟩,⟨(R u71 Z2010 71),(R Z5593 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2874,Z6358,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),Z4238,Z7121,(R u71 Z329 71)⟩,⟨Z1235,Z5279,Z1235,Z1235⟩,⟨Z2242,(R Z5705 u100 100),Z2242,Z2242⟩,⟨(R u116 Z3105 116),(R Z6560 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R (R Z4474 u100 100) u106 106),(R (R Z7251 u28 28) u75 75),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R u31 Z1555 31),Z5391,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R Z2452 u127 127),Z5869,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3422,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z871,Z4782,(R Z7474 u80 80),Z871⟩,⟨(R Z1790 u3 3),Z5495,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2646 116),Z6142,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3645,(R Z6836 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3895,(R (R Z7038 u75 75) u80 80),(R u1 Z42 1)⟩,⟨Z1119,Z5209,(R Z7744 u28 28),Z1119⟩,⟨(R (R Z2054 u8 8) u38 38),Z5622,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u116 Z2923 116),Z6406,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u1 Z404 1),Z4319,Z7151,(R u1 Z404 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5313 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2258,(R Z5774 u106 106),Z2258,Z2258⟩,⟨(R u126 Z3206 126),Z6636,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4583 u106 106),(R Z7283 u75 75),(R Z651 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u110 110),(R Z5986 u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3472,(R Z6768 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u84 Z901 84),Z4804,(R Z7526 u28 28),(R u84 Z901 84)⟩,⟨Z1831,(R Z5517 u93 93),Z1831,Z1831⟩,⟨Z2719,(R (R Z6194 u28 28) u75 75),Z2719,Z2719⟩,⟨Z3692,(R Z6864 u68 68),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z3994 u93 93),(R Z7068 u80 80),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u7 Z1148 7),(R Z5228 u93 93),Z7799,(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z5641,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),Z6448,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4375 u93 93) u100 100),(R Z7183 u75 75),(R u78 Z467 78)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5334 u93 93),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R u46 Z2299 46),Z5804,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3321,Z6700,Z3321,Z3321⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4650,(R Z7406 u80 80),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u1 Z1675 1),(R Z5446 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z6028 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z6794 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z4823 u93 93),Z7584,(R (R Z941 u3 3) u20 20)⟩,⟨(R u102 Z1902 102),(R (R Z5547 u93 93) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2771,Z6252,Z2771,Z2771⟩,⟨Z3757,(R Z6891 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z4042,Z7090,(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1206 u8 8),(R (R Z5248 u100 100) u106 106),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2198,(R Z5676 u100 100),Z2198,Z2198⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6514,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4416 u93 93),(R Z7210 u75 75),(R Z518 u3 3)⟩,⟨(R u84 Z1434 84),(R Z5354 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 Z2404 63),Z5835,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3372,(R (R Z6731 u68 68) u75 75),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),Z4714,(R (R Z7446 u28 28) u80 80),(R u1 Z817 1)⟩,⟨Z1732,Z5475,Z1732,Z1732⟩,⟨(R u116 Z2598 116),Z6078,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3591,(R Z6813 u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z4846 u100 100),Z7623,(R u84 (R Z1017 u68 68) 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5569 u93 93),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u63 Z2830 63),(R (R Z6310 u28 28) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3805,(R Z6933 u80 80),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39698 ok39698)
