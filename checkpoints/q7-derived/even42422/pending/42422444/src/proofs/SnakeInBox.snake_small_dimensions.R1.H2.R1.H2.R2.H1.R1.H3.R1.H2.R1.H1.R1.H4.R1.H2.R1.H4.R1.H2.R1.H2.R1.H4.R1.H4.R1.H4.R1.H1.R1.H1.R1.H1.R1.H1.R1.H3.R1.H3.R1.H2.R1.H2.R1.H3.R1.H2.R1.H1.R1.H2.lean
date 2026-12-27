import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s39846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195245) (lf 999900282681540634) (lf 90117)) (node (lf 3288653833) (lf 1117009263874179096) (lf 3288653833) (lf 3288653833)) (node (lf 56630687948871) (lf 1130488178260787212) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030211084363) (lf 7453232278088559411208) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 109960357789828) (lf 128649974185991) (lf 111061412479050) (lf 109960357789828)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 14832722117) (lf 1130507970409906202) (lf 14832722117) (lf 14832722117)) (node (lf 8121147479) (lf 666609716033650700) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1053944576446644282) (lf 972878685722574886) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8412670162993851039802) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 138001058709546) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 1044923084413141012) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1053962166686400523) (lf 999910180299456586) (lf 6375596055)) (node (lf 175926223028272) (lf 1053958868151484500) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967062686) (lf 5460866824533992112136) (lf 14967062686) (lf 14967062686)) (node (lf 3375425) (lf 1044923084547358742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3449251) (lf 855774099891798052) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 6863008545114027376684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 1130525561656688652) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742821) (lf 855785093397463048) (lf 7315742821) (lf 7315742821))) (node (node (lf 11611021453) (lf 954857684640038923) (lf 7969741127546529169444) (lf 11611021453)) (node (lf 4362477613) (lf 8412580088802280210486) (lf 4362477613) (lf 4362477613)) (node (lf 6375989323) (lf 134702926397502) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 792721504743063564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14228299908) (lf 105562445234240) (lf 8191264187117543702566) (lf 14228299908)) (node (lf 1414164371814563866) (lf 1116994970223165498) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426882073) (lf 1103500667773452336) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293467) (lf 7231871355800711905300) (lf 3293467) (lf 3293467))) (node (node (lf 105563922088080) (lf 819749693805658136) (lf 909831583702794302) (lf 105563922088080)) (node (lf 869299194305052832) (lf 125351171489878) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442819) (lf 8559955857719852957704) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 7453250300183650320406) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 999890387479543846) (lf 4630618117)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 1130512368053829652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1949872) (lf 7305793433487435923464) (lf 1949872) (lf 1949872))) (node (node (lf 1302663) (lf 900819990092513334) (lf 999900283352629284) (lf 1302663)) (node (lf 417811) (lf 9150539923744552026166) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 1103475378200330276) (lf 5839167571) (lf 5839167571)) (node (lf 137455329837244) (lf 909828289194442764) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 819742003734659206) (lf 1117002668079775816) (lf 1044936280431722544) (lf 819742003734659206)) (node (lf 12953559227) (lf 105559962075200) (lf 12953559227) (lf 12953559227)) (node (lf 16644776136) (lf 138003608961118) (lf 16644776136) (lf 16644776136)) (node (lf 3244331) (lf 101165002522644) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 1026920777309929496) (lf 972886377069412422) (lf 15235113123)) (node (lf 15235375299) (lf 1103458883646619656) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 828747002958528520) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 8560199059796312801302) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 105557411430411) (lf 118759605141592) (lf 188423)) (node (lf 103915460059277) (lf 8043735273822407524396) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044953874296242312) (lf 138001058545686) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2023651) (lf 999873890375827464) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 864793387331960843) (lf 8191327236412815376420) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 7379562422871689527354) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531272257522401300) (lf 1130534359360454692) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3449251) (lf 8191029990041315360788) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 1117009263874179083) (lf 999903583229689918) (lf 120409073868947)) (node (lf 4228309023) (lf 9150539933640156676168) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029609626) (lf 1130525565549002822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359031) (lf 972858889278717972) (lf 3359031) (lf 3359031))) (node (node (lf 125355399856260) (lf 981890277923356696) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369576645) (lf 1130507969201946632) (lf 15369576645) (lf 15369576645)) (node (lf 7047274597) (lf 1044923083607834632) (lf 7047274597) (lf 7047274597)) (node (lf 3391845) (lf 972865490777735194) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 8560172040397571784730) (lf 548875)) (node (lf 7046832165) (lf 128649974693912) (lf 7046832165) (lf 7046832165)) (node (lf 98531217821735768159698950) (lf 1130494775330652172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 8560036922513145774088) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 106507) (lf 136347495104523) (lf 118757993939024) (lf 106507)) (node (lf 7449600047) (lf 7379535399074901999670) (lf 7449600047) (lf 7449600047)) (node (lf 14765605060) (lf 137999044706330) (lf 14765605060) (lf 14765605060)) (node (lf 974903) (lf 8781316788803793485836) (lf 974903) (lf 974903))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 7453340380972290916390) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1026922976333447226) (lf 12886417590) (lf 12886417590)) (node (lf 103367511432038939215151174) (lf 138000118448170) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 828752501322055700) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 125351171489803) (lf 122058139484240) (lf 12819112095)) (node (lf 106115691421881) (lf 8634058127770183745620) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376071249) (lf 720657313366704136) (lf 6376071249) (lf 6376071249)) (node (lf 3506497) (lf 828752501456273430) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3187075) (lf 90170691551268) (lf 1597579)) (node (lf 129204361732267) (lf 819749695953223724) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259986953) (lf 137999447916564) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 101164197216264) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 1026915279751708679) (lf 7453250307880231714852) (lf 385041)) (node (lf 106114751783085) (lf 7822320307239519846454) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 134703731703882) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933496) (lf 909815095054909452) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 30238650343447) (lf 1116998270033264704) (lf 8191327237512327004198) (lf 30238650343447)) (node (lf 103916399648939) (lf 8043681241621995257920) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426865737) (lf 1130534360165761072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473693) (lf 7969741118750436147220) (lf 3473693) (lf 3473693))) (node (node (lf 2617548835) (lf 94563771711512) (lf 891820483728162884) (lf 2617548835)) (node (lf 4765294659) (lf 136347495743574) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520101) (lf 6124994647185017716744) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293515) (lf 8560081966206000955414) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 100064618266635) (lf 101166882226224) (lf 9463472261)) (node (lf 59926403964941) (lf 8043645201829859950636) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 137998642053140) (lf 110514274869385) (lf 110514274869385)) (node (lf 974931) (lf 8191237149027105013768) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 954863185889493046) (lf 882795692287361060) (lf 1695903)) (node (lf 12282388627) (lf 1053942375477067830) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 134702523777060) (lf 5839151171) (lf 5839151171)) (node (lf 210014640652382) (lf 909804095912099852) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945329673) (lf 981901273039798283) (lf 882802289357127728) (lf 48929945329673)) (node (lf 1564735) (lf 981890278728876096) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130512370872401982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 7453340371076686266388) (lf 3375405) (lf 3375405))) (node (node (lf 6778298403) (lf 864793387331960856) (lf 8560262136579375169606) (lf 6778298403)) (node (lf 55531042054213) (lf 1130485978969063432) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 693629114774667272) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440987) (lf 8191327228716233981974) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 116553869885451) (lf 891817190561988670) (lf 1237127)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328513094792527882) (lf 137998776270870) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056403) (lf 8781623031379431981064) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079361672) (lf 954865381221548043) (lf 828755801064947750) (lf 792721505079361672)) (node (lf 105015777091751) (lf 8412580091001303466042) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 134702523793446) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 738678309751390228) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 125353386082390) (lf 909834889216999492) (lf 981886983751221386)) (node (lf 106115691405471) (lf 1053952271081717832) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810651) (lf 1130525565817438282) (lf 1810651) (lf 1810651)) (node (lf 3522871) (lf 8560262109091584475156) (lf 3522871) (lf 3522871))) (node (node (lf 6912532515) (lf 954873077803057176) (lf 6912532515) (lf 6912532515)) (node (lf 15369674949) (lf 1103492968507588616) (lf 15369674949) (lf 15369674949)) (node (lf 66527500738633) (lf 7010501413119470108680) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 7453223280784909303834) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 8191264180520473935898) (lf 77978150488493595035746308)) (node (lf 1333122666856742920) (lf 1053962166686400536) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 113263121064070) (lf 1103486371706159116) (lf 113263121064070) (lf 113263121064070)) (node (lf 13355938164155175485482) (lf 7453250292487068925960) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155211) (lf 837764098019508268) (lf 1071975469308297304) (lf 1155211)) (node (lf 16040468655) (lf 8412553067204515938358) (lf 16040468655) (lf 16040468655)) (node (lf 120959836651660) (lf 1130534358689366042) (lf 120959836651660) (lf 120959836651660)) (node (lf 16712130743) (lf 7010456379322219577356) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704458261) (lf 954868679756480523) (lf 7969876236634862157862) (lf 5704458261)) (node (lf 136352328261814) (lf 8412697184591615311930) (lf 136352328261814) (lf 136352328261814)) (node (lf 48934106603593) (lf 138001058758704) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 7453223277486374420500) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 1117018061242564708) (lf 1044957171689521246) (lf 14966579355)) (node (lf 106115691389089) (lf 9150611997831264501844) (lf 106115691389089) (lf 106115691389089)) (node (lf 23623041104) (lf 828743704423596040) (lf 23623041104) (lf 23623041104)) (node (lf 3227973) (lf 6494001593950499291158) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 1071946882005975076) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 8633895976193365557292) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745221) (lf 1130494775867523092) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927759) (lf 1071957875511640072) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187979) (lf 1053936877918584839) (lf 7453277329477995986980) (lf 1187979)) (node (lf 12953460909) (lf 900819987877920822) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 134704671227992) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 6494001588452941152268) (lf 2056411) (lf 2056411))) (node (node (lf 84023517438318590189256710) (lf 981894679258415176) (lf 909828291207708714) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 954868679890862144) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 138001864130628) (lf 5973286937) (lf 5973286937)) (node (lf 3227943) (lf 7453277320681902964756) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 1053936877918584856) (lf 8560199085085080240196) (lf 6644097059)) (node (lf 13356277955) (lf 9150612001129799385178) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 7231799291609604079624) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342673) (lf 999900282413105174) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 136348502523915) (lf 96767761317936) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 7822320301741961707564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107668906181) (lf 134700913049622) (lf 128107668906181) (lf 128107668906181)) (node (lf 679987) (lf 7969885227341442498568) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 981884783653765174) (lf 8191246171619522560036) (lf 1140957193)) (node (lf 20669939748) (lf 8634058111277509328950) (lf 20669939748) (lf 20669939748)) (node (lf 14698569923) (lf 1103489671851704356) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 720658413683654676) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 116557293076564) (lf 8560181059691454447664) (lf 1269787)) (node (lf 4362592303) (lf 8634103152771341254720) (lf 4362592303) (lf 4362592303)) (node (lf 1558297154224209946) (lf 1130525565012131902) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 8191237155624174780436) (lf 3211569) (lf 3211569))) (node (node (lf 827429) (lf 981886979388424216) (lf 1044946171204337738) (lf 827429)) (node (lf 11953940565910847266820) (lf 1130493675550572552) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 57731273252903) (lf 792721504474628104) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 738678310154043418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677795333) (lf 9328836632) (lf 107762877595716) (lf 1677795333)) (node (lf 846771849111306380) (lf 1053936877918928940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698537163) (lf 1130534358420930582) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 720657313635139596) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 102263910219834) (lf 7453277330577507614758) (lf 5570207763)) (node (lf 135802102669479) (lf 7822320309438543102010) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1130512369261789222) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 101165808386068) (lf 3326217) (lf 3326217))) (node (node (lf 19059130380) (lf 9328967766) (lf 1044942878038360132) (lf 19059130380)) (node (lf 105015911309471) (lf 1026930673049174088) (lf 105015911309471) (lf 105015911309471)) (node (lf 778331) (lf 138004279394384) (lf 778331) (lf 778331)) (node (lf 3506491) (lf 7453178242589612261398) (lf 3506491) (lf 3506491))) (node (node (lf 819750800901554310) (lf 109958008471576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 1130522262853320712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 7969732104954111623176) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457383) (lf 7453232287984164061210) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 747687708834709540) (lf 1335429)) (node (lf 58827831877675) (lf 1117018059967332376) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 134699570298892) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126030764498763978) (lf 7453277314084833198088) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1155085) (lf 900814488306286603) (lf 6494001601647080685604) (lf 1155085)) (node (lf 12819226791) (lf 7379562420672666271798) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 138000119103530) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 693631313797922828) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10000416900) (lf 105562445103168) (lf 8191246172719034187814) (lf 10000416900)) (node (lf 34638576115739) (lf 1026922976467779642) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901719) (lf 1103492971191943216) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 8560027921910960783380) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104918) (lf 136347495743499) (lf 882809985938522174) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 1026940568519524438) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181492323) (lf 7453151213295266594824) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 7969741119849947774998) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 891803996422455334) (lf 2483101701)) (node (lf 8633913991695816810634) (lf 7822257251347178405932) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 134702523645972) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407344681134) (lf 7969849198544423469064) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1695889) (lf 837769590141796359) (lf 891813892295540772) (lf 1695889)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 138004279853160) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 7453232280287582666764) (lf 2056381) (lf 2056381))) (node (node (lf 819742003734659206) (lf 1053952273028038728) (lf 8560199070791429079082) (lf 819742003734659206)) (node (lf 9224227824150620029082) (lf 8634031095177303195712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354006204616) (lf 16443179088) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424553) (lf 855785094202769428) (lf 3424553) (lf 3424553))) (node (node (lf 15235063971) (lf 900819985864507416) (lf 8191327254005001420868) (lf 15235063971)) (node (lf 13624729795) (lf 1053967664244637796) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 8191029983444245594120) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490133) (lf 8191246163922941165590) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 100064618266648) (lf 107764488863812) (lf 13221666949)) (node (lf 103915728511147) (lf 900814490319781932) (lf 103915728511147) (lf 103915728511147)) (node (lf 1044953874296258756) (lf 1130494776001740822) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007267) (lf 909801896888844296) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 100064887095350) (lf 8781559996377811468324) (lf 5435957257)) (node (lf 1499191) (lf 9150611981338590085174) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 137999715794980) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 7010438369321756573716) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 1053958868151468043) (lf 882809992917844030) (lf 50031738740763)) (node (lf 4228341815) (lf 954873077937373256) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 1130525565414785092) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 8560181044298291658772) (lf 3424565) (lf 3424565))) (node (node (lf 125905692565637) (lf 1116994970222805016) (lf 1044953867785797712) (lf 125905692565637)) (node (lf 14295802051) (lf 1103478674856214536) (lf 14295802051) (lf 14295802051)) (node (lf 108203214755541699262988326) (lf 909815094786473992) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490145) (lf 882793498230161434) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 125353654517784) (lf 108862389223494) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 8634058105779951190060) (lf 3288719399) (lf 3288719399)) (node (lf 15772377291) (lf 1130496975293464602) (lf 15772377291) (lf 15772377291)) (node (lf 2007253) (lf 828743704692031500) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1026922976333217803) (lf 882806693175001126) (lf 10134659219)) (node (lf 135802505322647) (lf 8633977048683239768122) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 1103503965637296166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 909815095591780372) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 136347495612427) (lf 999907981276201030) (lf 2080595991)) (node (lf 864796144299262110) (lf 9150639012831959007304) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087639) (lf 1130534362850115672) (lf 6376087639) (lf 6376087639)) (node (lf 3277119) (lf 891800697216483350) (lf 3277119) (lf 3277119))) (node (node (lf 819750800901554310) (lf 981901273039798296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56629748359235) (lf 1130534357481406472) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712016073) (lf 828753600028393480) (lf 16712016073) (lf 16712016073)) (node (lf 3441003) (lf 882806692369694746) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 7453340374375221149722) (lf 155653)) (node (lf 7046832167) (lf 119852807929880) (lf 7046832167) (lf 7046832167)) (node (lf 98530627489893313900199942) (lf 134700912967692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930564976683) (lf 747672310303211528) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 109960827576454) (lf 128649974185995) (lf 999910178688843850) (lf 109960827576454)) (node (lf 7449468971) (lf 1116987273641771052) (lf 7449468971) (lf 7449468971)) (node (lf 13624713357) (lf 1130511268944838682) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1053944574500093963) (lf 999900283486847014) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8634031091878768312378) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470535) (lf 1130507971483648042) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 1071944682177413140) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1053962168901124186) (lf 1044946176573243466) (lf 6375858207)) (node (lf 21475369022) (lf 1117009263874195540) (lf 21475369022) (lf 21475369022)) (node (lf 122610177917086) (lf 720652915320127496) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 6125057705276382412822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3473785) (lf 882795697656070180) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 7084369473998944649260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120453641) (lf 1130534357749841932) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 882806691161735176) (lf 7315742765) (lf 7315742765))) (node (node (lf 11610988677) (lf 954857688331354156) (lf 8191102056431446442020) (lf 11610988677)) (node (lf 35737416605713) (lf 864791190858891318) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 138001461280830) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 101165808320524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 1053947873035026443) (lf 8560199068592405823526) (lf 1237015)) (node (lf 1414162721943142426) (lf 9150639005135377612858) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973385289) (lf 1130522265537675312) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 7305658332095684329492) (lf 3375389) (lf 3375389))) (node (node (lf 105563922088080) (lf 837764092583575576) (lf 8191264200311683235902) (lf 105563922088080)) (node (lf 869299194036617376) (lf 1053967664244621398) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 8781316786604770230280) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 7453277321781414592534) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 1044926383753330726) (lf 2483200005)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 1103492969312894996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15973810352) (lf 7453367386077380771848) (lf 15973810352) (lf 15973810352))) (node (node (lf 1433735) (lf 900819990360948790) (lf 1044936279626416164) (lf 1433735)) (node (lf 3959873587) (lf 981884780365398070) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1130496975964553252) (lf 6107603027) (lf 6107603027)) (node (lf 7986864191) (lf 972878683977744396) (lf 7986864191) (lf 7986864191))) (node (node (lf 13745439023113) (lf 116557292945492) (lf 1071957878195994672) (lf 13745439023113)) (node (lf 12685107373) (lf 1053947873035206720) (lf 12685107373) (lf 12685107373)) (node (lf 136354006204616) (lf 134705745166440) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 972878684514615316) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 100062403674136) (lf 999907975236288582) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1130480481410842632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 7010456377123196321800) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539287) (lf 972859988790345750) (lf 3539287) (lf 3539287)))) (node (node (node (lf 319495) (lf 109960223064088) (lf 122058140024926) (lf 319495)) (node (lf 103915728511141) (lf 8412670155297269645356) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1130507970141470742) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 1044909887320621064) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 864793392365174842) (lf 8560289139485441769508) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 7822284280641524072506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311307530437) (lf 1130496976098770982) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 6125012668180596998164) (lf 3514795) (lf 3514795))) (node (node (lf 837756402512576650) (lf 119855827861590) (lf 1044939579503476798) (lf 837756402512576650)) (node (lf 96111964126363120197550110) (lf 981894675970048072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224362949183415074970) (lf 1130534361642156102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408183) (lf 1044916484390387732) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 1026926274868150296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 1130511267736879112) (lf 13490495621) (lf 13490495621)) (node (lf 66527500755017) (lf 6125057697579801018376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 6125057707475405668378) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 7453376403172240179226) (lf 286739)) (node (lf 7046733833) (lf 136347495612440) (lf 7046733833) (lf 7046733833)) (node (lf 927851487757353094) (lf 1130496974353940492) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355938164705535475786) (lf 8781397851398063046664) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 221195) (lf 136348770959384) (lf 127554087092304) (lf 221195)) (node (lf 11879702699) (lf 7822257256844736544822) (lf 11879702699) (lf 11879702699)) (node (lf 120959836651660) (lf 1130522264061280282) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 900825487650652224) (lf 7969849215037097885734) (lf 1220629)) (node (lf 136352328261814) (lf 102261427191866) (lf 136352328261814) (lf 136352328261814)) (node (lf 103367511432038939215151126) (lf 1130525563669954602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 7010501419716539875348) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 125353654534244) (lf 127555697705040) (lf 14966595743)) (node (lf 106115691421873) (lf 9150566961834990714964) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520355442768) (lf 6051198663690790535176) (lf 193520355442768) (lf 193520355442768)) (node (lf 3522881) (lf 7453223278585886048278) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3219847) (lf 972867690203643940) (lf 1335443)) (node (lf 102815948431523) (lf 8043600165833586163756) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 1103472078591655956) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 972878683709308936) (lf 7449960551) (lf 7449960551))) (node (node (lf 253963) (lf 1026915282369413164) (lf 828759099465662500) (lf 253963)) (node (lf 11879702701) (lf 900819986804178998) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 138002266587210) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 87970326118412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830836387863) (lf 954873081225707592) (lf 8560262118987189125158) (lf 47830836387863)) (node (lf 103916399648923) (lf 8412616123096857378880) (lf 103916399648923) (lf 103916399648923)) (node (lf 48933972287513) (lf 134702926594110) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 8191102047635353419796) (lf 3490077) (lf 3490077))) (node (node (lf 2885984291) (lf 981879282806915096) (lf 7969885260326791331908) (lf 2885984291)) (node (lf 5033730115) (lf 1117021358502264918) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 6493929528659879837704) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178833) (lf 891813891356016662) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 109960223064075) (lf 882802294725836848) (lf 10000343173)) (node (lf 26941055082509) (lf 8412580083304722071596) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 1103503964429336596) (lf 128107668906183) (lf 128107668906183)) (node (lf 974899) (lf 8560172030501967134728) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 100064618528822) (lf 7969876235535350530084) (lf 1695919)) (node (lf 12550824099) (lf 1116992771199778870) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 138001058660388) (lf 14698586323) (lf 14698586323)) (node (lf 210014640652350) (lf 8560199054298754662412) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1261056275853262868) (lf 1026937272333533268) (lf 7969876242132420296752) (lf 1261056275853262868)) (node (lf 35738356244535) (lf 8634058116775067467840) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 1130514569895690302) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440941) (lf 7969849205141493235732) (lf 3440941) (lf 3440941))) (node (node (lf 368677) (lf 900822184887795736) (lf 8781623065464292442182) (lf 368677)) (node (lf 55531042021381) (lf 1130488177992351752) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099005867796758692) (lf 8559982879317617229832) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473755) (lf 8560262110191096102934) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 116557561364504) (lf 909831589071503422) (lf 1368199)) (node (lf 846773498580123812) (lf 981879282807259180) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12175328519692063694858) (lf 1103500666028621846) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056371) (lf 8560289124092278980616) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 954865384912748602) (lf 7453250308979743342630) (lf 1204243)) (node (lf 105015777091735) (lf 864793389882146874) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237829) (lf 138001058676774) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 747685509006147604) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539877081226) (lf 125353654517846) (lf 107764488208452) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 1117002666804428872) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810645) (lf 1130534361910591562) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 6051225692985136201750) (lf 3359035) (lf 3359035))) (node (node (lf 6912598055) (lf 109956934729752) (lf 6912598055) (lf 6912598055)) (node (lf 14295801989) (lf 1130514566271811592) (lf 14295801989) (lf 14295801989)) (node (lf 8121032805) (lf 7305649318299359805448) (lf 8121032805) (lf 8121032805)) (node (lf 3359079) (lf 6272640667264605274138) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 8560199061995336056858) (lf 1106053)) (node (lf 1333122667527831560) (lf 1117012562409111576) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 113263053914246) (lf 1130507969470382092) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411962059) (lf 8781415865796572561416) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269899) (lf 864785690750451723) (lf 1044957170078908510) (lf 1269899)) (node (lf 11745452199) (lf 837769593094619190) (lf 11745452199) (lf 11745452199)) (node (lf 14765555852) (lf 137999716450340) (lf 14765555852) (lf 14765555852)) (node (lf 16645021878) (lf 7231817308207136849932) (lf 16645021878) (lf 16645021878))) (node (node (lf 5704458261) (lf 105558888153095) (lf 7453376409769309945894) (lf 5704458261)) (node (lf 16644571321) (lf 981886980193992762) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882133) (lf 1130507971886301232) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 738671708118220820) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 128649974824971) (lf 1071978769453793374) (lf 12819095703)) (node (lf 106115691323553) (lf 1053958868151615572) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 7010429355525432049672) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3441021) (lf 792724804620124198) (lf 1089541)) (node (lf 129205167022243) (lf 9150404810258172526636) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166948361) (lf 1130496974890811412) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 7305766411889671651336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 792723699739787300) (lf 1187975)) (node (lf 11879686289) (lf 8633977046484216512566) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 138003206111320) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 828753600296828940) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 1026930675263766600) (lf 972878685991010346) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 8043735284817523802176) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 134703463465030) (lf 8120901657) (lf 8120901657)) (node (lf 3260711) (lf 792714903646765076) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 1116987273641295896) (lf 972885277557784644) (lf 11208532131)) (node (lf 13624713411) (lf 1053962166686498906) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 7453160220494521352200) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375445) (lf 7969849206241004863510) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 94567060045848) (lf 972874287273410608) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 900814489246040108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 137999447932950) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 8191246156226359771144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1026920779927552054) (lf 8560181053094384680996) (lf 3288473613)) (node (lf 20669939732) (lf 9150566945342316298294) (lf 20669939732) (lf 20669939732)) (node (lf 14698569875) (lf 1103490771363348516) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 6124994653782087483412) (lf 3195139) (lf 3195139))) (node (node (lf 3959676955) (lf 116555078336523) (lf 8191264192615101841456) (lf 3959676955)) (node (lf 4362592287) (lf 9150611986836148224064) (lf 4362592287) (lf 4362592287)) (node (lf 1558295504352788506) (lf 1130531062570352702) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 891794095449096212) (lf 3309873) (lf 3309873))) (node (node (lf 6778363941) (lf 1026922976333217816) (lf 8560289160376162697290) (lf 6778363941)) (node (lf 13490495683) (lf 1103473177297993736) (lf 13490495683) (lf 13490495683)) (node (lf 61029808136231) (lf 101165808287752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 747685509408800794) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1677860873) (lf 119852807421963) (lf 972885282389688388) (lf 1677860873)) (node (lf 846773498580074636) (lf 1116987273641639980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15772278987) (lf 137999447965722) (lf 15772278987) (lf 15772278987)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 981886982408585274) (lf 7969786164642314584102) (lf 1812127763)) (node (lf 105015642841239) (lf 900822185827434554) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 1130514568285077542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 855771900063236116) (lf 3178765) (lf 3178765))) (node (node (lf 156132396138508) (lf 128651921014870) (lf 909835988728627270) (lf 156132396138508)) (node (lf 7084410014100092207262) (lf 8634103157169387765832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 778327) (lf 138004682096720) (lf 778327) (lf 778327)) (node (lf 3522875) (lf 738678309885607958) (lf 3522875) (lf 3522875))) (node (node (lf 95668720124038) (lf 1053952271081603096) (lf 95668720124038) (lf 95668720124038)) (node (lf 1630279) (lf 1103503963624030216) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 8191093033839028895752) (lf 16712016101) (lf 16712016101)) (node (lf 3309929) (lf 828755800259641370) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 765702107344224292) (lf 1597573)) (node (lf 58827831894059) (lf 128649974824984) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259987013) (lf 137998105182220) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498763946) (lf 792708306576998408) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 3020038157) (lf 900814492802809900) (lf 828753601907441700) (lf 3020038157)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 138000521756720) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 738678309214519308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14228299922) (lf 981890277923356683) (lf 8560181054193896308774) (lf 14228299922)) (node (lf 34638576050203) (lf 8634103149472806371386) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 1130514568956166192) (lf 5973401625) (lf 5973401625)) (node (lf 3195163) (lf 6272640663966070390804) (lf 3195163) (lf 3195163))) (node (node (lf 105563922088080) (lf 136348770959462) (lf 7969876249829001691198) (lf 105563922088080)) (node (lf 106115288670369) (lf 119853613269078) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 666607517010395144) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 8191102048734865047574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 909818394931970086) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 837764094462738476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874249) (lf 138001058529300) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927409) (lf 8191210127429340741640) (lf 16040927409) (lf 16040927409))) (node (node (lf 1302667) (lf 837769590141796363) (lf 909828290805055524) (lf 1302667)) (node (lf 450611) (lf 8412670160794827784246) (lf 450611) (lf 450611)) (node (lf 5436416017) (lf 138004682506350) (lf 5436416017) (lf 5436416017)) (node (lf 2007261) (lf 828755799320117260) (lf 2007261) (lf 2007261))) (node (node (lf 86871553228934) (lf 1117002666804314119) (lf 855785096081817648) (lf 86871553228934)) (node (lf 9224227824150619963546) (lf 9150539929242110165056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564360392) (lf 16845832272) (lf 14564360392) (lf 14564360392)) (node (lf 3457321) (lf 882806691967041556) (lf 3457321) (lf 3457321))) (node (node (lf 11476983971) (lf 954863182198259736) (lf 8560262135479863541828) (lf 11476983971)) (node (lf 14161600707) (lf 1117018059967348836) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422339960868) (lf 8559964864919107715080) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3539285) (lf 909809593470238742) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 100064886702104) (lf 108864000491590) (lf 13221798021)) (node (lf 97318390292621) (lf 8633977040986658373676) (lf 97318390292621) (lf 97318390292621)) (node (lf 972888033719779464) (lf 1130496975025029142) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007251) (lf 8191264170624869285896) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1053942377423388726) (lf 972867685371740196) (lf 5436219409)) (node (lf 34638307680279) (lf 1053942375477198902) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531272257522516036) (lf 1103500666968145956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293443) (lf 7231799298206673846292) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897410068490) (lf 1053958870366240852) (lf 891817192172601406) (lf 85232590957989897410068490)) (node (lf 4228341807) (lf 8412670170690432434248) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 1130514570432561222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 909808493958610964) (lf 3473717) (lf 3473717))) (node (node (lf 94569074278532) (lf 900825483422728216) (lf 1044957166320730192) (lf 94569074278532)) (node (lf 15369543875) (lf 1130500272620437512) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 87970057682952) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 891800697484918810) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 9060532248) (lf 972886381901316166) (lf 79174032212100)) (node (lf 4228259887) (lf 9150566939844758159404) (lf 4228259887) (lf 4228259887)) (node (lf 129207314800843) (lf 1130500273828397082) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 891813892429758502) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 9150485882748046737466) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 1130525563401519142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326221) (lf 87970862989332) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 1026940571136852058) (lf 1044943977549987910) (lf 4228112411)) (node (lf 864796144030826654) (lf 981901273039814740) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 1130531064717836382) (lf 6376087631) (lf 6376087631)) (node (lf 3309887) (lf 909815095725998102) (lf 3309887) (lf 3309887))) (node (node (lf 3288653861) (lf 1026937269984591896) (lf 3288653861) (lf 3288653861)) (node (lf 56630687899719) (lf 1103463281961631756) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080077512) (lf 7010510420318724866056) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457387) (lf 891813891624452122) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 7453367395972985421850) (lf 286725)) (node (lf 7046750217) (lf 125351037157400) (lf 7046750217) (lf 7046750217)) (node (lf 98531217785703672605851654) (lf 137999447851020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 7969741112153366380552) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 109960827576452) (lf 128652189450264) (lf 1044946174962630730) (lf 109960827576452)) (node (lf 4228243495) (lf 9150638997438796218412) (lf 4228243495) (lf 4228243495)) (node (lf 14832722061) (lf 1130512368456482842) (lf 14832722061) (lf 14832722061)) (node (lf 974951) (lf 8191020978444014092300) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 1053944576715079738) (lf 1044936279760633894) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150539925943575281722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1130512369530224682) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 6125057704176870785044) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1117012562409111563) (lf 1071967774337515594) (lf 10805829787)) (node (lf 175926223028272) (lf 8412697198885266473044) (lf 175926223028272) (lf 175926223028272)) (node (lf 14966964382) (lf 7453115184498247565320) (lf 14966964382) (lf 14966964382)) (node (lf 3440961) (lf 6272631657866327261206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3506553) (lf 891802896910827556) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 7379517379178834346028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745223) (lf 1130488178797658132) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 891813890416492552) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 94567328825388) (lf 6494019616045590200356) (lf 774698310208405636)) (node (lf 4362477585) (lf 8633941017687197483062) (lf 4362477585) (lf 4362477585)) (node (lf 6375989319) (lf 134703463268422) (lf 6375989319) (lf 6375989319)) (node (lf 136904835801273) (lf 882793497290637324) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 17044108140563) (lf 1116998268757737479) (lf 8781559997477323096102) (lf 17044108140563)) (node (lf 105016045559979) (lf 7822320312737077985344) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901717) (lf 1103503966308384816) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 7453232284685629177876) (lf 3391773) (lf 3391773))) (node (node (lf 12886220944) (lf 900814488306286616) (lf 972881979022901310) (lf 12886220944)) (node (lf 869298094524989600) (lf 1117018059967332438) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1053967672365564066) (lf 720658412878348296) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3195211) (lf 7969786155846221561878) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 891806195445710890) (lf 4630683653)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 1130514567077117972) (lf 119310502125765) (lf 119310502125765)) (node (lf 1900720) (lf 882780299124572168) (lf 1900720) (lf 1900720))) (node (node (lf 1695879) (lf 954863182198259719) (lf 1071957877390688292) (lf 1695879)) (node (lf 12550856883) (lf 1026920777310191670) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 1103478676735262756) (lf 5704933395) (lf 5704933395)) (node (lf 7986733119) (lf 1071957875780075532) (lf 7986733119) (lf 7986733119))) (node (node (lf 48929945346069) (lf 116557561380948) (lf 7453340386469849055280) (lf 48929945346069)) (node (lf 12953559213) (lf 1116998268757917760) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 138004280049768) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 999900282278887444) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 1053942375476805656) (lf 1044943972181082182) (lf 1351717)) (node (lf 1613893) (lf 1103463281693196296) (lf 1613893) (lf 1613893)) (node (lf 1099005867797004484) (lf 7231817306008113594376) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359067) (lf 999881586957221910) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 109960491499544) (lf 127555698163816) (lf 581639)) (node (lf 97318390243469) (lf 954857685848326188) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979607107) (lf 1130512368188047382) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 8191327221019652587528) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 900822189115768890) (lf 8781650068370359042084) (lf 11879456905)) (node (lf 105015777091763) (lf 864793388808405050) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530389) (lf 1103478676869480486) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 119852807929867) (lf 1071961177267748926) (lf 981871590588432522)) (node (lf 106115691405495) (lf 1026930672914841672) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956382669815962) (lf 138002265931850) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424567) (lf 1071938082557263892) (lf 3424567) (lf 3424567))) (node (node (lf 125355869642884) (lf 1053947873035026456) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377215173) (lf 1103490769484300296) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032807) (lf 6493992579054663139336) (lf 8121032807) (lf 8121032807)) (node (lf 3457381) (lf 6493992588950267789338) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 909811792493494298) (lf 548883)) (node (lf 7046832137) (lf 1026940568519524376) (lf 7046832137) (lf 7046832137)) (node (lf 927851487757353094) (lf 1130500272888872972) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13355938164705535475754) (lf 7010528434717234380808) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 352267) (lf 819749693805658123) (lf 999917875270238296) (lf 352267)) (node (lf 11879702695) (lf 837769592020877366) (lf 11879702695) (lf 11879702695)) (node (lf 13557596300) (lf 1130525562596212762) (lf 13557596300) (lf 13557596300)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 172051) (lf 900825483422728203) (lf 7305793449980110340134) (lf 172051)) (node (lf 136352328261814) (lf 1053944574500323386) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 1130531061228175402) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 999917876880851032) (lf 10671579287)) (node (lf 106115691421857) (lf 1026937270118940756) (lf 106115691421857) (lf 106115691421857)) (node (lf 23623090264) (lf 6124985639985762959368) (lf 23623090264) (lf 23623090264)) (node (lf 3547567) (lf 738672807629848598) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3375485) (lf 999889287967916068) (lf 1597587)) (node (lf 129204227498147) (lf 8412535047308448284716) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874309) (lf 1130493676355878932) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960527) (lf 999900281473581064) (lf 7449960527) (lf 7449960527))) (node (node (lf 647179) (lf 94564845453323) (lf 7010555471708161441828) (lf 647179)) (node (lf 12953460911) (lf 8043681236124437119030) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 16442982480) (lf 14966972619) (lf 14966972619)) (node (lf 1121530463204868280) (lf 972865489838211084) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 47832447000599) (lf 109960223178824) (lf 8560289140584953397286) (lf 47832447000599)) (node (lf 103916399583387) (lf 8633977051981774651456) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 138001461477438) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522845) (lf 8560036929110215540756) (lf 3522845) (lf 3522845))) (node (node (lf 2886000675) (lf 1026915279751708696) (lf 8560181070686570725444) (lf 2886000675)) (node (lf 5033746499) (lf 1026940568653824090) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971941) (lf 828744803935240200) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211601) (lf 909828289865531414) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 125353386082315) (lf 891809493980594224) (lf 11074084997)) (node (lf 59926672416781) (lf 8633941012189639344172) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125705) (lf 1130534358286712852) (lf 119310502125705) (lf 119310502125705)) (node (lf 811091) (lf 7453376393276635529224) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 100064886964278) (lf 891802891542118436) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 8412697182392592056374) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1103486373316771876) (lf 14295916739) (lf 14295916739)) (node (lf 210014640521278) (lf 8781559983183671934988) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1261056275853262856) (lf 1026937269984591883) (lf 7453376415266868084784) (lf 1261056275853262856)) (node (lf 4362592315) (lf 9150566950839874437184) (lf 4362592315) (lf 4362592315)) (node (lf 1558297154224275530) (lf 138001460625470) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457325) (lf 7305793440084505690132) (lf 3457325) (lf 3457325))) (node (node (lf 6778363941) (lf 954865381221548056) (lf 8560289158177139441734) (lf 6778363941)) (node (lf 11953868501719538221060) (lf 137999447818248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616135) (lf 738678308946083848) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 8560289131788860375062) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 9060401176) (lf 972881983854805054) (lf 1630343)) (node (lf 792728653582860428) (lf 1026915279752052780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291233317385788735498) (lf 1130525562327777302) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 102263641784378) (lf 828759099599880230) (lf 1543675923)) (node (lf 135802505339063) (lf 8633941019886220738618) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237781) (lf 1130507971215212582) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 765699907515662356) (lf 3227913) (lf 3227913))) (node (node (lf 1812111373) (lf 9060532310) (lf 972885284000301124) (lf 1812111373)) (node (lf 106115691372703) (lf 8412697192288196706376) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 134704670638160) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 6125012669280108625942) (lf 3391803) (lf 3391803))) (node (node (lf 6912663591) (lf 981894675969933336) (lf 6912663591) (lf 6912663591)) (node (lf 15369543813) (lf 137997836746760) (lf 15369543813) (lf 15369543813)) (node (lf 7047258185) (lf 7453223270889304653832) (lf 7047258185) (lf 7047258185)) (node (lf 3408231) (lf 828753601236353050) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 8781559990880253329434) (lf 1138821)) (node (lf 1400875) (lf 125351171489816) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1103490769752735756) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 828759097586614280) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 900814488306286599) (lf 1071978767843180638) (lf 1400971)) (node (lf 12819226795) (lf 8633913996089433210934) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 134701315784742) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 172037) (lf 105562176667712) (lf 891803991053746214) (lf 172037)) (node (lf 1531963) (lf 8634058113476532584506) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 1103490772168654896) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 128652189450342) (lf 1071984267011932264) (lf 14966579351)) (node (lf 106115557171377) (lf 1117009263874326612) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 7231790284410349322248) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 7453232285785140805654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3473789) (lf 101166211137574) (lf 872488965)) (node (lf 6862972516324592599178) (lf 7084387488397454164012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 1103478675661520916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 7453340364479616499720) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 7969786163542802956324) (lf 1302673)) (node (lf 12953460881) (lf 9150485880549023481910) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 134705073881182) (lf 16040845519) (lf 16040845519)) (node (lf 3113068) (lf 7010510422517748121612) (lf 3113068) (lf 3113068))) (node (node (lf 84023517546408279781031942) (lf 109960223309896) (lf 909820588586516522) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 8412670166292385923136) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 138001998348358) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 7969786154746709934100) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 837769590141796376) (lf 999906875724660804) (lf 11476967587)) (node (lf 14161584323) (lf 1117012562409209946) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 675614716265152520) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391829) (lf 882787995705966614) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 94560952975371) (lf 1044931881311469616) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 8043681230626878980140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 128106595131529) (lf 1103472078725873686) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023669) (lf 8560181037701221892104) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 100064618659894) (lf 909817290051633188) (lf 5435957261)) (node (lf 169328146415636) (lf 1026920777444524086) (lf 169328146415636) (lf 169328146415636)) (node (lf 981901281160872082) (lf 1130514568150859812) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227907) (lf 6272568606372032331796) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 116557561512020) (lf 8560199074089963962416) (lf 3959644179)) (node (lf 34638576148527) (lf 1116998268758048832) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287405265141786) (lf 1130534361105285182) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375413) (lf 7969885233938512265236) (lf 3375413) (lf 3375413))) (node (node (lf 6778298373) (lf 102261426962456) (lf 8781650089261079969866) (lf 6778298373)) (node (lf 117111478853827) (lf 1130494775062216712) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 855771899257929736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 765699907918315546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899086345) (lf 119856096296984) (lf 999906880153960516) (lf 4899086345)) (node (lf 1433647) (lf 8412697176895033917484) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 1130493676758532122) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 6124985642184786214924) (lf 2040053) (lf 2040053))) (node (node (lf 3422773267) (lf 981886979388424203) (lf 8191147093527231856678) (lf 3422773267)) (node (lf 105015642742935) (lf 8043681238323460374586) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 137999850012710) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 882793497827508244) (lf 3195149) (lf 3195149))) (node (node (lf 19059081228) (lf 128652189450326) (lf 108863999836230) (lf 19059081228)) (node (lf 864796144299327662) (lf 9150611991234194735176) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 778319) (lf 1130525566756962392) (lf 778319) (lf 778319)) (node (lf 3211583) (lf 747685509140365334) (lf 3211583) (lf 3211583))) (node (node (lf 100066766635142) (lf 1117002666804314136) (lf 100066766635142) (lf 100066766635142)) (node (lf 43435608825923) (lf 1130525561388253192) (lf 43435608825923) (lf 43435608825923)) (node (lf 15638241481) (lf 8560027915313891016712) (lf 15638241481) (lf 15638241481)) (node (lf 3359083) (lf 7453250302382673575962) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 792723705108496420) (lf 1138823)) (node (lf 58827831861283) (lf 136347495743512) (lf 58827831861283) (lf 58827831861283)) (node (lf 40136939708425) (lf 1130522263121756172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498567338) (lf 7969786148149640167432) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9887652990688889487364) (lf 954857684640038919) (lf 7305658340891777351716) (lf 9887652990688889487364)) (node (lf 16040583343) (lf 864791189785149494) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 16443179168) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 747685508469276684) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 116558232961156) (lf 1026926274868150283) (lf 909818389563260966) (lf 116558232961156)) (node (lf 1414164371814629418) (lf 9150611983537613340730) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882121) (lf 134701986218032) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244315) (lf 6494001592850987663380) (lf 3244315) (lf 3244315))) (node (node (lf 10805821584) (lf 1117021358502264843) (lf 891817185193279550) (lf 10805821584)) (node (lf 869299194305118384) (lf 1053962166686400598) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789635) (lf 7969660047360073564168) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 8560036930209727168534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 91270203179046) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 8043618180232095678508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57730333745161) (lf 1103486372243030036) (lf 57730333745161) (lf 57730333745161)) (node (lf 1949928) (lf 8560145008904202862600) (lf 1949928) (lf 1949928))) (node (node (lf 1433739) (lf 837769595577647158) (lf 101166076264484) (lf 1433739)) (node (lf 483379) (lf 954863183406465078) (lf 483379) (lf 483379)) (node (lf 1513254010252492816) (lf 1103473179177041956) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007229) (lf 7453250294686092181516) (lf 2007229) (lf 2007229))) (node (node (lf 100065692762246) (lf 1117002667811340360) (lf 909828291610361904) (lf 100065692762246)) (node (lf 9224218816401005428890) (lf 981890277923536960) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16644776148) (lf 134704671424600) (lf 16644776148) (lf 16644776148)) (node (lf 3162411) (lf 891813891221798932) (lf 3162411) (lf 3162411))) (node (node (lf 12013854883) (lf 100061329932312) (lf 8560289157077627813956) (lf 12013854883)) (node (lf 15235342531) (lf 9150639028225121796196) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 720660611901636616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359063) (lf 7969903249436533407766) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 102258473893899) (lf 111063023747146) (lf 1105927)) (node (lf 103915460059301) (lf 9150485875051465343020) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044945627757707400) (lf 1130500273559961622) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007219) (lf 8560199052099731406856) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 1053942377691824182) (lf 999889283538616356) (lf 9731940489)) (node (lf 34638307581975) (lf 1116992771199909942) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 1103503965503078436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 7453160227091591118868) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 1117009263874179079) (lf 909831590682116158) (lf 120407194820755)) (node (lf 4228341791) (lf 954873079011115080) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 138001997496390) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506485) (lf 8191264177221939052564) (lf 3506485) (lf 3506485))) (node (node (lf 125355869642914) (lf 954868679756480536) (lf 8781695136252470034526) (lf 125355869642914)) (node (lf 125908377182403) (lf 134702523547656) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 972865489569775624) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539297) (lf 909815095994433562) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900799099506311300) (lf 6845300747) (lf 999907979665588294) (lf 900799099506311300)) (node (lf 7449485359) (lf 1026915279886385196) (lf 7449485359) (lf 7449485359)) (node (lf 129207314768067) (lf 134702523695130) (lf 129207314768067) (lf 129207314768067)) (node (lf 991351) (lf 7231790286609372577804) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 102261426962443) (lf 909828290939273254) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 954865381355978810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 1130534359494672422) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 972865490375082004) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 119855827959898) (lf 1071965575314260038) (lf 6375596059)) (node (lf 860289795624386718) (lf 1026937269984608340) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967062734) (lf 1130534363252768862) (lf 14967062734) (lf 14967062734)) (node (lf 3326271) (lf 972865490509299734) (lf 3326271) (lf 3326271))) (node (node (lf 2617548809) (lf 116555078336536) (lf 2617548809) (lf 2617548809)) (node (lf 56630151012419) (lf 1130484879725854732) (lf 56630151012419) (lf 56630151012419)) (node (lf 1925227) (lf 7231871349203642138632) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 909828290133966874) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 882790194729222170) (lf 548869)) (node (lf 3288637449) (lf 6845808664) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821735768226848774) (lf 1103473177566429196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 8191102041038283653128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1138699) (lf 136348502523928) (lf 1071967772726902858) (lf 1138699)) (node (lf 7449468967) (lf 7084387493895012302902) (lf 7449468967) (lf 7449468967)) (node (lf 14832672909) (lf 1130514567479771162) (lf 14832672909) (lf 14832672909)) (node (lf 974935) (lf 8559955859918876213260) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 1116994970222805003) (lf 1071957877524906022) (lf 14161240211)) (node (lf 136902151184567) (lf 981886979388653626) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641372183) (lf 1130514568553513002) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 6493992585651732906004) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1117012563684425818) (lf 118759604551760) (lf 10805829783)) (node (lf 21475369008) (lf 981901273845153876) (lf 21475369008) (lf 21475369008)) (node (lf 122610177917086) (lf 5534689829625983565832) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473729) (lf 6493992586751244533782) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3539321) (lf 909817295420342308) (lf 1335435)) (node (lf 102816082665643) (lf 7822239236948668891180) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964745) (lf 134700913033236) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639370194860933164) (lf 909828288926007304) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 139275) (lf 981879286095626284) (lf 7010528450110397169700) (lf 139275)) (node (lf 11215908654132681342992) (lf 9150449851752004452406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 138001998151750) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933528) (lf 891800696545394700) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 47830433718291) (lf 1116998269764829248) (lf 972868784883367974) (lf 47830433718291)) (node (lf 105016045559963) (lf 900825484362317888) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385241) (lf 1130525564072607792) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 747678907372978196) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 954857684640038936) (lf 8560262132181328658494) (lf 1335331)) (node (lf 1597507) (lf 128649974825046) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 6051207670890045292552) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 8191147084731138834454) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 909820593955225642) (lf 4630814725)) (node (lf 59926403964965) (lf 864785692227010604) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 134700107169812) (lf 128106595147973) (lf 128106595147973)) (node (lf 974947) (lf 7969876220142187741192) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 954863185621057590) (lf 7453340379872779288612) (lf 1433759)) (node (lf 12282388643) (lf 100062403936310) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1130500274499485732) (lf 6107619411) (lf 6107619411)) (node (lf 7449862207) (lf 7453340366678639755276) (lf 7449862207) (lf 7449862207))) (node (node (lf 48929945346057) (lf 981901273039798279) (lf 7305793455477668479024) (lf 48929945346057)) (node (lf 105565801365676) (lf 8412697187890150195264) (lf 105565801365676) (lf 105565801365676)) (node (lf 52232909905995) (lf 138004682702958) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326251) (lf 1071957876316946452) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 1116992771199516696) (lf 8191327255104513048646) (lf 303139)) (node (lf 55531042021443) (lf 1130484879457419272) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099005867797004452) (lf 7453178234893030866952) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391835) (lf 1044917583902015510) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 116557292929048) (lf 130854233047150) (lf 1122439)) (node (lf 103915728511117) (lf 8634031084182186917932) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175256455500754599946) (lf 1130514567211335702) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056419) (lf 8560262102494514708488) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 900822189384204346) (lf 8781695104366632828964) (lf 11879587985)) (node (lf 101717107957927) (lf 8043645209526441345082) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785941) (lf 1130500274633703462) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 7453178241490100633620) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952621706) (lf 119856096297046) (lf 891820490707484740) (lf 981886983952621706)) (node (lf 106115691405487) (lf 109958008586312) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853205) (lf 1130522267282505802) (lf 14832853205) (lf 14832853205)) (node (lf 3473719) (lf 8191327227616722354196) (lf 3473719) (lf 3473719))) (node (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 1130512367248523272) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274569) (lf 828752500516749320) (lf 7047274569) (lf 7047274569)) (node (lf 3506533) (lf 7010501423015074758682) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 7969903251635556663322) (lf 548899)) (node (lf 1333122667527847972) (lf 119853613269016) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 109964519030918) (lf 134702523580428) (lf 109964519030918) (lf 109964519030918)) (node (lf 13355929156955920744490) (lf 7305676339897124077576) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 614411) (lf 819749699509993516) (lf 1044953871544025176) (lf 614411)) (node (lf 12819243183) (lf 8043618185729653817398) (lf 12819243183) (lf 12819243183)) (node (lf 14765605004) (lf 1130531060154433562) (lf 14765605004) (lf 14765605004)) (node (lf 7986667575) (lf 6125012663782550487052) (lf 7986667575) (lf 7986667575))) (node (node (lf 204821) (lf 954868683179196480) (lf 882796791798988838) (lf 204821)) (node (lf 16644513974) (lf 1116994970223034426) (lf 16644513974) (lf 16644513974)) (node (lf 5973401685) (lf 1130534359763107882) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1117018059967332363) (lf 1044953873154637912) (lf 12819095707)) (node (lf 106115691389105) (lf 8634103163766457532500) (lf 106115691389105) (lf 106115691389105)) (node (lf 23623090256) (lf 6493920521460625080328) (lf 23623090256) (lf 23623090256)) (node (lf 3195205) (lf 8191093041535610290198) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 3391869) (lf 1044925284241702948) (lf 1597603)) (node (lf 129205167038635) (lf 819749697026965548) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 1103473178103300116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960495) (lf 1044936277747367944) (lf 7449960495) (lf 7449960495))) (node (node (lf 81605370723245044590002182) (lf 94567328956460) (lf 7305703376888051138596) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8412616117599299239990) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 16845635664) (lf 16040714443) (lf 16040714443)) (node (lf 2056427) (lf 6272640659568023879692) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 109960491614280) (lf 7453277332776530870314) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 9150485886046581620800) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 134703329247300) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 7453250299084138692628) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 94564845453336) (lf 909834882237677636) (lf 3422871587)) (node (lf 5570617411) (lf 8634103167064992415834) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 7010438362724686807048) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 972878684648833046) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 128651921014795) (lf 909823892490108976) (lf 13221568645)) (node (lf 59926403915789) (lf 9150449846254446313516) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1130488178931875862) (lf 128106595147913) (lf 128106595147913)) (node (lf 811059) (lf 891787498379329544) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 981884780365135883) (lf 7969885242734605287460) (lf 1187857)) (node (lf 837769598262853778) (lf 981884781170737206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916691) (lf 1130507971080994852) (lf 14295916691) (lf 14295916691)) (node (lf 1720439936224313406) (lf 5682272796012252938260) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1261056275853246472) (lf 1026937272601968724) (lf 7969885249331675054128) (lf 1261056275853246472)) (node (lf 4362592311) (lf 1026926275002662976) (lf 4362592311) (lf 4362592311)) (node (lf 1558297154224275482) (lf 1130522266477199422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522861) (lf 882786896194338836) (lf 3522861) (lf 3522861))) (node (node (lf 303109) (lf 102260353220632) (lf 8781650087062056714310) (lf 303109)) (node (lf 11953940559313576148996) (lf 1103472077786349576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029942616103) (lf 747685508200841224) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539291) (lf 8781650060673777647638) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 5771558923) (lf 891820489096872004) (lf 1122313)) (node (lf 846773498580123788) (lf 94564845797420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198019) (lf 1130531059885998102) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 102260353220619) (lf 7305703377987562766374) (lf 1812111379)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 1103490771497566246) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 792721505279934484) (lf 3260681) (lf 3260681))) (node (node (lf 19059130388) (lf 6845808651) (lf 999906881764573252) (lf 19059130388)) (node (lf 105015911309487) (lf 9150566955237920948296) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087639) (lf 138003608223824) (lf 6376087639) (lf 6376087639)) (node (lf 3440955) (lf 828747003898052630) (lf 3440955) (lf 3440955))) (node (node (lf 88859811120685952352403462) (lf 1026930672914726936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1103500665089097736) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032777) (lf 738665111048454152) (lf 8121032777) (lf 8121032777)) (node (lf 3424615) (lf 7305658335394219212826) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1044919782925271066) (lf 1204357)) (node (lf 58827026571307) (lf 1053967664244621336) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120453701) (lf 1130512367516958732) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7305703361494888349704) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 900814492534374444) (lf 6272640672762163413028) (lf 1663115)) (node (lf 16040452267) (lf 9150422830154240180278) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 137999850668070) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484952) (lf 7453178237092054122508) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 696341) (lf 105558888153099) (lf 7969885243834116915238) (lf 696341)) (node (lf 34638576115755) (lf 9150566947541339553850) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 1130512369932877872) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 8191093040436098662420) (lf 3424537) (lf 3424537))) (node (node (lf 14966841503) (lf 136348502524006) (lf 7305793463174249873470) (lf 14966841503)) (node (lf 106115557171361) (lf 9150639019429028773972) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181475939) (lf 7305577260705321746440) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 747680006884605974) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 855775199403425830) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 7379535393577343860780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1130500273425743892) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 855758701360300040) (lf 16040943791) (lf 16040943791))) (node (node (lf 1433745) (lf 1116987274916986924) (lf 855785095276511268) (lf 1433745)) (node (lf 864788446912544912) (lf 954863182332723254) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770998051014) (lf 138003608764510) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056413) (lf 7305658327697637818380) (lf 2056413) (lf 2056413))) (node (node (lf 100615985488019) (lf 109958008471563) (lf 7969903260431649685546) (lf 100615985488019)) (node (lf 9224227824150620029098) (lf 954868680964603968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762026697) (lf 138002266783818) (lf 136903762026697) (lf 136903762026697)) (node (lf 3408169) (lf 8560081965106489327636) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 864791188308672536) (lf 1044942872669454404) (lf 12013838499)) (node (lf 15235326147) (lf 9150639022727563657306) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 7969669054559328321544) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424597) (lf 7969876227838769135638) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 94567328481304) (lf 104465953980478) (lf 11074183301)) (node (lf 97318390292645) (lf 8412616112101741101100) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 1130493676490096662) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056437) (lf 8781541966586139164680) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 100062403674123) (lf 8560199067492894195748) (lf 3288473609)) (node (lf 20669825044) (lf 8634103147273783115830) (lf 20669825044) (lf 20669825044)) (node (lf 1744981) (lf 134701180911652) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619))) (node (node (lf 6107389979) (lf 1053958870097805396) (lf 8191327243009885143088) (lf 6107389979)) (node (lf 34638576148511) (lf 9150639008433912496192) (lf 34638576148511) (lf 34638576148511)) (node (lf 121510733373595) (lf 1130522266879852612) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391797) (lf 8191246162823429537812) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565667) (lf 1053944574500093976) (lf 999917870841004112) (lf 125905692565667)) (node (lf 125907571876035) (lf 1130496974085505032) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 891800696276959240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 101165808435226) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899151881) (lf 125353386082328) (lf 1044942876427747396) (lf 4899151881)) (node (lf 3288719403) (lf 981879283612598316) (lf 3288719403) (lf 3288719403)) (node (lf 15772246211) (lf 1130494776270176282) (lf 15772246211) (lf 15772246211)) (node (lf 2007269) (lf 6493920523659648335884) (lf 2007269) (lf 2007269))) (node (node (lf 5570256915) (lf 981886982677020730) (lf 855785095410728998) (lf 5570256915)) (node (lf 135802505322663) (lf 8412616119798322495546) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 1103500667102363686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 891800697082265620) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 136348502523990) (lf 972886383511928902) (lf 1302559)) (node (lf 864796144299327646) (lf 1117002666804559944) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 1130531064315183192) (lf 778271) (lf 778271)) (node (lf 3244351) (lf 101165808402454) (lf 3244351) (lf 3244351))) (node (node (lf 100067236438150) (lf 116554004594712) (lf 100067236438150) (lf 100067236438150)) (node (lf 47833655337027) (lf 1130531058946473992) (lf 47833655337027) (lf 47833655337027)) (node (lf 136904835899593) (lf 6272640657369000624136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391851) (lf 7453277323980437848090) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 101166076919844) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1117021358502264856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852103) (lf 1103503963892465676) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126029114627145898) (lf 8191147077034557440008) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 9731940485) (lf 954857688062918700) (lf 7453232293481722200100) (lf 9731940485)) (node (lf 1450033) (lf 8043645207327418089526) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 16845832352) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 765699906978791436) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 116558232961156) (lf 1026926277485690944) (lf 7969903258232626429990) (lf 116558232961156)) (node (lf 1414164371814629402) (lf 1053944574500454458) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48934106505241) (lf 138000521101360) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083))) (node (node (lf 12886220958) (lf 1117021359777448042) (lf 7969885257028256448574) (lf 12886220958)) (node (lf 869299194305118368) (lf 1117012562409111638) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789603) (lf 8191020976244990836744) (lf 15369789603) (lf 15369789603)) (node (lf 3424585) (lf 828755799991205910) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 972868789715271718) (lf 2483134469)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 1130507970007253012) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973810352) (lf 8781505937789120135176) (lf 15973810352) (lf 15973810352))) (node (node (lf 1695883) (lf 864791188308672523) (lf 972878685588357156) (lf 1695883)) (node (lf 417827) (lf 8634031089679745056822) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 1130494776941264932) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 7453277316283856453644) (lf 1810621) (lf 1810621))) (node (node (lf 100066162565254) (lf 1117002666804314123) (lf 972878686393663536) (lf 100066162565254)) (node (lf 9224227823600260169882) (lf 1026926274868330560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006204616) (lf 138003206307928) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195179) (lf 909828289731313684) (lf 3195179) (lf 3195179))) (node (node (lf 15235080355) (lf 981884780365135896) (lf 8781560015069509140550) (lf 15235080355)) (node (lf 14161633475) (lf 1117021358502264934) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 6125012661583527231496) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408215) (lf 8191264178321450680342) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 102263909990424) (lf 12349341776) (lf 73735)) (node (lf 95119232770189) (lf 954857684774584364) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 134702523662358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2056439) (lf 972852292208951304) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 1044925280483409956) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 9150639002936354357302) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 1130525563267301412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 675621313334919188) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 1117009264881107028) (lf 972881985465417790) (lf 120409073901723)) (node (lf 4228309039) (lf 8634031099575349706824) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675162) (lf 1103500669249847366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 8781559987581718446100) (lf 3522869) (lf 3522869))) (node (node (lf 1026915284114751620) (lf 105558888153112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295834821) (lf 138001058430984) (lf 14295834821) (lf 14295834821)) (node (lf 57731273498697) (lf 999887087334047752) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375461) (lf 87971265642522) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 9328967704) (lf 1044943975939375174) (lf 900799099506311300)) (node (lf 3154468903) (lf 8634103141776224976940) (lf 3154468903) (lf 3154468903)) (node (lf 8634058124478159274122) (lf 138001058578458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 102263910350906) (lf 101166210482214) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8043735281518988918842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 1130500274902138922) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 999887088139354132) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 119853613269003) (lf 111063023091786) (lf 4228112407)) (node (lf 1581121) (lf 116555078352980) (lf 1581121) (lf 1581121)) (node (lf 122610177917086) (lf 1130534363923857512) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 999887088273571862) (lf 3350935) (lf 3350935))) (node (node (lf 7046750245) (lf 1053958868151468056) (lf 7046750245) (lf 7046750245)) (node (lf 56630687883331) (lf 1103464381473275916) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030211084387) (lf 7305658325498614562824) (lf 61030211084387) (lf 61030211084387)) (node (lf 3178861) (lf 101165405175834) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p39846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb298ac05303b54c4e63d817918b94c4604892e0a61f20a4384530d80d601ea984c0af25c74b8c37453078a0e04d2982c29900d60ba40f852bd900e1c7a694c6b30d5e4c22370c6b90d661abc3709307012234a495e8299260a09ac984c1bb04794bf6359838f05d20dd295ecd2919c24c1c97e8cfd03fa2fe402492129a534c1c37082651a52014c97e92bd19fa080498452bd80d60a640d992bd03e14c2e0bc812ea613484c5fc53078dc24c0c982d2f519754c0e35c86b30d5e09bc1398095052a4bfa97ec6e10d721acc35780b1016a02dc1bc82af25fa09bc980c27325ff06d411e52fd81421b823c9c8290f251b5e24c806502fa02bc38086d70f2e15bc20152fb90561bfa97ac1890d660a3c1c983788dc31b846a352d18d721acc96852db8cd6197c034806b06024b6a370c6e10186308c65d46e18d664bd43708d29071e0de496bc0b5056d308e359818907220de2370c1e51a1e1b841208ce10486308c029809125f62fe405292d705d2080467e52fb80a64be606e807aa5ef063c96052f58dc2079468780b7017a0a3c69482410486338461192f380a60292978c0f902714bbe38788070e651b869798d47071e34a497786e10d66077467081fb19fa4bc4174837ca5e74bbc359837925e31b8414c828f19fa34a40fd81dd19c1079635986af012a0792913c097244d1cd636e8734a5df062465d52ed809201ea975c83f0fef20c43fb52e985d604e2972c6b30d624b920f2c295047107760ee801903c94b9e35986b125b3024c0b3445388a635e2370c6e125b64b62972c10102d54b8e41486fca5c3014405252df8d621abc25284a125bb358c9228d6aa5b71acc06080c306f94b6637092d725b60a641478cfd1a52080496c8bf8a5b71b8496b86b306ea4b645fc8d47071e34a4100820719fa4afc67052d9a59e01ea96bc6b325ab02d4969c0b706f94afe0d981f09af3019c04046e18cce195c6bc86e117f2019c967808108ae114c2e246e18dc2197c32b92bf1afe1aa4174820519f94b26277811ca57f1b846bc86a51a8d22ce0358299036607ca370c63d0bea18f495f86af150a0d2452e88b317f22a0c2cc868525921fbc37088410d954b262ed92c90ba922ce45992cf01014afe2ed8d790a1a0d2495f52d1816e03941d28378a59f199c32b804d009e1722964c4231ae54afe33e86cb257747cc34b4d798cbe195c6bc92bb257e4b243538d7f14ba10dc6b952c9a5761abc2f992c915094b3603683b1081d4b2e00d802f03b54b262ed92bb257e35e452e8a830d0a166496488410dc21fbc2ea841f1ae54b261a486caa57f17d495f52c78d0a1b2c373c83b0dce20b641686b4a57f199c32b83e10b894aee95d92bea58b038c03d52c18d661ac4049816aa57f35e41a48c71257e35fc35892c109fe14046be8d63032e4b0e2588586a583179453752bf8bb647de33e91f6a57b0ba46a352bb85d6351a95cc67d0d320dde2ed863c86eb0ddc06383748ed319e41ef856b09e51b963728768a51b4a343b552b7837a06fc33946e38dc6209295ac6790d814ace33f85e30d2d4ac60ab816ea55f19f43665277a4ee1daa956c2d325572074954c8310ead4a9e40f86e10f0a0e02952c29f07011b4636887ab09794a8e34583fb0a114a860cb8379253f032c2c252918d6a163c948882ea53b1a4433a83070d554a6e9168030a5331b9c3c052978d121b323b0c83d0ec14a562fc863ca5271ed4948c8310fa91d663ac83830dc21e12947c83b251b20f43aa528b85a648be35a922f0eb14a262b486c0a397145c1fd91caa50f04b41705285857607b416f48139026194a941c7270f6f20843db47c58f8a20f439147198dc61c62940c0770a3e36da93fc7cd0fb61dc293ec7b324f720f43e252798f8a49de41e881aa4eb19d42fc86a6a4e71424938c7b30f7b20f43de526f8e4e49b64108758a4d70ad415680cca4d300ac01685a4a4cf070414b8236a4cb0a4c11b52638ad60fa424452618ad211e4244525f8b16497640f88210fad496e33b85c4a4b31a241a782dea4af144492ac4c109b5494e0db81b5247949460da825d0469493e258921ca49b019c925c0e500f5492635f819f033a06241ce524781fa0462922c09709560ee423f524381f20462920d2411cbe10847285241a46e398c2128e4ea47f046401581e0867b1acc1a1833ca47b1acc19e523b868a1b0291cc0b90192067291bc437083e3952205c06d081501f603380e300f948d6403870ea46716ec918c6b50fc648be4108832a45b06dc0dc8672a45701b4255840aa453025c3578bf5244f12b423f52258d4a150a911c0e32443061c0cd521f896a03327abc0ff09a93b867b38ee10a023d5a90ec18b0afd486e2b8858ea433038c90bc18703394856071921380ce01ea908c0e300ce114c03e41a5816603040d0419f834a02d40cf46ad8cea1ab2907c0c70341483603380e500fd482e033920988aa01fa903cbeb0a922fd22c0c18b033915f62c080c90af9481635a8381105e20c43c152038d0614cc34d52018a9a47fe35a87c523fb20f441651fb837608d28fcc6990b6a20743f0c8310fc147de34c91f58d9647ce40d91f1907a20ea8f7c10702c947b6341869aa3d713342678030a3d306ec14981f8a3cf15bc8f2c4c70a99478e28c852f164d478628c852f1555477e5a28517165d) (ReplayFast.packedGroup 6 0x5fc9c4835b0e1e201c3a18a1b18ea071c0e5822118f24f1e0dd82930479286e35c93c7242a49341d0475782ce31fc183810b0d5e1acc9e689d71106287c3ab8831103a4f742f28a1a8eaf0af402f816705b21d5c3b682d1063e0c8c0e381cb03fa0d6c1ae822118ee1d041778819189e1c349c453cd8286313c63982ef07364f2663b820118f54f1e08586b70cae1abc334805b09f24eee087811713fd4dd663686c718e14d8e14681f0a5c71a6446dc6b5103a20c4417476b8eb61cee406873a82cf1dac0b3835911b64eea56bc0af25c601e246dc6af11ba1ac49ba86b311b64f1c61248db8ed6059c9b18ad711b6050c9e48c4f030e04fa9e4c6af11ba1ac49e44ad795ae1abc46e86b10d664f1c5e54ad7a6ea059c3b580e311b61adc32b86af0cd24d8c03d804d009e4b3c27c8ad7157e07440898c2ca7771abc46e93750ed6059c46d93b327760d2435c86b10d660e846398c2925ca314c9e68bcd01ca01ec9e7c01702d14f36357814313894dd635886b326ea4e8e04993a2a72b314c0a38bcc91b71abc1ac88daa6eb059c3b593b327760d2435c8901189e4d8c9ba8bcb00ce012c03d80e501c60e829bac14718fe31cc645839b18f6083464786a5061d4d8e3578359138928c605a80c12649240603480f90279059e9b18167189e28c464681950d661abc480813e94631ac435786b314622c520b3d3630d5e1acc48286b125ca059c0c28c528dc71b8c3dc52bf851a4afa92ed25d0b194d8e35986af152a275c0968b0c8ed71dac6408d2d06124d8c1cd8ca2a6c71ae49d483a08ed71acc3b586af120a4d8c9ea86af0d66309408789d6a6c74e5463f8d4f26ea31ea6a7c6b3071e0dd2518c57916191dae3b581c527191dae3b586b3279e4f5c6a793cd031e0df414a86af154a0e3c35c826b14620af40e59362a79b1abc552838f27b61ac43578ad10d660df40cb93cd1919353e3b58c7f031e4c9a3b5cd2d27861abc9eb86570cce0af418f876b107a1d5440d82d105a607140e88ad70b8e176c9ee8adf0d4a27140a28d4ea7bb19f434c53db853a19029ecc83f0f8f20c43e353d78d120b0c18f876f0ee620843c68765108e0b7c0f692970d621abc5d98579174d4f5635886b3031e059a9e7d3cf25330b0c18f876f10421d943b5883d0eaa4a6492c81fb05a14f4e5db857917554f462bc8a08a79f1acc1bf83751902024c9e186b10d5e27149e78d51032205ac00b80fb187e050c651921517c14f3e35886af15a24f362bc8ac8a7974c8c3a053c98d664f1e0c28166903f208440f53c58e0a02ba9e1cc8125ca318a9e0cc61277f4b9463f47b590621ed29dec2bd05a54ed611e8d02a7670dfc35786b3276a4eca9ddc6af0d664ed457653b998ee3204335865f0d5e1acc627830505ba4ed454a53b7871e31fa9dac3590d5e0d345525299a7420e0494c876aa7670d3c54a53b18d0e15cc36653af857a0b429d6cd4b094635529d5c18f06f94ea60c292e6a5cb063497253a781261ac435993a2a74b024c35886b3006e30fc9d1c0fb02d14e861618359063d4e7606f9310907720f441d92aea72731e43038c86a63b4c749c552d1816a038c968531da6ea0a7498e8ceb03f608046658bdf009a4e4a903d20717954c76359829d273a0df49ba92db03ca1abc17a863903e6125425a802b25ee4c6498e86b306fa0bd41bc837f18c201846808d3b04ee036c36e539d853a1abc9cd532d84ee09e4671530780c2342c682932d03024c1a9bac29f26ea190414e8c23273a4e7e1748c96a73b0a7c320829d0d5e1acc1be939b819218e29b3c4a509424d9a9ccc6b303260bac1be5397840e32fa9a1c0dd26854e5607d92f6a71f06cc0ed52e1816a02ec9705375a71e4e2c14e8c2326ea4e4e03386af00f64e4605c8638a5d301a40c992e8a71f4e2c14e8c2304022f32994c6af265218e29c6c2bd26c54d669ac8c52a7170a7c32047538ea61cca9c4c12f01e603b4612473380c61c0c39980af0c6207ba9c3c221270b02bc97d873e8e7b20a439e53838d621abc68392451a094e060c48c23072202dc0cd537f90321cc2619cc5b18662f5c9bec143025d4dee0fd820117a14de60c4839126ef038c0cd5375802e012402592f726e73014614816d18e54dc60c9936f85d64db2376c8190dd94db6034813ea6d71ac43578beb248a2f9a9b4c60719e54d9e679924519e14d9603080af264204d29b1c2d1251a0c7a9b0c83d0ed54d7e1d98492a6bb1ac435792451ab94d6e16892aba5561a629acc17918e54d5e025807ca6ab1acc335865f0312308c180837ca6a733cc2e98d5a8deb20ac37a53518d621abc63b8c870ba6491464251fd8ca61ad48fe880ea69f1b9c366534d8dce4aba9a5cd5d268e35ba9a4c82b0e7d4d1e2589338a68b1bf441486f2a687024402480a48e0f128c2538d5a8dbf1e7405786df0e0d4d0638080aea67f20643cb533d80c60194678533b875a141c20453398d62161a99bc5d308094cd6015823ca667346c9228d16a663181c1d6854908d94b9604992e4a65f49146b0532d81d603cc97b8c78a65703cc98f5329892a1b72993d2e718fd4c96025807aa63f4c7c057532390321c32990c70d10321c0298fc7030ea748d409746dd815e1c1415386dd0ea54c7698d8c8d0302313a98dc17902fa31b298cc08b011a31e298bc0db01ae)) (q (ReplayFast.packedGroup 6 0x34fc69893268e0b1714680827f035a017c335865f193e4bd40738d2d05fa1c1463082dd028e34fc69893a918fd34c60bf808d0d6603cc18d8a8908a2112c6988d3b1a6a0ea424c92fb802202bc97d86d28e0b02340918069030e4f0409c817b063600ac0128017019a12540ed80af047e1c1410f92ff8fa21d12663c6af0d66331c67f809525fd30de61882010d2a30dc64d8695186230dca02940d99460e3c1895405a80a1a546188c37061e0d24335865f060a4b949218a1b26e5502e07c9400a487015c9215409a8120d8c18d86c7191e18ec64854098d5e1dec3e88705015e12a496f9407852218e29ffd3ff192117160da85c4a80b1a546188c3703fa324aa01c069027950060348195027530de10092f7186d4ffe18d8d0e986f30dc6898391062530de9ff810f186d4ffe1a4866b0cbe0c3c18293fb80d203e49fd479190321e429c0c1dd03c206d41374c3199d630c49c08c96a7ef03e49744c31986233ac34a93f701f2325c9fec06927f7061c09d53f98efe1e729fbc66b0cbe0c1418753f581221abc359825b04714fce92183049863043c61847218ef61f4439053b9a68a02ba9c7c05304be4e260da81daa6271bfc05752f787360c4a95fc2910c7930b69d48c96985333fc18d8d12981b02549d347778eae0e1a384c0e1056d171635786b3012a095c11d40058bde17ac102820b041a176c9c485c5185a4afc0028ceb19ce0e6c64b400585b20dfc02f92f705de0ba40028c7b186e4c4c62e8d1301de00dc0a1812f0e121c3441488190dd21ddc03c80a901a20d8c606831b01224fca002c39b18524e3c0029373143631d29c7c14318a54bde0358ccb1a2206cc14681f2a57f1a549c7806b25ee01ac95f8cc7036607c49d1c29b0c7d4afe03592bf0736324a9c7c30f19d530b62e285db0d2a1ac43598093185a4e3c65f8ce7279e0ac40ed802b02d14e3e035830f25ef332c95f8d10985b05440b392e50126195c33386b327464e9c97b8c57198e171c6168cc30286274c158938ea74719ac32f8ceb19ce0e3c18252f7a7524f3c97b81db0d724e8c1328d1105d20e829d1c093274e4f3c97b81db0d724e7e158826e8b8b1ac435993a30b894e3e10c89ac8b8b17146918cc71a22339c982c1b32609348e1c792f5193d171634a939f0d7219ac32f85c5073a33ac66582ff27d9171634a85db273e195c33586670cbe1acc9dc8305271e31ec6638c5d1a26015c0d981e10b8a04841f284ef1a46051c4e5886506364fce9d38cfea71f0e6c158938ea72b4e54659538f9926015c9c753b98d2a0c3a9cfd3b927e60c3c9cf53f381f201a40c98138a7734ee417582f519d54ee607c939f05de4f8c65f539f8d720e7467593b919954e26102820b041a1a541898ccb1a2233ac602c1b317fb0a34377c06b03e500166028bfd26b20b6402f8c9f00f200143779235271130160688c9b1926286c60240058cae199c62c8c5718ba06cc00281db03ba016c2e24bfd806a00dc6168bfd143630da002c2d9047e095c132939f00be314c602870f01a20012605c6ed0ded1c3e079812e800b022c02f87090e1e20a440386e90e8601e400280351816304c14093f18636087a9f7c4c70ade153a9f5c6b327d54fb603592bea7d7063c1478378a7d3023410f53e5a7ba083c39d8822a5ef4b94335865f005606cc97b8304a7a30a841c353cf81261ac435993cea78f0d341c0416781024ea40b353a78d5e1acc9e341678102059c04093a703221ac43578a1127a232da9d3d2e701011db6418876c984b201c3a14167a5ca314c0a193a7185102066398081184a059c5e5924b80ce220602592c482cf220463d8c7f0102083464786af0d66492c3528167161a2eac9ebd3dd276f0af49564167910231ec1068c8f18fe492c3528167040231dc1778c4f0d6215f42a08c8d0896141c642524b910231ec1038c75041a323c0408c2500ae080463b81b303c2170c35b86570cd213cc0904881810230944408c8b80ce012c9254881979622049db888102ce19ac32f8c8b05fe0e6c63953b980ae06cc694c2b103b5322e0408c2501f234a463b81fd27c922060b38c8b27ae2204694866b0cbe0bf463b8205191e1a941894d2982ce0bbc63f4881a7ae22040398c8100be4ee41468c7301ce0adc11f8d2903354f9e3d893df8efe1bea694cc4f02fe1abc35980bb031634a46468c7926320a049ef8c850a0e2d0c1a68b0ca7bf01ac35886af248a321c25080af0dfe20ac39f8221034e07ca440cc810d5e1acc4404c8b99164f5e97a8c729917322c6478c8127be4f5a9f2cc7527c7015c08c53e18e8a1f4437c53df81ce31ca9ebc63b19221b1c6468c7327ab062c0d053cd81b23222967c0e104ca0ada645c6570cbe176c353831318fd286e04880e104ca4bca3abc81f0f0902063ab8c7f0626286c0408bca9437286c3ab816706264b3c0a18149189e322c17786a518ee081464752cf8d5e1acc4eb89e5069a4e3250dc75702ce1abc3598c7f062602045e5820703fa31ec63b92fd05de320462781431103275c1a689e48103042c35b86570d5e19a403393bb09ea13e429b804f01011d5e087875717961abc35989d7110231dc9678c75271a0d2450d52cf80ce1abc0e881fb142e31ec967924a91031abc44186b313ae22144408757179631fc0b3810b05b20bbc1748c4f1902) (q (ReplayFast.packedGroup 6 0x17ca0b80af0dfe20ac38d94452876061c0c58d3126eb4c64a25815b01e64dd2a25d3ff0636511a698d44502ae030406380b502ee1ccc6168c0d2632509ca079413282e5114a1d818b1a62512668794478d8e342aa22d4130e66032406380c101761ac43579433282b505423f544389de150aa1ec31b1a6150eea1e8c2d0e66303498c940f02ee017ca099417015e1bfc415873f0e36510418d815b0016087c11f943aa8831ccc6068c98a87f050c098543d82ae1ccc6069413282e503ca138c2d263205dc05a80c7018234c464c543b985a1ccc6069319281e05dc02f9413282e02bc38188070ef2509c05a80c7018250e60fb82b705b20dfc1b14d3180be02bc38188070ef21bfc415873f03e607dc0d382d9043e34c41b154378a0e319aa19c733181a30b4a18c167285f4e4c648542d8c0e11b2a0bc281282d505601781f283e30b640f8540fa826129c24c8d72a81b50346a88189196d502697e8d40a79b1bb43d753558c0e11a2007c28106360034007815b08ca08929a8d2451ad14cde28393648e0f1c1c6b1849f1ad54cbe6a8819518c54c9e37e80ae9a7f506c13d8d0299bf18ec6b84cb398f6323e31d8c8e8e67032435780c70c721cca45fc63b1aa51cce3998193117e320e6418287051233b2641ccfd050a355245fc733030e32ec6598733032622fc61686b10d5e320c67d8d51191a337c685831b1a7e128c2538d59a65e35a269fccdf1a1606b46168c8d011605dc06480bb00be1ac435780af0dfe1c0441588190e7e1e5c11286071ad2491423f8d61074e0ecc2e994151ab1337e06380bb0d5e1acc11e8cbf836a07f466f4c838e66061c6418cbf192e031c1008cc783fa331a65fcc83185a32fc9e44c83895232cc6168177019202ec02f86b10d5e34fc0b38c77264e4c6463c9393015e181c922847f0e024d4464283a707662064641879728294c9e6168d4f8b8a07f463a4d3f8e66061c65f8c9703fa324a65fccb30176032435886af0e66064c0c384a902ee017c04580af0dfe20ac3d28cbf08fe0e9c922870110321e5c64b8caf194e108c99b4cbf811612a43638d4b0a9211ae303846a9973181c58a4cb38e66061c9e047338e6631646598c710402081462e863b18dd32ce39988bf18da031c3638c6326aa314a64dc6af0d662c7a45fc1950e66062c62947338cd6197c0918cbf264e32cc1a4830505ba0a1461681770192017c10081fd040a1ccc639942d18fe31ec63a839b0b8a4f3445f940918f11cce0fe820105ba0a140bb80c9018e1abc0458cb919364f0464981ad06360d8c3bc88070e6618e465d4cb983fa080416e818b197250c46a0839b1a4d32e60638cb90636331c665839b02ae50a2665cd010b8a332a65cc6b10d6650bc5474cb3997e048c61680c7281a50cc6598ca31902022c10081fd040a34b4689839b1a7d32ce0638123281a50cc65f9355185a31cc079808b02ee08040fe8205193e326c6498cb91966353a993c123185a031ca07940d264e32049aa8c72a81b062c0cb8ca2a64f03cc045940f06fe32fc0918177018e1acca19820103fa081469f935506ea327c64d8c93197232ce16c93c104fe4c9c254936509fe32cc352940c9a7f05dc05a80c700be4ed46898ccf1aa60adc2e292cf0c7634fc11f8d031826355413f80d109524e1aa1ac8311023204432954339aa24d5465b540f86fe32fc0918c2d0cd6197c1a48305281e50b4a0f943181160a140bb80b5018e017c10081fd040a349c66f8d7b056e1714967863b047e342c6108d7d1ade06b418d80d1093a4e1410f542d991a062c639540f85ba503c359834d285950be359942d8af22a3265fc123185a032406380bb0d6219ac32f86af0d6631dc64b935503160c146768cfb197e4d9c2a48cf3248a11fc678802f0a0e08f4671831b28570d3c5465367869e503a65fcc97031633ec9b380c702464d54676866b0cbe0c146168c77011605dc06480bb00be1ac435786b3197e338c11e8239005e08fc23f8cf30a9250a41588ce701ae09ec36e54298d621acc54f835915cd32fe64b818b19f6031c091935519da30b463b86b10d660c6c65f8ae70af22b9265fc0c70246325c9aa8ced0502062c67d9367197e339c1cd8cea997f30b463b808b02ee02d405d805f01ae1b7411f8243048230249798cbea84f032406386af284b18e4320542385620e82a10c31b06c5507e358857ca76b031c05d86af0d66069c0d693b499c3343c2e28ce0985b30b406380c101761ac43598169283b00ac0f9541b850209dc68954198192031c35784a30c7235f26a2c6071ad130b66a28c2ca6cf1ac43579366a82f0a246875415883a1012a09c0c9018e504635786389a8b35140c2820119354b7e25492dea64f4c9c65c540f8d621acc1a68a8ea6bf32ac9228ca69a8b08149af8d44a80b201c3bc4c939932171464953c181b232ba9afc185032232dc65c86c7264f18ec65d4d45830a063c6514d3f8b8a340c06480c701761adc35886af259e18ec6aa86071a964d7c23f4d3186fe30de11f82b698631acc14793aa8e0b4c8c38e4005800a1ac4335865f0d5e1acc03b807300e230c410081fd186e332c6888d450b8a340438280bd0186031c065828f052234b417e8d471a6231849e08139063600ac00b802d08fe34dc0ed860705524ecc5764d3184fe06b402f82dd028e) (ReplayFast.packedGroup 6 0x3084045873300be100c203800d02b60c6c67085d3033a325a3cec17b0196031405f849901161ccc02f86af0d661e746bd80af05020a1467d8ce30a0e08f462c802b027535ee3ce8d7b095e126439986ff0e0220ac40c871b0f2e528ca22863b18de302605c80c50cd6197c09f81a307360bf23cec4af02f6032c05f84230932022c02f86af0d6652a40578281050a335467183ad27ea08e42018c09047e1e749ef9460a953017c37f87011056206438d87972946100a6bdc4af02f61264045805f0d6e35ec0578281050a338ca53d3f5091d35ee25780c508461264610873300be1bfc380882b10321c6c3cb94a30806511431d94a518df31bc2e88cfb0a0e3162637cd7b0a0e31baa52c13b02f6032c05f808b0d5e1acc01580eb047a056c18d8c98a94705ec610808b001a0eb40ad831b19a9528605793210261527e357949d853a18e2a4dc20119e14d660a886b326b2328ca4cc2f506f9525e97a8d4ca92b1ac43579493812e11faa48c2dd291f181c54a548d89623572a45c06b051a0332a44cc1b27ea3422a43c4ad284e52163579406a90751f42c354818d5e0a6c31c547f851a50429aac17b01164d526b8c63b040a35c2a3ec4b1096a358aa3dc4b51ae53086a0f8c20a8f31ccc99c54778512022c0bd805f015e1c0440c87970e661ac46838ce328ee4b0c68254778ba650cc6844ce19a1e02549d38cfd03fa3382a3ac4971ab951ce13d828519cd51b63579409852e18e29afc6b10e6612d42c3535581e60b749b24c21a6be15c4610946d28e235449aa9408a8e351c4045817b0d5e1ac492294731afa3584253828300be02bc37e88290f5612f46b7546d8ae230846858097274e33eca3a946ca8e71abc358924528e63582a3ac097051632faa39c4231add30862b88c2128e303646b7546f99f635f435786b31ac251262e98b1ea7eb0a2c9fa4c21a6be15c46b48c211aa25124a04ccfb28121902a24c57126ab51b439986b3051e51241bc4c21a6be15c46be84a30116017c0bd8289015e1bfc415871b0e7e1e946108c0d26aa342a610d35f0ae235f4251808b02f6017c14480af0dfe20ac39f8cfb1842342c303831b035a0892610c57119f64d7c6be84a3011605ec02f8289015e3084a36c2011a4d308604a86fd10521bcc2b8808b0d5e1acc14593f50472308411f94609a774bf469d546b80be51a605786fd10521eac21184bca8cf1b1c6b94cafa5ea32baa32c3b301c2124a6aacced0402344a370c6e11aa9518e6068d0908464b7c045817d00be505c3685461806a0272a2fc28d0c81516e14586409a6f080469b838f1a354d7e2b8935f095e516aa2ec6ed0e81516ea2d9410a6bf15c49af945b85220a6ca2c535fa6be5042a2ccd27040233eaa19c49700be0eb4a19544580be50ce2118404a6bf15c46b48d6f017e12cc6b094331aa232fc685944526be4c6aa22c6b30e660de421185711ad20364045805f288a09dc6939449871e3502a22c4970da150ce2b884b31ac2108c05f849701b2022c02f817b197e342c14086d1815e1b4437e4cbf8d5e1acc9d3823d197e33eaa13ccf50402347aa0ccd1b040233caa07d26b071e4b6a9e0c4af0c714eb635b848ea6bf4e646a0535d8d6602543578297047a00bc35884af08fd335635786b31a0e02549d38297047a33cc0da81fd19a930b66068d088e67504c616818b03121ccc06c8d4d1a8b35cc698c6c71add30b69e08733985a032406386b10d5e34c43998c85248a5044a1947339a6230b43998c0d263205dc06480c700be4d7c6a281870312062ca269419015e1bfc415871b0e7e1e94a0886af0d624eb4922944126ba509c079815b0636503a9aecc7126ba3552a20d4491a054eb66328d051a924d76079831b02b53516a098d45032e4d7c69886b10d5e1acca20945926ba49149d6831b162a18b4a22535d9ac61c1c24e935ca8b35104a0980c701921ccc6988d45032e51340ca935f185a303498c817700be1ac435780af0dfe20ac38d873f0f4a32ec6539245284e03cc0ad831b1945509e6318c67001e50b26a2c733181a3514a0980c7019251343708283284e4bf46804d45a8261ccca138d3128324d7c6168c0d263205dc02f80af28963512a2bcc0d1a01351637f882b0f4a4c646a2545188ce4e0a6a2c6b10d5e326465d8d451a9250ee922940f88d6352a6a2c6b10d5e1acc18d8ca7162a49143638d44a6bf34c46168733181a4c640bb80c9018e017c35886af26be06240c5943b289a503ca0c80af0dfe20ac38d873f0f4a504ca27924528a24d54a2ac6c71ad1514e636854918cd51466be854925b9513e6b186c71ac15136a268281050650446aa544d981a340ca089416a88b4b7424b8d72a663505c998535fa83e4d7a9aac00f26a94d7e65b8d310d621abc2a4935ea833032406386b10d5e504496f8d6128324d4296ec6b10d5e4b72a1dc6b10d5e35246a892450a92352aa07d3830a92342a698cd3128894cbe3158b129a6350ec9978d3128261ccc60686b10d5e0624a068d031aaa513463185071a96181c2a48b9ca663340c1418d54a65f34c4a079413185a1ccc606931902ee017c0918193265e340c6aa8283015e1bfc41587a5289a4cc46a5544d8e66032406380c101761ac43579414a87750eca13873328974bf464f543b994634c6a079413185a1ccc606931902ee)))) (q (q (ReplayFast.packedGroup 6 0x34ec6a686c7197134ee6b98d238966357262bc779000e34ec3bc8007051a3034045805f18ae504499880af1a9a50ec003828d0ef2315ca08946698af1de40038c0d0116017c62b8d0d266202bc6a686ff10561e943bc8d0d000e3034610808b1a4650e4256947b1ae23592686c4b51add315e3bc8007181a308402f8c571a9a1de4a334c57811612bc6b28d4d1a120eb414080af1307315c37f4779800e0a3439986b10ef2260c0bd935925ea34062c38cc293073404003877913064bf4a3c8d409307340468680070e660a3435983790ef2308435886af18a6503c15889830432229a680c779000e1ccca0a8d0129024d446a893471a914d466068c210e661ac42c38cb98d621abc3598d611a1635f4922831b197235a2680c08b00be1de4003828d282a513405786ff10561e946068c210d621abc9a893ff1a0150563bc8007181a022c399805f0d625054a169331015e50ec2c18d50a8771bfc41587a5000e303439986b10b0e50e6610808b1afa342ca388d711ad150b6a3f8006a82b1de4003828d181a01ac610808b00be1ac43579351266202bc37f882b0f4a4ffc68186e11ae2352c04b9414a7ff1de4003828d181a01ac61081510e661ac435993df01ce033447b86c727fd4f7e3638cbaa6eb024404b848ea6a3001c14694110ef3001c3bc92f528954cbe2598d349ae30eb4a164d53880600341d6813518cd343600392fd28ad32fe2b98b9c98a71ac43598573160d1de63bc8c5302f6330c2588d4898a71de40038c0d18a64cc4610808b00be1ac435780af0dfe20ac3d28cbf1a03340c6a4943b0dc132fe0038c0d18a64cc4045805f015e1de461086b10d5e1acc65f86c71a020c6c9978b149a03342c2588d048ef3001c399877902f605e46808c628ef3001c6068c5326623084045805f015e343437f882b0f4a1de46a884ad1a9634c61d684668ef3001c6068c532662022c02f80af0e06201c3bc86ff10561cfc38d8d0d01720a340358c211a460c6c0ad800b043e08fca1c4d23981a507c6854d0d8846314c0038c2101161ccc02f80af0e0220643cb8d0d0dc2348c680cd011a59348e35886af18c6141c5ce862b080d343604580b9000e0a34035943d28c6001a680c06b05de4d8c015814098a7001c6068c210116017c25a84af0966330c6298d491a0a356c1408ce1815e1bfc415871b0e7e1e940074cc382f605f46a84c538116017c66180af18a633841408d2c99c3001c6068c531a01330e62984b51a8212bc2118d2d0ae652a2629c4af096a02e4003828d181a01ac045805f18a602bc31d81f30366330c1408d530416333a661cd0d0416330a629c00708460a34035873303ee0bbc62c8ca3196e314c28394a892fb1ccc4be40078e66001c4bec28f0d66348c1bc4007800e353439986b112fa12542c386b10d5e338496f8d7d094e128c9a8944e99c31254a42497d92fa001ca3c8c210d621abc35980bf019612b4a3d948d19ea35942e98bb31626181c1a694771692337e158823892fb001c67a800719be35c4641897d07e634c40bd808b00be02bc37f882b0f4a1cfc38d8c2119c2003c96e497d800e308439986b10d66513c6b985d312fa2c4c18d86c7117e342a6b8cd7119e9337e0038cdf1a89003e007846699bf05ec003808b00be12bc2598d6519ea35741d68285015e1c0440c87971af610142148cde9af7174466f4d598f2a332e41587a48f3b025414580cc800f507c3ce8c93000e33b46bd8d4899271ac4357849b092e3562003c0070f3a5214641944f192633ec3638cfc9927022c0bd805f015e1abc35892450dfe20ac3d28c210116324c66593750e6632ec9ef8d46999701b437f882b0f4a30840458733117e5142649c6ff10561c6c0bd8c2101161ccc006815b03fa0c6c6658c9327bf039c62c48bf851622fa609c0e1019922fe35786b3012a08e43d5c2b3019911ae073819c800f1e74610808b00be1ac435780bf019612543d58d511a9205f492284b31a96320c37080af0dfa1bfc414882b0de61e942338007117e11ac68148bf8d5e1acc9fa8239117e304a6bdc6af0d62491435b81fd199e305e50d848e8f5712543ce8c210116017c35886af02f6305c64180af0dfe20ac3d2944f248a32fc3d58d7b26eb50b4a2a4d7b8d6e119ca5393828f571e7402f8c21182e1254045817b190602bca2787ab082a03141d3840e997f1bfc415873f0e3605ec04592dd19c2003c65f47ab8dfa20a43d58495097932fe37f882b0f4a1254610808b08ce4b7262cc39b0335305e0bd8495019602fc04586af0d6612bc2598d5b19e20a1405786fd0dfe20a441586f30e361cfc3d28467000e003c68293f50472305c45fc23f01391e76045805f0932108c3ce9485190631646a8817d015e1c0440c87970ae622fa62cc79d290a320c24c808b00be05eca3448bf87e6100c20383a7075a52549a98d6a8f3b108c24c808b00be1e746a88ced02fa22fc3708c830ba602bc38088190f2e15cc20348bf8932308404584af1a960eb462c94330ba222fa62cc79518af20ac3d284669813304c9fa8d028f3b1264045873300be05ec3ce8c83015e1bfc415871b1af6315c60480c518421ccca524c57811605ec02f80af0dfe20ac38d80cb017e30840a89375197e17142838c5703fa31626bdc70110321e5c37f882b0e3605ec05c84230932) (q (ReplayFast.packedGroup 6 0x12cc24a80c5017e23dc148873300be1ac4359897d190a023414092e502d602bc63280eb01f61c04620881902861c340978c2d05ba33c2610c003096a1bf42578495017e119447b82910e661ac43598c2111e6321c6b4808d05024b940b58c6701d6141c5838c5d86b24d92610cc21018a02fc14887330d621acc62e8c6fa83a05aa62ecc21181a000c25a86fd092a23dc63c828108d9308600184b50dfa12bc24a80bf11ee0a4439986b10d66317467988f3190e35a4142808d1841317600184b50dfa125405f82910e661ac435786b318ba4b940b5802b047a31bc1408c8f850a338a637c3ad011e108c47b805f000e02bc38088190c761e5c637840298bb000c25a86fd092a23dc63b8285000e1744647446580061ccc2328c57a5ce3202624c091091d119647b84652909306e37e86d091ef000c39980d925ce3222232c003096a1bf425984af092a031405f88f705020234399805f0d621acc057870110321c342328c2d1836322468692e502d631a407580fb0a0e50fc6244c2d80061ccc02f86b10d663214972816b18ca00ac07580fb1882050c09782d926c5306e001873300be1ac4359846d190e35a4972816b18ce03ac07d8507287e3112232c8f7011a0a0400184b50dfa125402f80af0dfe20ac36984b3095e02fc2328c2d19ea306c6b24465811a000c0b3873300be1ac43598c8519e2356c0b581ad08ca03ac07d8011006e3102616c003096a1bf42578495017e1ccc35886b308da321c6b48cf318434b940b58c6701d60b7499b48f780061ccc47b8c0d25ce31e23bcc0030e661ac435786b31902340c049877891ef52146108291000602fc25784b5096623dc4be88f30dfa0a1460d4c2181a20364a444c1b811e1254001805f015e1c0440c879708da32246868d7b25ca4cec634497d80061ccc35886af0d6632143bc8d0491ef000c39986b10d5e1acc63b877919c523ce00187330d621abc3598c871a0e1de699a816a8dfb05fc0c18c6d25ca3232236c08f28d5001e02f808f0dbe50ca001c00301ae036468f897d000d03de67686e10d621abc6a485d31765001e00180d901a2035c68f8d4d29120c6c0018c210d621acc03989d0800723cc00380030e661ac435780f71aba49146b284a1269503de00384952902000c24f84a51aca521c6b7400ba6ce50a2003c0070c82002c07b80030e661acc14e837d08da09dc37e82d9011633d417a948118d2348c68680f302f24cda37ec20101ed11b607b80031a1202549d3846c801723cc00187790116017c07b80070dfa303469f80af0dfe20ac39f871b185a35340018c2101161ac4359831b11ee056c00580ef043e08fc12182411892306c66c948100ae02e40524c29a6d233f2479c0070c811de60bd8d4c8dfb03dc001846d840233d207bc003000e347a001c0030932127424b8c9326be4b7207ac31b05ba2a3a002c6b10d5e4cca001c0070c82000c39986b3000a0a741be80f529020ba499740f5800e03d437e949e81eb345c259949e800b000c0038c210116017c2368005181a520469f84b5095e12cc6618d5b1a9233846824005800611b439986b10dfa3404001846d000a000c2368629000e3084045805f0d621abc359827b015e1bfc415871b0c8a176c3bc831b162a056c07b80f51626166434285d5102350d43f64779800611b43bc86fd8966526a236c629000e3084045805f0d621abc3598d131a2e05ec92284b328da346ca408cff185251cc58a80af0c122c4c37f86450d0a20ac2ed85d50e361fb40ad883101ee03d44084003800e190423686af293a11b4a4087330d62340421180070116017c62b941b015e1bf437f882910561ba438d88f300060c6c002c20119d9000e0038c210116017c35886b315ea056c001864500f217e40028b1691e7022c02f8007283602bc37f882b0e36085461087330d621acc61488f302b603ac0798d7098af315c23687798d5e50243bc4c57800e344c67f935d19a911b6003864118ae032c39986b3096a11b46619499263511b625784b518ae30340658423000e3084399805f0d621abc3598caf06f20df41bf82d905d20bd4663846d04ee31745ce821b160d11b621180070116017c057870110321e5c3868d5318ba3504236943698bb349c2838c5c998f0fcc6858d0718b60eb498385070e264fe42014caf8846001c045805f195e12bc62b8c0d000e3084045805f1a0633fc683827b1305315e0038641000e12d462b817d28b1315e25a800728b2001c62b8215198e4cb413f8ce6998f315c39980cb0d6634ec1bc837f095e108c003808b00be02bc38088190f2e331c2368d3719e511b6045805f015e1bfc41587a518420eb423693290432314a663c0cb00be346c1d684031a22141c9cc8c5c98af1acc0658d3b017e001c04586af18ae08f40da8d55198e09e49cb4cc78196001c6634d71827631726aac6af019602fc359873306f20dfc62b8239047e017c99480cb198f331c6734d3b895e001c69d8d5519ab001c610808b00be51cc66a8983815e0eb44c14d3b8846001c045805f195f506c3684c5799fe1de61008ce2800f1ccc003828d0ef2125462b941125be1ac42c18d6e98af125424c849d092e520496e4779800e0a34399877918ae05eca4b935898af1de46578c570ef2001c1468c0d184234eca088d4d28ce4d4269dd48d1a46) (ReplayFast.packedGroup 6 0x482218bc0030d5e1acc5ea8bc929222fe20b3c31b0cd6197c182872f11ee15243808d7c827f0204236866b0cbe001c18286b11a06341c6718c5b1a1e0b7407a92c3288d03d668786b10d5e1acc6828c2d15262b3c56d83190a961b0c302860123f90206335865f000e0c14001829101ea32046438bcb18f2019c072808109661cca040cc77189e0b7404086090c061ac43598005190a32342838a8d15861b1418b816681eb001c09f875300da12cc9a382910d6e03d407288be8ea719ac32f83050d62001407a87531a9633b46a48d5118c6141c2a48ac303da2e6a3a9c0050d660c6c3a988f728a623cc6798d5b1ad20b742838a8c91ef1ac4359800b151e2c1c1cd89d1025a3182479c6b70d66514c2a48cfb1ac20b7454685011aea123c244804924211d4e4798753195523ce35886b3151e314c67d82dd18d903d6335865f060a000c35886b317aa2f245f0920701e904fe148866b0cbe0c1400186b717ae340c6838ce318b6019c07282dd027e12cc45fcc49019904fe62d86b1000a341468585070a922b0a003c007027e11b23a9c549196d1cbe18d872f0c0e1b1ca37472fa7be35f2236d42f010104fe003846d027e1d4c655800708da1c6c9a386af0d661cbc3d2cced1a921b842e986070ef303dc0ab8b1e8e5f0c6c35786b31976181c58f8c970ba6329a38dccb727be328a380c60728dd04fe00186b10d5e1acc5ea8be117d62fe418d8607162a481c9a3944917cd001ea4287010006001c3a98bca801f1c6c09c4007896a1c04001800f000e1d4c5fa400f80061d4c5f540078e0211b40039319001e20ac397813f0ea701a409d871b802e4b1209fc4b3267a01a40018bd517ce06b409f82d903de174431d8bf6801f152425984950f4a003c6988d48801f12543d2873f0e36152400747018e0231ca399cc2101991c06a42846d096a328c6558547996e0c6c2a48c5288ff000c5e6446d9932000c90c8bd6810b013c04241f180924be2003c007050209fc6764007991e340a002c4b52909000e39992e7000a001c39986b305320df4174800318fd03ae9f58c31071e0c02003cc3303e2001400187330cd6197c359828f06f20df41c793bf06010016001800518663202002c00701d60014320816b895e5202002c0070d5e1ac4075924508c605aca4d800482d7001c075846d0d5e1ac404b87330d6607c40b5802d08fe1d4c2568d4488db000c39984af292a00b496093c888cb30a463840eb81d6001c32040eb81d652040038c3303e3000c9e441678a8e47f2075c00700061ccc02f86b10d5e1acc05f80c50196125425a84b311ee1bf40b392e502d600ac07580fb047a11b42328d171ab63194620808f028602bc38088190e1a080409781f119e1119600386b3019602fc358873302ce05ac01580c503e61192236d41b1a7e33fa232c007284e506424a800728e6000c25a86fd11ee11b20b3c003096a1bf447b84b3092a31ec6438c89190a09ec23640078006059c399805f0d621abc3598465000e32049e186e1012605ac9d2802d01f630fc0a18779011a0a0c3038d4b248a11fc6a48495095a23dc6a68d510846060456b4779800e1de41458d02800f119439986b70d621abc4798007181a4b9c60d809708fe5194a45400791e6000c39986b10d5e1acc00388bf012e491423f8c85005a05aa45fc00708ca23cc39992e700061ccc6428c1b00da22fa003c8f30e661ac42c3846511e6000c39986b10d5e001c04b847f005a4b0462b40078e66001c973897c98671ccc973400788ca000c37e8c830e664b9c06c83f30e0e000c6488c77190e174c0034c1b800650c24bec003191123ce479897d019602fc00181670e661ac435786b328f612b46448d6502d6181c015823d1a1125f62328d4511e7032c06280bf08ca000c39986b10d66306c4be86fd11e63034a0b8c6f18b923ce0018c1b12fa1bf42328c8311e525f606580bf0006059c399947d268e12b44be86071ab523ce06c8495019602fc399805f0d621abc3598c5d25ca05ac01580eb01f608f44798463248a4e0c6788c651882023416e8143263d23ce24a800302ce017c479808d015e1c0440c870d1866181c6798c6718d23112619c05f18e231346348cfc91e7125406580bf00be01bc4798ce318b6023c16e80af264230ca62ec0d9092a032c05f800302ce017c35886af0d66321464892452726321c2e293f50472023c63a8c01047e02bc01c93450139306e06580c5017e119439986b10d66306c0b5802b03e61d4e35980cb0d5e02fc358873302d600ac11e80fb01d64b94001816718ba12b43a9817f18e2319c614c60718b51d4ea0b80d9092a000c0b3805f0ea630b404680af0e0220643868c2900be174c6388c4d18d30b749be475381b2125406580bf00be001c6b58cf311e6319c3a98c4498bb1acc06586af017e1ac4399816b005608f4a0b842301b21254001805f0dfa510404686d08ea702340d682dd02861d4a616cd0f0ba6338a60dc42301b21254001816700be32441448c2d181a4c649c984ad183530b60018c9102ce31dc62e9393095a30b262ec0031a9d315e6488c2d8d8e3232232c0030e66315c232948498431adc9ba446588ca23dc00187330d621acc05f8495095e12d437e8c2d184232246868d6525ca05ac0478c6901d6141c583835b18b930b600184b50dfa))) (q (ReplayFast.packedGroup 6 0x4d523bdd109228a1cce1008e348e371c6c397cff10e43371c1008ff68e371cbc045817b0e3605ec04582850e4244bc7d1831b035a03cc335c15b0cd60892390c2850e660dfc10087208ef31a942a04753831616123a2d2390b091c860bd808b1c2236cc18d942101e61c840ad47338e0208047088d850636090c5438a2306860cea380c28502f6022c10082a11c2236cc18d80f30e011cbe3978ff105ba3dc2397c08b02f6195c38dd0f121d63e5475c827b063603cc121870182b6088c335cc250e3d195e16e8fa3040236ca304c7d10ef511b635f839c881b44f41008e2683e343f4075c2dd1f590206003866b0cbe020497280ea82b315cc5354081827e001c040815925ea039496d860882b3001c96d81f0827f001c97a847e810304fc3598007051e0e3c1bc80b525ea11fc15b80c125da1ae40b38270800f001c9d4800708fe4f3c033807b016a4b9a019c00317bd001e0038c0d02b2321c2368081190a019424f840d18e631ec6408c7f00062f2c0718c0d18f20a0498c806b01ea01ec63a80170066012412086571802313c069817f001510360ac800700062f2c03580e50e6505660ac8007081a000c5f080e300d61cca32bc06b030e0bbc09c415982b21034320800703e6006460693ad01be024435c81f3036609ac05241f385361bba0acc40d000e303432b93310e020564146806b0e3600640f941598636303498c800317d62fe40ac818b268e2f9c1d6800317f2181c25180e7051a1cbc15b823f04461d143e887a908d1195e20680e7000e01ac00186570e662faa32bc007081a039c03587010cae1cce97693ac8d8b061c066465781021b140018be7275a0eb4040800317ce2fb431d8bf70842019418d828101ce0a3460693190cae1ac433386af0d661cbc15b92cf047e2f442e381ab27e21d0440c8797080a18e425a92070bc22c42397c00307362f7a380c007081a303400186b717ae1c040018c0d17ae1c6e073930c8e0f06cc0f04703816a02e42c347018092013c248440da83e1032370c0e525d91b1624f9474881b328c2068caa8a8f4e14112440d800e30342a38c98810312cca404007800e000c2068bca800f001c04086c519da344c0018be101ea07ec66746c58102328a361c067009a01fa0acc00302b1182699293728c0b025435c86af0d664c0411c4081800e190435c80070d5e020404a82970d6608e411e81b504e6008400c860925f21acc14b86af012a08f40da86048c13000c97c8bda8c0b000c9bd8bd48633031c9cd4081800602045f583191955171606d849b015d119638180ae8103001c040840d843e4eb218cd3ad062f012490a421f8092019c97c40f5809a4852040d47302f6022c0018bd517da2f5c5ed806301b6125c18d81ad015e1bfc415873f043e08fc121824117862f44048805308fe037c05240078d5e1acc00380bb018e05dc0408c81190e31dc0478063050a03d42368c910b8a4fd411c84a318ea300411f803f0016035464440f5853e32cc63b8003179607fc0b38c748103001c04080f500062f8406480c10d6e12241d884490819059e026924c8103001c18c80811ad61b1c6b4818b195502063598007018e1abc05d8167047a08e411f93f50b8a0c6407a808b02ee02020b3c0070cd6197c0b38305063203d418b80b501824eb402486090c79020636180808633504c0034167800e1abc06380b5018202ec359818702ce08f400c807b08fd059e00381950d6e02d4060816725da123a0b3c003240e2fd45eb831b18a503d6045800701924cf4a42870701ea352c67686e11a924ed41d685d302ce318c07983190c0e340c60485c5199e00fc00886d310561e5499d940c863333b406494850dc235242e986af0d661de20b3c187194503d632f80070192521406380bb0cd61abc35980f519e635ac9a98167060a319c16e8a9306360d346838cdf1545059e0c38caa81eb001c06494850cbe19ac18c830502ce062c9d693f5197603d464b82dd0c0a0c6c62d40f58d5e1acc07a831b291d0c5e0018bd706360c5a0b3c319000e0324a4286b702ce529ca204319800e0324a4280c701761abc3598187032a0c64397846528811b0e31e80e500420064304c44f00fd1196232823c8103000c5fc84a317aa018c040446581ca03da18cc00317f205663638bf4800f001c09fd3f5275903de010801900f502060018bd517da2f445e18285007e0354005d3b90139001e35786b3000e002c236817b1986352c6768d030dc24d1c3038d4901ee174c0ac8b1e8017002c64080050df9002e0028cc2800f000c003808108da04fc18c800b17c234b465180e518b1002e358800b1ad61b1c9618d6880170c6c1f9866b0cbe0c1435886af0d66182400586c3162a119430382dd19f91b0e1f986090d62161c361400b8cd6197c18283f309621c6c3618cb900161b1c1cd8d468d871524a2982dd19f5182618d86b10d5e1acc5478a950a92181ca418d7c863304fc040846d0d5e1acc18c87a51a950c6632f8081027e11b43358007060a1acc18d831919e6319c6b5935305ba2a4a18cc13f010211b4335865f000e0c140b3933906360c5c30483190d5e1acc3028cfd0c0e4ecc675839b15d9182618d83170632325c302c2dd18ca31c423285d319350c6605c80c50d6e1abc3598a951526181c67e8d630ba2123c2448d7f0092) (q (ReplayFast.packedGroup 6 0xb642e280df035a09e41008dc71b660c6c0bd80f3044a0a9c3a09323026a15e42c08e5a85f70bec33283028caf001c00782d91fe2442487590f106360a0432b8eb90486088c3a1940511e6309232bd10921d643c4003800f05b2087c700903b1fe2195c7ca818702f60c6c06f828103361c7c1bf8743280a0d8a38ec1830e391b5e04586d680170224005483189424cea415c5db248120a602b923e9043478c8ef48198112518240bc003240d204e21c9236901b1ac4914407980be01e204ec08901390886046822082b7022c0ad440580ca1012234c08f08d1100e032840288130194204440780ca101a0f7c06303dd04d6030813482630184098413380c204ca097c061025d119e0478466844b02341124223811a088a405c0692649200e41088128fdf20843f747c190421f023cfc8210f3d1d9641087648e73208439c471790421c5a3f1c8210fc51f6e41888168e4b20c439246d590321b523d1c829264d1e3641487a28f171e343c547738f1a1dca3afc78d0ebd1d3e3c6874e8e5b1e3439647d98fb61f623e6c7db0f991ee63ed87b88e571f6c39547fb901a1fea3f8c80d0fe11e8640687a08fcb20343f247ff907a1ffa3fac83d0fe91fae41e87ea8eff1dfc40148018efe202a3d8c77f0f611f463e8880090131f4440447f38fa21fca36dc82b0db51b4e41586d28f1f20ac3c746b590721ad2417c8370d69205e41786b4902b20d435a480f90661ad2329c8170ca5201640a86528fff203c32946278ffe189a401c8050c4d200640186268db7200431340118db6004236cc6d900211b5636a80108da71b4c0084c25863605ec1408362984303cc030930a983701ac9b14c09812a499a600c09524c92fe602b924697ef025492845c78cee171a30dc6af0c3507e603581f883eb01ac0fa41f780d607da11ec095047908d604a8234846f025411b4239812a08e25fac09523f508ee04a823a86731acc19c46a78cea1a9a27ac67909e9157e358855e8c3f1abc30f45618d6215822b1c6b10ac51576358855c828301a40a0408380ce020a052c091014904ee034813a8b9719dc2e545c98cee172227dc67909f513de33c84f689e719e427944f98cf213e230ec6af0c391866357861880ff019c03f46a98cea1aa2355c6750d550cfe359833e86771acc19d43378d660cda5f8c09323dd0596049816482c7024c0b14169812605a22b2c6b10ac9103e036840e882301b4208408188c6020237ec17b0df92fb6001936a97d70ee49154be7809a48325f1c04f24212f8603591e897bf000c5fc4bdb80062fd25ebc00317e12f560018bec97a3000c5f54bcd80062f9a5e5c00317c52f260018bda978f000c5eb4bc380062f5256bc00317a12b3e0018bc8952b000c5e3473180062f0a335c0031795069e0018be0827b000c5fb413980d219aa007c1a7001e1cc409e81391fed04f6397813d0ef63fc209ec0690e4204f2546cd9902da3612518ceb912fb05b47924881830e01a49784731834e1cc482785c5830e1712403c5a100611d36406874c8e63003c398875120751dee1008dc68ea308046ec473f868a09aa398c1a70e5f061c9b645c581be067209ccebf0b8a413c03481870271171607c816d1e61003e0d3800f0b8a3f743908069027228c4387472181f21c3e754816d1df1003e0348187001d1716024806925f1069e0d385c522124514835870d83f61bfe07a90c68cd7012496245c58b8a3fdc878912f1f46022c0bd831b01e6018c14281ad05ba089415387410e7e2064415870d0eea04d4a10837f0af2413c8a980e327a9171610f85c50cd607ec85480f5208d19ae3358f7b01ea07ec7c5466b88263f7416e817f035a023413d831b044a1cfc415877528420dfc184905c882701ec0fd80afa42a01347f4407b81c60b740bf81ad011a018c13d8067063603cc11282a70e821cfc40c882b0e1a1cc437f8775026a07bca1081fb06fe0a942bc807b033602bc00d804d0192062c200841321a117160338ff11d7205b481d88811e490ff60bd806305ba1c3a0d3c1a70ef50a9e045866a834f0a9c1fe90f121d638047f88f95011a0c6c0bd80f3034e056c81d854501ae017c046827b01be1c7c39f882b0dfe17140579121092a48722e2c73f10561bfc2e2471f811a02441128223035608fc979909e834f0c6c046827b0e3e201c3a182250446069c0d5823f262a427a32bc0f302f6035c18d808d04f6195c0ad871d224240ec06f85808e3b15e42bd93648caf017c046871d0e3e2064403870d0e861c3c1118143047e40ec9ce8f2487fb195c1fe471b80a204621fec721050a022c0bd83fd063606b4112873f10561dd4a10840d06fe0c22380c17b0116056c38080f31f450ff63d2912e854f1dec1fe865721e243ac7008ff11d7209ec046831b01ae090c111873f10561d4481d82a706fe067a153c27b054d171602f827b0b8a44721fec72f0ef61c6c045817b07fa43c48758eb904f60c6c12182230e7e20ac3ba942111e70dfc0cf903a87fb05ec0458063050a23cc70c912f1f463afc18d81ad01e6034401a82250e821cfc40c882b0daa1cc437f801103de02bc1d383fd092a453447bc06d082523ce142806302f6022c2a287a5063606b4112873f10561bfc3ba942104020a946d980af1bb21e5c24a88bfa43a396a3d2c2011c211e5e142857b0af2) (ReplayFast.packedGroup 6 0x9fc0d6831b044a1d0499183fd0e865014376800f015e07f44058c4503e2488464cc2051f823eb47468035062601e43528fbd08723eea622cc45189231660c38c58988b3a340b68edc9017202c50d90c6901709fc0d6831b044a1d0499183fd1016311450d9026988b061c50d8c592175202e50d8f8a815f088c00780af101631146e34c9789364032622cfdd26f23ff2405c80b188a3202647d349093a4c4a640ce271bb20e3c3ba4c7b99024c4a63acc7b056d311663a8c45191d324e2cd925a991f02646474c45a6f2492c6224c7598ea087c647c7010e1d32360bc8f7a98eb31d409c8ec1242a005c9744c7583120a3c9bc8fad04fe06b4031817918ea3b02640c2b7269231ee11f822098eb019c04680912686033411f8495270d02be00780af101703940738dd8815f088c007880b2006371c7ee83171d2e02bc7b8922318df0e6c7fe40af85ba05fc057924b1dcd02be13f81ad01da04bc385934904420914057480b8446003c6378c71013209fc0d6870f1bb241ac18d82250e824c8c1fe880b1ef531c604c827f035a05b46388e35151a0c6c11287410e864c8ca0283fd03e248846d94c7198e2492c7a44c7184fe06b418d82250e821d0c991940507fa31c4911839b03e23cfa638d24b1db931be007822304fe06b4046806318de31c46448c751c6a361418d8091044a1d049a4932326260ff424a8db300d203340ca8e5b0936396263ac27f035a10346408ec698e331bc111827f035a02340318c711c6a361418d817b012208943a0934926464c4c1fe84951b661b1603486c498e3088c13f81ad011a018c0078067062e3b1c18d817b044a1d049a4932326260ff424a8e8d030e488c066885f07320cea637c223001e0a4463a8c711c6a361418d8c7b04ce31ba638c29104fe06b40318c8d18e23b22646c2ab268532260bd906a99031c3c18d880b044a3a343a08c7fa6460ff263dd3431bb131d6007920f05520e6c76093431c4d31c60468ec71d9a0c6c0bd849d0a8d088e0078c71044531ce2ca85b898e340ec636c0e718d1088e7f8910921d60c6c1408a311c0231b475c80d1001e05b481d8f2501ce31c463982b7047e22041114c73801e40ec1cd90fc98e3039c884805f018e31c40f8819a98e344240bd828101165014638846491034bfc37c881883e30dfc1cd8c2505b222040f84c718522449424e911c98df0cec30e89d698db40ec5188e01001e43f487580e11fe20e6c88e80d918da1dd48844c6d9436427c0d5808b05020c6c0bd82252692038402f9313223a126c2c0912098d30e4c3ba4c6781b24472631c2670d8128c67f88c63146240ea632c37b058a48f2518d24b1461318e206800e86d30da40664c5d832e3172630c3a908051b8631a80cc881b019c370400f801e44f4007840d22610bce17c82f30ce5317614e921e989f12c4208483d8b36187a206c00f081a3ff23cbc3b10ef712c4205400f801e1e5c3bd90f1209e3fdc75f93791c3205b47988d191a3607f410290b1189e4552419c2bd06391e962b584f48ef720cc00787a51fba4de43bd47a59066003c206904726f21e92419cff1106643aa3cbc00f107a1e5c8274c5b85a24aa43c1838098af4bbc0f746d9a46a1b6241ec21f107a1e948754c5383124dba620c2690d8130869b0882c907b20f410f8201081a371a5f4c6750d8120f64198ff0881b20cc00781fb0402080c610840d195632a46ec902720ba4214026883d0e1d1036101820103f631049258bd117d237b42068e5d189f015c41e4c4d876223da620cc4118933b04622c16d1e7d31069bc8a8c984308046108797062e103261fc56b0d8130ce2598c318762102a616c7ff0ea930a602692129843087c6ec497d853a0dea419c833207523ce2e183f0917f064c9b6483d90522fe408c85bf01fe19cc17686a1061d20e617583089067003c4198eb90486034c41c8e01041a43f489183911d7200d451893f71f2a0c2418982d90d4a447c0a38c210e161bd404e4839a49625f241bc6b5106b1e2c1c143b7876e0ed43394833a1fa003c3cbc39101be1dd60c4819a8caf0b44181c2df00f71d843aa400f800e003c32b830300f63fdc8978ebf209e45140d6816d1e620a0418d82d902f608943a1940506c60dfc925840d1c3207f485883130ea31a4402b8bf927e51c06025921280f701ec38090468e1b20bc3ec858a8e0301ec7ee8657000e003c16c81ad04f20c0c3808203040207ec3a1940500f6376482e906b184a0dfc3879085204e012c41483130bee35e2380c2210ea2090c74b407b8cae01ec0fd8201215203d470846ff81f204ea209c44b082101ee32b8303000e003c16c807b082607ec1008fe901ea371a209c1ad04f21d443a1940503f6080420986ff1c69104e10081fb184a0dfc9118ded24862a3203dc6570606001c00782d900f6400c7b884130ef501ee0d682790ea21d0c9a492bd280a080403d870d1c6901ee10081fb011a09e4031831b02f630941529313092a01ec6d987010a8a1e5c45f407b81ea01ec7c54751844a088418d82431d8d0c0e32b8007001e087c181904f05b245147fb80df0b8a05ec897831b050206b41128743280a30943a092bd26463e8c38080f3026a15e42c091528607087c32b83030f491cce20a85408607195c10f8007001e0c0c3a8471f844a4d243ba43038e66))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0074199832604ea077c5a3100d02be13f81ad00c602bc07780b502ee065c147808d0a8e41749e2838f0ee903be05780ef03321bfc646828f04fe06b4031808d0a8e41749e2838f194d0666077940b015e09fc0d68c8d033206b413f808d00c64f1497f8225062a0a3c82e838f06f1066624a8c8d051e3dec079905d071e0de42c3831503e102be0778c8907fa02bc0ca857b20d502be07783fd191206b4031829f20d60664057856d035a09fc18d82250e8650143a0932321023dec24c80f3028e0b741538135184a1a1c2638509070e1e2c3e143fd8dfe0ff22bdc1ad00c6151c05743fd991209fc0d68063011a41ac18d80af07fa1c7c07982dd054e1c7484143fd835a41ac6448063015e06b413f831b092a3dec07982a70a8a161a0f8c545054d03be03181ad04fe03bc82e81f1107207c4644906b015e0ff40ca8547a102126c84143fd892a07c403483fd02da4204754849d01220384843829101990ff624a81f100d23d6c2a3849d1ebe5004148802518261c82077d05d071e07c4644906b063602bc1fe81950a8e03bc153857b2105151e3a88f5a87fb0dfc034831b015e089424a8743280a309416c8141004a005c39080e1019a0aa405241f19ef6050c77c40eb8272003c0758c6f0b8a039c0638189030e062c8018f712022325c13f81ad00c602340bf8c7a81d7003c0548139044603ac0738c6903e2039c13f81ad00c602342e280c702ee061c0c5854723420ff48d14775a5fe31d22a3c27f035a018c18d80af044a1d04991937f0e3e03cc16e8135054e07bc2bc82050c62475431d91d283e309fc0d6839b03e24572075c0e718d20c5c624831722ba039c0758a1b0a8d1716073819a81d706b413f831b044a1d0ca02817b06fe0d8c2e280ea8ea3126c7ae4547835a018c0bd80af0a8e066c0c3818b0e3f3eec24d8fbe8a8f050c0fe8f108447088c6ec800f19163f7410f870e8447003c073813904fe06b403185472496371c72c822303360e4c71a81f186361c7c0f84547801e0c5c713800f062e3ff40078317043e31221fec49b18f5088e0bb8189031638d41118e5a862f0e6c0cf4139827240ea140c3bd077619ca09cca311c02319c87e911d1462380400780a91fe2017c09c8f250736039c3ba839b01ce44241408751213d0a060bd81ab015e126c0cd818b2241088e24d80ae8273039c0a190fd18b23e52057c08d05020c6c2a340a9815e02a409c8e1101b244d209cc0a9208e02a405783171d7a035489a40a9815e04e406c900d015e04e400780a901b231fc84040a9815e04e406c9081015e04e406c80a9019e088c1fe800e951b0e6436043fd835a468418d82250e824c8c1fe8fbb18b245fa09cc0af001e04e46e3840d1d2e03548064139815e033c0078139151a322c6404a8d988a2a346388c7f20b9326675480d5210131fe0c48393019e066a638d3790e1d3116067821f19011be640187c90a9904e600781390df2322c6ec46f98272003c11180af0df2492c71346f98152033c6458c5918fd04e611180af0152033c00781390e1e10346ec413998e2311437c8ec10272389a37cc1ad0df231fa622c1ad18b231fc18b8ec7188a3a3263fc1ad1c6a36cc622c31b07fa4f2c11246f99d824d0c11f82210e82457463f8fac815f003c05786f9188a44c2629c28f01ce0e4c15b4c45871e411c5fcc0e70ee91be60579131015e088c37c800f03fa42a46298c45208e0e6c1898bf906121a441824c53a152286c75e8ff502da3cba622d0471017039c62c473d889a01fa37cc0af001e38441facff519163cbc206816d1d7902be111800f035a09fc05783f5051e1be439e81fd040a3fa48098ffd071e3f7474b803501ce0adc11f8c450442517403c473d8df20a3c0fe8fe91ffa0e3c96746f98df205dc39e905d01ce0e4c0d0473d8df205dc147838f0e7a3234175837a8e7b0e3c37c817903fa1cf40bb828f01ce0adc11f936f035a09fc11087410dda326239ec80b071e0a3c9678f8b18a6409a37cc27f035a018c39e82050df2460c64d80e720b9326e147808d19364f1497f8221047e0adc1c9905c993718ec8bf849d23091be637c80b519360e3c147808d278a329e97f8225062a0de264dc0e7210a420424e863b210d1be61c7828f011a0adc11f822126924bfc98986f910323b2c31d8ec9093a3b32647c0e126211cf614781fd0e7a0e3c405ca1b21751cf6070827f035a02340318205259e0adc86b823f0c76088486a8c8f21b10fd6057822304fe06b4007880b2006326c1fa8ca70dd21cf41ae8224994f3a5c01a81fd00f23fa41028c4520250fd6057880b001e088c64d83f51fb9311680684150872108c217900f201640141d8805b0b860fc4275848e88cb00ac08c43f5a0063ff4102901303fa3fa474b803504fe0234031846507ea01e437487a30c76403424e901488cb0e6c3a843f59ffa039c74b80351dce311420a827f035a023403182dd01da04bc38592350da611941d383f5092a102c8054ca3872a1b0264dc1fd14363fa2622cc591ee1202e0578223001e202c07080e720d609fc0d6831b044a1d0499181fd07fa326a405c0af044607f4007880b188a431c8ae8ec720d60e6c0b68f490ea30c4c3a88308988b003c11180af03fa202c13f81ad063608943a0932307fa311464dc70f1ef6490c8134c458446) (q (ReplayFast.packedGroup 6 0x39c6b2c18b0199358e8b6842f230d358625984109abb0a2c30c82368bbf177c919483b9076206a6adc5970b71355e9ec854e9aab0c243554d53887210bc7db4d5180ae04726a7c28f056d35369e684bc9a971f644174d49812a0a540664d4780c252826a2c5c303c134fe0d5824527d10abe15783451a7702841374d23894e17342024d11831a04040a04cb98c1a0d2410a8336993749b43c24c9986ca0b1419b4c9786b247b48f986cc98d347c43644c438b2a16d25fbc4c10a1e13724ccc4fd09b9264e3f587de92a713044a949898ae625fe9d8896f8b1a1f6442249538a1e4ec426e87b7108124de34885f30d51048607d81628237048400b811a8aa7325c2a989531a461cb43ee896f0ae6143c2c648fd8f9e1cb46574553811602242a9850d12de15cc2c681710e731c943ea4553905e15ac2a987391311235e1ef84fa8aa7154c621899907ca17dc27988ad8cda496a39cc6250c4222b44c98c990d5e1ce243ec29506f51f2e26584f28e970a5c5fb473998862fa44cc45538e72042c49b808b011e02242a98c9b12a6159c4bf8cf11a121f3a2a9c74b1886266433a8553115a32643e545538e9624dc688895309e6154c33188d713111f2e3e5895309e619a436047cb926e310c4cc867510fa25fc35886c08aa713cc2a987cb0e9a34ea46bcc43133217cc353474b8e72042c62189990cea0f143a588ad11ae254c27883e9131232e43608c6906861dbc68988fc9973310c4cc86af0cbe264c35386210b2e31142ed85b319671f8c3fc4c99993231a246bc74b115a24dc64d8c43133219d443e897f0d6232cc360487d8116023c43e87428e9724dc39c83c50e96254c46b8cbb19711d2e1e2810b07d21d2c4c44d3b8c4a30723a5c625011202340e982530e9649b43f182d50c9e16e260ec089011a304a39ccd45126e1ce44a98d3f1966148c64d8c43133219d40448c1d126e1ce44a98d3f1966148c64d8d3a9a8b24dc39c89531936148c69f8cb31a8a0f244c48d471886266433a842d0be635dc3604d47822e3d826a2c9370e72254c69f8cb30a46326c62189990cea355c3604d3f926e1ce44a98d11115930762418c1d0d8134ee62189990cea023c6b386c09a23310c4cc8089011a235c40a874d04a6071468889890be6346e35386610b8d34460468089102a1d346094d058be6320246bcc43133218943118989132617cc2cd86a724b6171c34883c5038a25bc46b92570f7633ce15d875f05a132ce0458089196631a265dc7b9105d21f6621899910fa32ec3e44c9b8116023c6798743193533ce64d87c90f6e148c62189990986136c43ec3c5079226242f9925b0cc21a9a39cc56b199e25fc27a84bf0aa625bc3e487cd0d0e15e439c87c1108a33cc28586cd0cc6310c4cc86a70bb6048c3388663188626641a4887d025a235c18281e700ee08440e885f3131133ce28f887c99bf15c42c64ccf8ace132c27a4c43988620746674c439a3626243fb8c43132618846224c438f8e022c0478c430ad233ca621c76d0fb6346c4c48625115a31a435787c719be023c688897f1a0a34ec4a986c1022e310a69dc7db1a362624357876d0c4a22b463492b49a23022c04787431a2115562bc85549a6f132c27c4321869a0c82698c6af0d81349e2fa925a9a37333c40e87c719be346c4a987251a47022c0448cae9a37022c047855319e225fc2b38d1a9a3f132c68dc3e909f1333e33e8ccf0d3534662b985190b19183e40a87fb0c1d1d263fa87489a2f0fa42e44d13a4da4ef2688d2b512a5343e32882d29a1b08bc19e4d0b8ada157a684c72d02e534163108d049a0f166c30c4d0588f2264a681c349067133fe2b484790ab9337e6678cde99eb0f9492d4cdf8cfa337c34b881d0e4a33d266fccdf19fd34062cf803099ff176c33e869b103647c467ec6c919f718a431e4cf58216022c044817299e725fc678c5710aa1154e045808f097e132c2a9897e99db022c0478ce78e86338e2618ce18f921edc26e4cdf8ae625ba66cc67d0d3533562cf859d0061333e28c896e998f132c2ae4c69811602341a18c688f570aac3d54cc386861b0265dc7b71973495c4b74cb78eae0e0a659c7710e5632be08b817299571d3c1294ca98ff62052653c3490705326e2b4897e99331dc464bc72b101532361918c8ba6c21c8a644c22f0c3532062cd85c698ff022c0468c7b905a0af49b0832298eb236c34b4c71845e0cda637c2b10c8131a647e8c67857a0c8a62cc53724e931260da8236988b023c0468750982707341294a3191b61a6a41cc7750e4d2046392880b811602240b8480789821a6c3e1c81d0f6a045c26e4775903e1a6a3a8c5970c1d1d0e26185528e830a5419993aa8e43024406f80cc8e3f005c0ed471d8d7e122237ac5690ac515ee1d884450815151e40885d6881b015c0f043fd8dea1e521fac67703c10c5e18b914f0866451a18bc41d084e452a153c18d0202058a112c0e50447013c90541f18ce648b4018859d03c504e60bf82dd025d03ae0c28162815f0354020809c8153058c96c81070ab9003e00780a9015e43ac823913107ea38441cd80eb040a44e49fd83131f421a940a3913681d70fd47088f2f0286202c7d040af815202bc03980af001e03ac057800f062e389c10f917f01aa3b02075cdd9081a3262057c0eb1fba03ac11181390152) (ReplayFast.packedGroup 6 0x4c7f1c02103c13f763de87d29fab17cc0f04fc188ae020a7dfd213003207e27dec23d046e3eee1628fb786860ce27d6c18d02753e8e1d4841908051d1e024874688a7013c2294fa18036008c014802f23d613da7cfc49708ce0f343c887a69f2b12cc2054f3fa0aa08048214809819202e40d147a988d218cc40487a89dbb037c0524ecf8032046209ac17f02691d1e06e807e844308843a388010c653afe1f780570b913aee40a87fb0c153a463fa87549d1704ec1824c99868232626e3c10f022e27ea6bbc11710cd32ee40e87e10b65308635983410d81261e0258d7892eb14dc3b449678c9e0b52478c5970b65234e324864b1e7d23360c48d48918719f434b474b8b3620f43a58618916f11e424843e78ae215321ebc3d707ce00c2452c34f0705224687490fd0c0e441a42dc0350015003e754800e83bf203c93682d0801f003c0ef8909117a224474888db1db9215e2978a30900b170c24641df801e224445e885b002a009c46988050d5223fc2f988fb03be07340f6909a900b02fc05e888f06ae15f447888ff0ae6241431c862b23250d5e04b809506ad026e0888f48801f026c00788b710ae3b3405e80bb012e024400a8095004e024c2478569130e055c402899f107a26440ef837d03f2073474588c289170d646e34355839a16ea007c00f06aa216c2458ee31149122e007835510b6122c452c0bf0176024c4b3857f12e9122e42d848a801f025c049856d001e15a42b0400f86aa216c452896711a6025c0498095001e152405d80b101263b3a452c967114a0254049821902ae3fca1aac85b017e02f405d8093119a15fc1be857320020d548b0497b825a3ec24bac1572001234e05e88d1804e07e2466c85b1dc6122e44786a90d5615a404b8091119a114424548cd812e024401480150be60fc424848c98bf21aa2447c0bf0176025c04986630b0a159242bc88f11a6215c4688ee3119220bc3dc88cd022e2fda4b5cd4b0b19251665d8bf6914717e429d485782ae223c46988cd23fe4fba402c2c30c463082250c8050f72136a04dc8571146026c46988c9105a3b8c93d88d102ae4fbc466409b9146215c42d8ecd013618943ed881d094247b428c894489433b3442d88571146026c31287db103a1ad43b982c31dc60d6418f815723da14644b343578cc2187a1aac1571d7d026e34180970122021c04a809312f620bc3ed87d9103a480c34d8519013625d441e896a81370b0c10c8dc71fe63e7c75d913106ae0d5404d8d77092e12842c7497b812e024404a862312f620f44ad856b07d212424bdc0bf0176024c4a78ee312f6160c0ab85712001228e42b885b11453dbe31486ca9147149445187b909ae02440128015022e047c26e86490d3639e4127881c914f0f8492d48a3904a20bc8f688d290af3b3444788a3111e216c7668ee3114e024c42b81571ede04b44524ecf833a3f5a451c8570586009400a80950126228c08e811305a61d543b08ecf11493e2e1698f858ebe209c34d4f7b8122005404a80271ee307841384f6b812202541374f5f8b6a3d763f2875a9d530d147544f5b8576043c1694f1185760b4a76ed1ed0a3223c2748c097012a188c3128905107a23ea745ce8b048a3b747f34e8b9d163a3c16e8e909a13342435a4eeda45e4eba763c6770d81216e42d830e9d3f207495493ae984308646104dc38b2e16d2475c0951d8e23ac0b68eec91d7024404a8e9e9187429c7c282dd212d21d626184dc90b702f401381f91d9a23ac4618875021e216a43acee3002a02c490980bb021e217c43a81571eb6370c788819d1d953d6e0498f6d03da21fa788c2dd03fa4e326e1c0931b7e0b746e183911b793b3e1618ece9dc7025c04985671e21230e4618025002a046405e802703f202c49098ecd0176067477148c391d6009400a8119117a216c15e82d30eba1c643958f5b02de053c0ab807711a2230c29b8cce9eb71434667816f02ae2342475ced511d622f442d88c9057a0b4c3ae87b91e92233276ac10f022e21aa475ced5004a005408c8ecd012a024c43588eb05860b4c3aa8761128a3b3e347812d1d9e0b82771ceeb1b123b4416e82011de60e3c7774ed59daa0aec169875d0f722fdc4784ed5804a005408c80bd004e07e47668f5b1eba0b0c04a809305a61d547af8ecf025a0b744b381571dc53b3e76a831b1d9d3d7e161876126c20c7c0ab89670d1e4a1a7aec2c3012621d416981570eaa3b3c771936105ba0c7a7adc097012615a42b184bf05860b4c3ae87b917ee137429388709e93130428a84dc9e7f1374798c2d31e5f1d7c3dd4f118996158a77cc015004e076a76ecfe305ba3daa766c0bb004a0502765c0931fa5308661083229d9320543f285b29d8f02540498fd49d831fec3064ebf86b2234275ec015004e0782654cca90c193aa60488095273d1b96372882691a7025c04a86230c4a234c46e4e97857a4a2a746c5710a9d302e01a807918162062469c83d11a5396e03d82e09c331afc1d24e1182da3ab26f6c29303761bba127d2a90fb6093c16b4dd98c4618ac9634dc78c4608644169361063936668f385190ade36163e38d7f8faa16326bec08d04ee4f126bdc1b30ddd101e2e984069aef03cc6a34d75841a44126b9c0d701b242ca6b8d0730b1241d26b7c18f0666058a6b5c6850d9535a60c480cc9acf))) (q (ReplayFast.packedGroup 6 0x214c352839100da01ac034806700ba212c460905b206a374c7bb849905ba0364094812d20ae25f483382870dbe101a429c0c1000a02cc42981a31c7601ac43b893512fe050c694853712164014277893305ae4aa43c18387053e083479f4d2992fe214c49a81430182001405981a3003e004c08e900492ff24d406080050166068c03580691f0208147ba493590ee030400280b310a6068c71d80671bc201b46eb806b1b9e174400f8013126a14dc4a8811d0226401243bc00510a60e4406080b3034601dc433c06d00ce37842108dd690b3072c31181de90a70e4442990d51fa9214e71d850d00da019c431853708ba21b443383c50982136c285c7b51afd001671d850d00da019c285897f0d4a0c1c42c82bb000a218c29b845d10da219c1e284c109b61eec3af83e110ee0744168400592fe142c1838e3b0d4a0e4433a8067003e004c7ea86450c7a0e5469482b1000a214c36081cb0ad604746bb8d8b08763c624bfc50b1c7601b4009802112fe14dc4318ff50be63ff443b81e103a242e24bfc50b12fe435443d906b00d6403488143558c4a0d526cac34505620e924bfd0b30a160e442fc806d0046004c43188d5884610bc2f983f122cd231e8988e22914701b44518423085e3d32451c06d00ce365c20b8d948a17228c0348e3b0a161a9403588c705f60d242868391018a030429b858511aa25fc4964d878fb2163246ad06b00ce108c71648c79c76142c35283911146231c46a8423085e01b40348fab22ce050c2778f3c91ab38ec45185370a161a94460892d025a03040598069033a3dda463ce3b0a161a9403580671bf238ec45185370a16235446088c71259235671d850b0d4a01b403390d7118e23541fd8e24918f04b471d86a500d2019c6d648a38a16228c71d4849884610bc8b3450b9c760e44036806b00d2019c00f80131f0638f429b845d078a142c08e88c71b0e382410688491f39382603580691c123e441cd8f749c1301ac0a1900507363c726c3c06b00ce007c009811d021e3632463cf831c7638f429b806d00ce0e4422e83c50a16231c7048203003e004c08e806d00ce361c0878d8f1b2e0e3c2e88d9305ba23526c3c01f002604740348067021e361a704c06900ce21246dd48c780d2081410088491f520e6c7c04849803e004c08e806d00ce231c4248f5902863952463c06b00ce3cb40a18e089093126400f8013023a019c02e90d7025a04ac0938849118e235408981eb03d20ffc6d080d900e301c497d450b9c761434354867b21aa41ac840850b201b17448c8450b91aa25444b684c1025a142a7c1c691060e1aa271ec3911f063fd4033900d084201ac2118e091c7a07b41fd88ca9c7b01a40338dbb00d6382446a82dd0c8a0e3c71e500d80da01ac03380771bfe39540ff82031bd634a470b4fd580da019c7ea91cd0876394a7fac39100ce43548358fd5884610847354fc5884645e27c1c8c100d2019c813806b1fea3e4c7ce8da9041a082c7c88d291f0538ee036806900ce3f1489e8fd5253a38ec22f886311824354496812d1f9138ee89e8e3b10c617cc80a4e3b9faa4a747e285f7202a38ec80650159faa45147e2806b0026008486381e12176436480a90a0a17707f4100902b073642d27eacfd51f8a0c2485d4fd5a28a3f1434886a7018202cc0d18013004243640fe8fd5205545167e2806721aa399289ecfc5072244e686a913780da019c7328423238d44d6036842320f5316e15d8c5aa26317cc1f8512f8a023e0a7e2c06d00ce3f142fc845ea24701b403580671bfe448684e820721dd447e0fd81fd1c3944767ae82d0a2130d2418250f18402052478350eb9b5605146c750d980d640fa1c8d0d5072140561cd820721e5403603580130042078443b81d121413f167e2851b0a6224b27e2c8630a2e21b21c8d00d23ae01a41c88fc49f631e3c1e64e3ba02a21621c8c06d072214048e14ddf80da01a40338e651b7214047294391a01a3ec486c90eb0722030405980670346377a1c8c067060e232c71d83911bbd43ae8068fb121b243ac18390d6a1d743ac06080b300d2068c7bf50eba01a030405981a310da051c84650d980d201ac03391291c0e3e6c0a3886c9f63019c86a8e2d201a4354034806d00d646348bc8fb12206109c280892d24ea1a4486bc96d03da232a86ac0c501821612863c0c5018201a485990bb028e16147d850bb818a03042c2918ca167031406080670b0a38b2806c0c50182161480650b180d242a40338dd2a1533bc40a18f76a14f007c009811ca1271ac4944500da1261a94842900ca1274214831508780ce377a71dc06900ce36e416e8e3aa10b0304059819ca10738b47d881431e894206035806900ce007c0098e071f36050c08e8f2aa0eb41d48e685cf239d41d62e885d323b931a663487d2a0d701b48bc505d8d221aa282ac34f252e413e1c090478f16211a81dc5d11b19409e096892ca02b07b443d501380da01ac2148205222937961018de4a023373c1018dd0a01f08141069032a01b01ac033900ba082377c10290929aef043c6bb500580d6019c801cf011dd608146c44f379e6e363c1028f1ca0033cbc9de450b8a1649c426d4d298026008469483089ffb21ec43183fb10d93fde10081fd21553fd60f68934926707140e885cb12653fce03680671c4a3fa60fe90b89fcf) (q (ReplayFast.packedGroup 6 0x19c0a18dda92a31de447988a3027204a47bc8415204e050c4a884eb18461b040338f531bb5308e0338c2308fd254603580671f5225442e88e0292a3044c4a84fa980ce398a7cec38f0c893b7e76f80049ef304e420a8ffc90cf1b248f9869a8ef304e4211841511e6228c842877910cd3d8e953869c9a97352c2c84ea783b617226bed3e925fe35f2704c41d084610a4036806b201a40f48458f7503fa40a2652c005110d23ce09c8ca50846109c20e91b300d6449c84081290216105406280c11c12141c8eb857f199e23cc0fe90da9c1304a4652814310d932960948ca5027205147d44d458fb21e22652c067210a3772451c8a3021e04a2472d0852161228e03388a300d236b409c8edf1146019c09c88e51c51228e09c8429084601b40358f9d21fe462c0fe8f75217922060c08507026104e603688a30272220442491749103228c0368139110245ec21d9174986f30840b1488180da04e4451806b21f6004c01081fd1a8a42e209cc8a30272220461b8ca51eea3d8a652c88100da01ac652911b04024542652c43b202530de451806d18c6228c20a806d0ef230da631cc63085e10d48e24c63a35210ec8d64c37986e10e421991a8986f46ac21791c091030e6c0d24139914604a4036905b1fea413409c806d194a019c5e68c63090e41bc2179078827301b475380691ef203b403590390216382406180c10166007c71e8163062a30dc834817f050a0b7409c871103fa1824812836306fe0adc11f82571102411261bc01f0182058c18a80c3016601b41c78d6f208a30dc440c06b00da40e40d6827f01a222049f44ff5914601b4035820120713d962b4848e9ec7419c03691231eab07f48574f53872e0692799d25b1b6b19b427c4db18c4628c2451c06700da42146eb48539a52392c20b8e62825304a442988d51145366e03480671b62105c6da4d29884234a2451c0671146366a40bc56d018a030403480670046007c3588acf292a4b04283881712c504a6799842f025201b446a8f529e9b092c04e4f338252214c03688d51e993b6e411869c825301dc0948853083a3b6c76fc50710d93b6e03488d51db5368e6c685d31b45214e7aa801f00264b244298067152a04a47fa84a5218e10548138f5500d601a489884291ec63b7c79381811eca3a042438c6304023cca631c0c30166328c63182b69ecb019c54a8415204e00d406891351e6644dc651806b1e4e030c059805d056e18ec11f8f65050e002a89bc4eb244944d603582011e4d44c60338d9a90a73fd48638f55082a019c21184211b42214c1f4922490a73d540118013082a0fc427590c71fea019c2118a95018202cc6c4885303453fd60368ff5210a3bda7facff51ea943663af82d6a18f3d548638ff51e81431e86380671eaa108c7fa8d90a18f3d540368ff51e7942ee85d8e250866459a85dc4270832388a7b0c6810d353d669568698984703140618023292a308c0034f5591aa01b47ac8f611eaa10e47a94f61884e108c7b04f5980da019c7ac8d96a167108c8c350a7887245d2840c06d00ce41ac4159081083e398a835c42720d5420603680671056399a835c423085247622ddc62503a60b5c7ae85baa0cf0a7c1009122907720ec9ee50278046004c33c867707e102060408bd09f0b3e149de5015a0be108c82d500da0de108c8384ff589de429a7f9c64b05a53f9e40e92a91e2106c60d88439087647220d8d1c1087a47120d7c1b1035e1ffa7d4c50110d93d666ce841f1b3504a60338129000a3ea446a87331b393d3e3ad873b042134a620d8e4492ff165c31085b490f7221c959887a881b1b041ca8312825304a46948427083a3d647a7897f00d600848d98fdb0b8610327edd0db03fa449a694c0051a5225fc7ed4fd5883a46da7accf4f082a01b47ac8fd5087a10d47f3908520f53f9e002806d288642148374fdb80da47027eac415000a34a403680050a8247227acc415000a107421484271eb215048dd4f59884e001420a8f4f288610a44bf91d89e9f25fc7a78f5908523d8a7d5d2a905ad3d667a7806d00d63c8c1028f589e9f25fc7a7806d1ea53d3e4bf841d1e9e3eac1f48fd51fce3c4a7eac06b03fa3c9a7d5c415083a3d3c0358f2711e607f47894fa9800a34a27ced1751f0310748b548f38046004c4794f758b863f9a71ecfdb02da3a9a4bfc0c1016606744bf4e3b8ca2192c284497f92fe10e420a80050a8244d2704c06d00d23de40a18ef69b7b121c6314d838cfa1b226acc4790c3125fe002897f1a5314bc28b897692ff01b447280670252394249acd5908cd24ce1d6846691cb105400288e50a72107c89c490ba4ba1a72472c41f018a030409491370afe333c46ac01f00260462463c81d11834aa4168487783a24eba431d3b70d39214e33c86c1018202cc033801f002630841cb8345014a058c425cd890723360c0b68dbc825310542a08005818202cc03383911c76001442986a50252105442581a310c6108c20b8e2309de42c47fe48638d4a01b403590fb0be63f9c7f9484b882a01b403380230026212c46a8e249097105403380230026108c20b88c68dbf2124712412990a617e44318e3b10a61a7c3528005018202cc0358069003e004c0d190b1021604a417d8301023a0d24162853711ca242c203c759277904a642985f90182001405981a31c76) (ReplayFast.packedGroup 6 0x2e44928cd9916f9448633d802d0036047c8909250a57719ec14f802d0036047c95d8b9716722e3c2f592bd870e1d5c34c52bba242502431e51218c76045c40b9121180639c477b8eff1e063bcc77480d5008e0194252828900154ad65a88b4b0ae2045c0e88f16a4a3205c08b8c0302de3ba478085af24a125eea49802d0036047c1d983c1077e085423186750ce61a44a04863d0bf21a7c3508fc1226232349158b85157625ec4fd5131a77644c477e52ad9672323459a4fc1902e32d261ecc3d1f8228044fb8d9913f1358e6b18e2aa50f205c77e4ce7822e32346738b46a50715044108fc1196a277293cd257292549c693d87d2a4cf49b43e4526596a22ce45a58b2d022e15c41e48f50a4af006c0f052518e4e1c8c40f927b0e862ec440b869aa49b2cd447e8b4692f715e44bd524ba4f21a6247ec8fd19e1491e32a86c0a4870ac491f9241856235c291fc4af0c8148de29284e0a467319c94693aea45732345be52298c820964360521f87f61752908c5f30b8d48362cc862b0c21482e2b9858ca4130d3458e52078f8214222ffd1f10ffe20bc2ff86c8a40706d42e451fb8792495a8f9c5f90c8925ce4b9856917f7157c32d85690d622fea8f7c0c3006147a62d884dea3bf15a42af865b0d62330a8eec5230a1e2da28eac3e30925474e59c8b9717020e0c3408519239f1dd43c24fa99f522e928d1c51323453f9e7f391eca39b1eec3af8f10a3973ea45d551a38576045c95691ec996f32dc8f651a187da464e0ec85c8a30b17d41f0845c9e8f3ce47a386c71e89460e40f93dca2c3193c169515da4da0b4a8aac1850199454e0e282d6a29f1f6c40e93dca29b045c1694c1983a231e25fdc6c104b2306242dcbfb185e018c42d4f798ba23de28a5c5250a1e2eaa8a3c5230a4a2dd28a2c5230a4a2de289ecb8f172e07442f5902ea273045c16b5137822e44d62708f2f05ad24ae094892a9807045c0b7928309c125ce4b98c951942300a898d131191a2df428b8b5aa2632d7c28b8b80a243045c8905123852e18fa890c591218f1ce40b750a9822e309a149c1bb052608f26a3c1171de132d608b8efc9943006400b823d018e058a64ac0b7016a08f4015816298a303ec08f4c4b8a4614942878b6a988f148c28789ea980711c4854856912e61ac460182591ae130f67da8a01183f14644fb4c1988e235c260ac1850341300e04b86c1047e300c608c28b1ae1300e14a82a7047a008401581bb019a047c0bb8185184e300c01e8cad196a32846288c9501aa126c0308c07850a002a4b9d0a90ad211c423a86b1012e08fc1a18161066608ac3608973210a00c45e0c49300b60acc13949738026047c036806b00d2019c02e86770cea2f044b9885b022e257c4a5813917ff19f43108a3090b7312c6238c3d185e2f1424d80d503060a1442d497392ae25cc08b857318952f066088bc117f6305460c8c1f17fe301c0c1814301b212940768507050a351a854c47120794216113815f019940f612d8d70a01f18ac8e54d6f9962162465a4295852a35bc0c7801f019932363108c8c9ffb343c26e4fbf903e1c9a646c5970c1d2bb65768117057a32340b94d09822e34227d6cb571f3f19f45184f7591b61a726b8d4090c81205e28688170b1235c426c8efe902f41c426c8efa8f53205c36044a389461ea264bc689192d110e2ee84429e9b038c0414f3f87563e7a6cdd00f1e7d30263378c089ab700fc7a64d29851a3efa648c4291a5122de2b488b68aab131c2aa483180ca20c20dec1bd1ff9321e24b8f74990b06446cd495181c2254263cc6211ab531de0808fac92fb0d3c94b4819832e25f2406c0d11031000e001880c981b022c35786b1011e321c9228c85011a31e46068c7726ba40f46484bf58d621acc0b4802d0d5e4b640649493031e001a40bc0c100ce01b45e686b1018a205c2c38bda91430a4c5fa4253a10a022404689591142094c4a650859142074c4a65081876613e2835c55f0ce248f2834c08b011a319a833c4b5208b0a5c066503d8ba6154a655c6b50e5a05c2622ccab0ff9094e1298749188940e616282fc839b17840e686251885409e14681f6a02700ac00b81e098130ce419f8343181140360fb829b28bd3ff617381f49feb06cc0fa4fe18ce20c027e3c4b5032e160a708ce111fc13f068548e2a9f6b42a46e9482b8846318a0d8c1b11055204e0d88e631026399a0d8d06b03613ea608b89529f2f132c2af4121832204827c6c0d5093a002a7bcc67d25761b227bac3ab08cd3d561be837b068248f2600c1bb18013d4e89082011ea93b7e0718fc09c13011c21685af079d366e256855b0b0532ee2d084770c31308e287851916751c16117826a82b7198432c86670cda4adc5fe413581e615cc2b881350e0a056a4a8c25b11e7015405248a38856010424c83a90a363e8c3ca878f0a4e0f3243dd23b0335214e0728fc08ef3020c6bc80b90036102a221c67f0b2a32ec34c41398a4a14644a14129a10a01a4033812902723694034806b084610a42218fc71f2e3dd40fe8f8c888701a46cd841d08463ed2094c8f30272110c0948143082a214a399c56b09f1110e22188f3114604e439980670ef1214e76f85408ef31a94429444391e6228c4a886a502521de48428c230bb60f142868e0908861e84411887a9c1304e48428e089847)))) (q (q (ReplayFast.packedGroup 6 0x118c01e8555191a1bf43f38b0102ae319c3b887cd19e11f9e01e855508c6085464686fd08c6085464681171766130c23187e719c22c723f3c21508c62be42ed85f916322bdc2cc86850c56301c90646fd842a118c5c28b11022e2eb49068d130ff1155601e821508c61bf43f38b0302ae319c3b887cd0aa91f9e01e86fd042a1f9c58f4c11869a4f7493b8832963f118c08b8bb309862c8c58d8c11103a4f742ee8b1e98234aa43da87db23d244e23f3c21508c62be426181170fce2ece0ab874324fe319a3f3c7e716352be612c863c8fcf176c2fc8b1f15f207442ca83c90b6e137c3dc87e68dfb085458a8b89175e045c37e8bb727ae17745d946fd857a0b4c3aa936110660d241a6835916962b441a282b1060e0e7212cc4af052e40e201ec03d0196304201ed03f0bea19dc1499245047e08f400c802b005e07040da811f2926172405c80c9095e1204241807f0c82096415886c106f22a545ea8bdf267a320c0d387310dfa00f47c6503fa07e08f4065949307820ecc92d50558516448a81fc1c1036a171a81cc23d005e524a2aac5551701403e8c188409ffb045c7d44c2d857630b47884ff386a2002a7ded28f0d953eb60c6810102c93ea634d8f51903a4aa43da8ffc9e8f194426e4f39a3ce49f45fb4839907205ba772c7591e213b5e40e86989d5b311c5db4ce190b6130c2928ce099cf1f6c407881d24da3fcc34c4ce38a46338c42d4c47a3fe216a603c7f90f6e1fbc26f84dd083217524a9c6a51ba51f0e93682d68f031d541684777825a4a02317c5710ae62dea2c5c527188d13561a48fb6808f25cc922821508c6490c02380b90192125423784af10261aec24284810c8218f40d0829f04ae176c26a81350b9217d4337815b0a72162c3178c4b1dae14642978b588c5f424481f907320f63ab4844908d0c5e018c06a84170aee1b422c5c78106923edc0b280fb06264eec7a34135826a162c64687c30eee2e423e1cc8d0eee301c5d8458b991a2cd45a98b470a4a1f0c9ee41358b16254c09a4c279f5620724a9c953180f130c1f387cf18071e2c1c34953976e1dde3bb93dc8f87130c3e1458b96ae2ce42c58b4a90b7130c1f3458b89860f9c33e924a89ab095c14f80c901720684257822b044e491410a84630bf217cc2d28ded12a6300c64684d516b62e145c6885b2455135610a8c8d19ce143434f86a509aa40e46139055098615c41f38c070f921f1c34387b70f821f5426d8509082e162a673cc270a46301c2b991c723ae105c8dc4c0797322e842b88c06984f2d945b88573180f18ac84a4c03a55a1acc6039265058a1a447ab867292a704d429d895289ab1acc197837b0ce60c0408184d492a747748398c0307922ebc5d18bb90ae2254a601cb7303a240aa42dc571102f0fec83e4813895e11bc06480b9018a190412d8493053e1acc1a18be92486085423181a1184e216c7638816836306c44094817878a205c6468c032581308e9288b8498070b346018fb706923ea433e8525239e0e02601c1511806143c2928ba4919b130c7728742902f4ab416688171f6e233461185251689205e1a48816919b0544673485b8342096c24986b306863b1c1e28257053e1acc1a18be910b644f446682cd1e723edc1a483810f061ed48e58117246d3ce60a8914b180523365ab852516a2045c0e8913490b70b3400b825b0d660d0c5f4823f0bb6089446686c11bda3edc62893bb10b53b9693e84da984f096c24992430456085404b8463006205941f680590d660d0c5f486c10c7a19742ed8fb706921e046468dc7184d3b5e5b08b95201e2e0a4a9c3fb238d23361a487818f02474a40bd2ad022e32344a98b3e8f03472c41d8571197d05de2b8883a826b2e245c7857103a240b2023c97324861acc10a809708c6524c011802d00360efc1e083b3023e4aec6b8829f04b60acc12b87ab0b923ce435d8f51008e0d241978371119a19cc185867b026a205c6468d471f5904d677283810f0a1e0440f91f10d961b34314863d0bb61a649e9404782ee524c016801b023e0ecc1158227248a0854231823f1f7a07e41858135033e205c64680471f5904d611582271f7a07e40bb949307660c54922823f1dca45340c381351dad453602392c29ea3524c1d983c104ae172401180970f560acc12d829f005a006c08f83bf0d6608542318f51065e0dc44668673281218f42fc869f22623f0464692ad1576371c9335131a7764a1c8984f51a92600b400d811f076608ac1139245042a118c7db8fbd05723d448a692b5191a4ab47d6cb851f5a2aea95ac22b044e07e40bb823f033e011a933cf1119360e1a82acacd173215cc82a4c07991a2d1c5508b3f022e3c4493391e6808f045c7798ee91dea39c477f8efb1dee3bac02380d5093601946035265991a2d1c08b85711dfd4536932914d157e3eb45c4514d870e1e14936914c9f5b15c482a4f518bf2484c22e4f39a9260ecc12d8492902f4ab440b8117191a2a847f38b529dcb2ce45ab8b511696149408b85711f5a3c5c2d88f509daf2afc1a791d2826b4ad408b8f451dae3b9479c834f02694b1606d86d0a5872afc5c7834f03a2408295dc973292600b41d983c1077e490c359924508c608fc0a88335066605940bb818d030a35c412d82570b9225ec890c5c9042a124c35d86732576448464692c1970a) (q (ReplayFast.packedGroup 6 0x72c16b4245858a118c7fe82418c461ad4396880f24da045c16b82d30c9e183c10a8245048232bc902815106920cfa7feca810d22045c7fe926d0f6e0b4c32884dd0a1a148c93a8a569ffb1e143eb8387053e47cc5368a570a22482a7f1c5e91ee93f0633a8c209f7f49ac3204fa98c52182a7b8c3c50fb620745188f6327ba10c45af4f638cfa1f6c40e8a3127ba14342ed84589dcb18a43204ebb83a63a9e15d82d09d33436435a4e95992a2a0a749c8150ff63252737c5f30c7934ee3598a4b150233ce1a08be8995712fc0a8855e9943074c16b4c23805e006c6114c3d819602e461e4c958b3218ac3054c658cb61b02628ccf30d69311614f864498830d04162836506711d466228750987b0adc91f4c2387820ecc7534bc18a322e024abc5251297234c7d448c7869e3b921c2c72d0f160d0c19e833702a20d240b8838501320a7c13747c3878216923d4c11711a6499a308c4d302c2157a285c1d1188506360e887c2826b026413940ad9a1e137a055c5730a162fda053c57312d500f622c804f08bd00061a18001014e252c46387a9090a12041378271053e07140ec80ad069200f4064894d12ae064ca49802d0782047c92d85db0be617d41858be7250602ac62d818d158100f60008343014e252c46387a909021214137827103b202b40eb82ab056619dc01186b3012e118c308803d034211bc31e80310be617d42df82cd17ce0cf45f88c51020219cc1bd82ed026906368f08f62815b118c19b833b0cde0b1416691ff18a2496c0b285f30bea0634185853917ce02b23d4c7a9118d00f604b84af053a00f2463c001014e252c1a188c7090a09bc13882ab20262f045fd80c9031e524c929925697f705946324bc1866e0cec16591cf03c12bb61a78ab892af06140c4833a929b0b141b88336918f231c1a18001129a063c4ab494d8686253419b48c7868600044638957a47a253632e8cc2918f1acc1a18be90002029c4a5846302a2473c0b282cd066e0d2446391d312ae253441b8621184525365c58b91170615c44a6495796662cd459d85710c424d324a6c68712ad231e231800100562bb45e0894d053e07841388099118d2f060f08271013249343108d0895db472c4bdc52512b319f47fe49578c424d3a463c171118e0e124a6d01304d5252e1a186b3056209ac137923f090a3104a49865d005a0cf4409c337031e0592053c569014e1ea633b8cc2866b1eac19a81d704d5029e00083430ad241ac0af816102a21acc5f4847108ea029c3d4881291fb17ac42748138686025c409894d11fa252c04c8621195525361a180970f5600f419a826b04de06dc0e28099066e0d2414e86430bb6213c59a838302e2231e39287829027255c5cb8b8f0f5609bc04c81710bd6204a3d4c0010ad20d0c83580a7118e004c62887a891fb004c0108f708f53069485487a891d3074442748c7812e00042388569068641ac0af816108ea1eac19a826b036e184419b484f8b2e1884426d2310b69204e7df93dc8ffb0aec46346118f564f6c01e43358f5600c4051826e814f15a423883430d66025c91d82b1055e196c32e826b04de157c19b80a302be0d9c7f180cc808f165c3108eba807b1eac69d80cc8003011c000803c808f029c2b486b1008e00042318677066a022c04482152452154c31485990c221ff4396877320d232bc4744335811602244ac8903195e0a566459068814f011c000856908e249045fd8463042a025c64a8ca118a2305414a8335129a323448e80a711f10cd6045808912b22bb448180a7822e0d347794009811602244c088fd12b10006000884d239e31444278333066a0024231924323fe204c24080a7019212bc0b286410c7a040412b85f30bea172403f8ded0cc20c1418581358a7202b661e80ab8a723f02053c8130902213400494930782172412b8d70801302ac000c84d248a011c40980a700120004056808b011212142408e951d323a4c20b84bd0f5e1e441e6811b022e39ba055c84d239e314492191ff066a011c10a846310261aec24080ab005a041ca4984af0c8218f414f82570bb604d435984630bf249a4339869f1f8244c44a6cc8d129902ae4098485248621348ff91cf06660cd4011822b0d66011c055808b012e08fc0b28031019206345e0825712f60f041df8481090a4914231912097830324115834324f209ca409c84d1026524c1d9903d0925213e05a91e8909b0d0c35985691d8e477c0b0856908e211d41158343008e085404b8463109a00c484280a3178121364268c8d109d499e613869aa4cb15ac33c8cc38d66330a840c0970062046484052518a5e14cc4f7524b81920dea91bc517175548ae12f8492a3ff06140d091e982ca02e40169492a3bb15cc5cc51cf802e006c0b280c9292546e600d83b322991dd633e8774a3070d145f4514d89f2452e07d8118a27b15ac1ef909101f613e289cc6b1224715ac33c8cc2a12b04a449e4cb7869e32da49cc129127142462b583df023213e2839c161045615ac842803101420fac249503f82ae319a81cc18f06f135166a283869a27042c169497385760b52011c02312e5320e28c8b7c8ea318843a84c078a1e2e925d9c31319912c7e344834f0d952be6016801b023925ce06294928fcf0f04a49404792e6011c01e46fd8b3219fca1a8ed68aab4a34419403d842a) (ReplayFast.packedGroup 6 0x7c423180012152188c7cf882d0fea325467150a994ca29842b882bf107e1f1c8f38a5ea10b18a49c54f39a4be230a789c2c5067d3c3e2318f0e98b70d3c62d4f0f8c42011c407881f0c524ae2786c6211d5b19f4407881f0bd61a62671c51916fd338664a92eb057d311e31287da975f00047984a798226137253bc59f2405255e3f1878484ab165c12a43a780b60fc215fc62b0d0a1b2208fc113129500260f8846314ee00040048c23292612bc737863d0bea045c4ab8bb719c62de2004c00114ee07c40048463022e047c64182bf074e18940e9880f105a49b493d82d50576216c56843a788c629e215fcbaf08c63ce45d1411f822e118c08f8ce1150a1894756411f988e2ef2004ca7708c607c40048001187a524c017802d0036078c08f8c3d29260ecc1d38117248a118c74a90850c4a074c4078f131e1e3c3478b926d0f6e126c03283cb05aa194416082bf09ba1b4c27e87951f45421608b8a7994f23ce45384e95a2622d42670d1cf19c229e2650c5f90d59311e6708bae94ef045c0f88463000229dc4bd8c471846524c257863d1cde17d46508623105a1fd464a8bb519c62dda650ca7b19c62972623c4631942311c02381d30c520ddc4274c4788c63284311882d0fea203c9368117188e320c8424ca1822e118c9218463191a085464c8621105a1fd4407926d215129de00081f11e6225ec00081f1022e118c8b08621008e203c41686290c5649b43fa8ca108c63a5494a8a5919c629da8b0c463188e490c311880f105a49b43fa8c95249a18a48b0860aa49b4a545d68ce316e1490e53a8f3914d9311e5408bb10c46311a920c1d3109d48a63118a4aa3ff25149e051ed984617cc7d4d493095e18f25fdc16517f53cc66118c3d29252fee5fd833a9def176c6214d2981ca34a271ecf3109c1320e1628c9906ca1a441838c0105f9300e2b986c897ff072c7534b5f9c7a3bda47ec8fd0eb524ae3f5881a921f0b5c44fc75d0f722fda42bc68d1859090615d868d0ffd085e2cc862b243d07c61208569042e19dc6108097000218440f8847508c6215c2f9889f1672291448786231a021ad440a81c50ebe1fec737862905a2193c305489f88ea025c44f85f3125634040e28645053e0e1c3c192a91d4e477c55f489f88c6227c04b84750be624ac68081c50c461ad440a875f18061fec168829f0c9e3ea431f489f812e11d42f9889f1a020714322829f070e1e0c9548ea723be289a42bc569042e19dc6108241012e000430881f116be2cec59c8a45164a19f4311885696bf15a410b8241012e000430881f117fe2d7c5598b9696bf00042b480970c2207c45ff867d19062d7c297869b104a1f642c685731701320e3118c830c8a0a7c835cc030d6934062e585c707da34026d8c3492549320e33e85db25c52ffe5348a510cfa14bc34d88250fb216342b98a5e978319f442b4a29848a1fa24aec5db0c8909560e885b4842f09042b4800108c6085c33a8c2104aa2ce459a8a29148923f63f281cc84ab09545338b8f0e9318944ae425584a6188c40a87e50ff632545c681d304a918b6622838684a7298c023862b14c9085e23180010482085c2b48471012e118c31682530e922ffc5cb47499782320c0e988fc84a7094c2b48471012e118c3a48bff9722257c59d81d3191a011c1a0884f042a18a46d8906a8c5b298c5338a690c5a2ffa8f4cf5d05ad085e10b91e917822e5a8f4c2170c5a2ace311895d848a1ad2316ca690547146452f42179566085c129cb8f172e18947cf42179566188c129882f102a1f643f28f9f172225740e98c8d008e16344278c79042e18b46a585770d8e10b436882a324092ace5318a6717fe29a2514c62103a620543f28254928b4afc32245ffa80e19120f8c5690d6607c2122c78b27a109060008569048a19dc61080970d6618440f8897b0482118c2ff8a290ad219dc6108463022e477c4a28ab3168632ae8e68bf69567188c41788150f721fec5fb8c95168125165528a9d0c462512514cb570c4620543fd8c9516a917fe08b86b3000215a404b861103e219dc6108a4d149e291c8ef84c10d0e15cc5fb8a230f661ee415d85fe848325ec12281170d6600042b480970c2207c423188c7145247a42f98cab0a1a148c35386650d2209045594cab8ad2045c4638cab0156477c56451e9989632ac0558baa9453045c8f48a290a46143c5294a29822e02ac8ef8a28a3d3297429180ab14e532ae31186b5105e1cb43dc816f195613728efc5f30d22474e29d86a683e30f842fa849324b64d0c337918500da19dc1f085f50926496c2e5866d0cc2014c0f851cb81ce483c15b4db18bb6057c935863e99e7074c3fec7fd23d91d2633e8db084ab165c3108c790b6a0f142ed84930c7a191404c8629053e182c3a48254848b0004122897b022e15a48e591d3239e1acc5428cf31499474e3598bbd19e62d428e5c1172262472c8e7c1d30c4a3a628e5c11703a20b5c3ae87b917ee29c2898ca7f2243072c9e890d999360b5a69dcf3101350916000811708c625ec1228d3b0c42203c40a926d0ff63284854c1171e22188464a8a2e9a77091408b856908c634ec311880f102a49b43fd90859e22325456a4d3b945a231c69d4245848a188481ec80f24da045c0e882d69d2b188474a4245822e15a41228d3b0c463ff6407860fa4da))) (q (ReplayFast.packedGroup 6 0x562926c97d24874a3c75352418ae215cc5014c3d8ae230f291bc5970c19370e0e88ea71eba370a88ed11d1b853b0640a85971d8148a61c1920799360b4a901c2d723f34aa438a51f583da175a8f6c1131fc54776322816708b946e6028811ca2c3496c02d81daa27344e45ac851b13d145768fa869aa29b040ca014cfd907e33f289ed27b0a9d44e628b853113ed425629d86ac99fb1a1c2b98cfca1030f5c92d507d85d20cda745ce8b0ac521f691e887d067141ce3428b669a77044c69d504f817216127f9c7db107e1b227f1c2bb25153dc6296811e9d1b130c7464f638d0619fc55e4f5f8a462ad2798c2bb0d060b7a787c2a107013a5668983369897312c69f8a010a362e0a749c13b05f53a2e25685849bb3481c3eb4d9986720cec04a8d129a97024c04a833a9a7f14cc28c852f13d5344e16582cd0061343e14582369a0719f47c54ce180c24caa65ccd0f0a9d32562cc862b197235aa641c50d09f51f0e25f86510f8530f62b98b3c965b1a0428e8a3092d3198c27186a692cf413c365493986ca0b1474548f183960b42458c5791b051f0e68984f88f7f48b40ed471b8f060e1a055c50f015518469a1845c8b67043c16b4253a5521efa0f8c7c10f91070e17a833e831b4f748fc881d0c9e2302023c64b2239008e613869c8003000401181c30002159c265855f008e07c45e085670996157c33c8cc302a2094c2d98625031a043c4d8418d82de063439345b39d2a043c50b4253905e1cac0b78253105e1cac0b7896b021e15cc504432b8e5a1ad2193c5fb0c89070e02380011782132c2b3855f190624e423884750c22025c19581c3090616cc1e285670996157c0a883270bbf177c91b8b788bbf14642978b68888718942214327864e2ef45428b79177e18940e985de864f0c9c33e8f9f0d36207441387250f1605c41c3824d116233822d9c15f06861eac839826e87830744753432b8996159c1f484f90e36124a193cb51149a2cb43128fe2808f00040238022837f15c48ee4023804619e42b581bf292600bc016801b077e42020dfcc21198630f2023c0010ace011c265855f0cf225d45e08cc303e206fc310862314ae2fac53e8a6d0ae60fec0cf907c8387000426585670782157a0dfc001008e159c40a87fb101e1f8c3ed883f0996157c0f8847102be18440df86610d22070c2cb8967078a16cc2ed85fe838719e435986c1065a0cac66191b9012e25a41e083eb0062077480681c2837f19e435986c106560c9c5e084630ce61f0c0df8019229a0f142ff85db11e23a2c64a8b4f17422b54628c34f276117fe2ff863c9833043c4634969800a15cc4b449678ace132c1e0cc51229907c62b384cb0be60fa42e581f1229904569368966808f000408a83c124ca2f0423180470c5230642669493019602e415b86409833118c02386290c42203c3f18d03078a3062681c56b09f2124c647864087830004932800117820f0408a84631e622ec45408623105a49ec8f38ba498f301dc0a743c180020f045e0c6790ad630821e0cf0f022a000433c856b19860f02454c66f066d0f06000924508c63cc41e0862314ea366453643c187820f7c7b143c1905e1f345e08b6d23ce2d9208ac0010cf2159c6108114866b042c78841158002132c2b3855f190611c423a83c1022a184404b88a9212a0cd2454c56707d2132c27c810b09e614342af815102de1cb43ee86b50b1a188c2b98a72866b057c1a19073066920e6518880f0c9645721e0c0010996159c2af811507d213e408584f30a1a054433e8838822b00041e084630ace132c2af8151062a1884407882f008e32343f1872b050605c40b7810b022a13d427c850d078a352c63c80d503a634fc9f0809c878300041e088a91502188c26585670abe0544417872b02de042c27a8ba50a1a029a454c3c10002132c2b3855f190622a46818e930ace132c40787e31bb213cc1e288f118f217a40e98a429d272cac407881f0a5e4acc5a74d038c4248a2454c8a90996159c2af81511a06042c27a8dd98a1a3e7a681c82f0e5605ba454c4cb0ace157c0a886210c4622a452b852f19c319f434d881d104a209c39287d90f1605bc0b8858d0b220e0c08a849b0aee03547f94c8387be44f4628c4f9175f01442494b939ebe0b5a53bc2c506de0cda129c50d04a50f0689c800084a7042c66741f18ace132c004c05b00ae13e2000c1f10012094c1e0800114ee47b45cb4a7783e20f040008c23292612bc06582530012299c5c98677175e308491f863d09020a7c2ed8a771932072c9f281ed157d2ebe0f88baf07812d762b887c9108233c495781511a050f06004825303e22e3c628800114ce074c31283c119062d721e0cc3d29260efc1e091cf16b931460048253171e00045cb81f114ce18940e992450cfa203c93687e305a2193c7b885b896bb314455f425383e2338400091ed000200240f88b5d08c6458431e85db2406188c1294b5d8002338400481f1187a524c1df83c1239e118c5ae8629008e2cd45c68abb14c60d3c6ec4b5da52a118c129862324063a4c5c685ed16b9480e7498b8d248229928e7c6750d660b14348867294ef29dc11b5161895e524c01686390682031c1b3829702ca0cea898c6230fb509563108254a1534a9c34c4ce183e2002423190a917162e542b8800119c2188c53450a98012) (q (ReplayFast.packedGroup 6 0x232a7dcc61b042a319a7d3c4630c313e6e035806922520b747e44f7987be1502039c76d132d0086010813900e636e2703c5690abd37ce0ab93ee9b7319ec92e869a8273146409c4c69822e3c4209cc129125a198c09c4c378a3214cc4364997857a0c7a4c6c5331acd258e1ef84f8827314343b4813892bf0b0c16f493d89821422428c5d31ef100860108851276e0314060858512be25dc947806d00d624f489491c712c620fc3da809b110d258e33d86c90ba6265a49ec0210a7a21460028073a1aa100432a86630ad201ca200c5730ae2258a1ffc12900e1049e2b9886c8043008400290d50ae61954331857112c6159c039cc370abd01c62b9892c80430314060806b00d225dc01080711f2616149d940718042221c6dc897710a20314060806d00ce0174093812b132e16149db81e903d638b40389178804304a449e897710a20314060806d00ce017400980211b7201cc2fa8997131a07840e883ff03d207ac4438585276e049c09590d100e237ca1ffc0c5018201b4035909d0a0e16148514073818a0304035806700e616149db912d1c0e0e6c820407392ee19ec06280c100da221c28d89970b0a4edc83a862918d101c61ff840100e601c26dcc0c5018201b4035806900ce265c2c293b71f3636e47dc85d30ba208047e78fcd0c763e9a9dcc3e51a4d4ede2b98976986f030400f8c36a76b15cc46553b380da01ac87d850722054eb615e87fea75737e42e98e248fef18843f087f718864ea691b81c5042a09aa9d3c2b10c894e96158863ea73f1ed492a4c71868631c26dacdb50b914e6e644822f11514a3e09c850f12bd182e310860aa46f188491b4d5b8ad64a3a12cc61504b11c161a1870481a7034c6ad47cb8ace1f2a878c1fd21e14e66217803b00f14e5e026929a849b0934127871aa727045c9de52b1a5624e4693793bc9f170af46b3c10f1f150a461488d66a40f481c99342a984e609c4154823ca70f15c494b53858122025c24853838126025c2b1537f97d612229bec2ed0ce54dee15e834d0eb14de6331866502110f762ce83dd24b547be05e91eea6e719f495d4fb3869a26d27afcfb31ebd4dbe37782faa6d7167c0eb85c6a41f02dc9075369a1ee07f4710536784e209cc155823c8e1b15cc386487d831221f263dc21918f53ef61a68fbd275d3a4631b828b0c81183610c931b1d2218320f2cbc903ca1cc29b1c3e90925073e0e793aea6bf0f7426684f8a6bb192c36653598d8e42da9aac093012a48f2992c34d264944ce899913f04863b0a99bc097266d4d4e2c18c8526a3065c19c534d8626463a9a5c34f069a28829a3c34d063d4d162c28560a2c3032c8b0428b85160a4430d4e9380563a4a99dc04f1af14b262cd85c725924ce602d925aa5af031c96b531da62a353a8b0c0b9056d07960f2931d04862f1a0dbc66f036e458238fc02b0e3d4cde1d980309efb3df477e533581da04c2999c2b104e54cc60a18ddca65f525400341998602066417e532d8ae215cc5cf4fb38a5e3eca3acc75905a14aee34392baa6570a64377532981c24c32993c34d07054c967878c9b275d4c8e2cd8d070c3e06d4983532188ea122297fc571153d405680a8dd29f672aa42928ab49e973ecc7a552eda5da4bfa98fc34d15114ae62b98b0ea507072c9414e159c2a4ae298dc1cb275d4c6659d834d1609040e18081030ce54c5605b80b506f14c369638640a617108421d8e24a60f187c31b8234a593166c30f93890b8d387e1638e1ea58f02dc9c850f594a24b1a70ad2c91c29387e16480309c0f387c87a820d1c0d387e10182051c3d4c06292853313d1457633e915c90cf19f443352ff95de0d6455352fda20242fc0fe8e2aa593081c0fd8df88a2b4b2428a52f99c5e45068a0820122094bce36592f30d914bd62b68368a5e72c7c1a68571151d44e61a6942a9ebf3d7c5604fb39f66050c71c458b8b1644e270ad0ed1fee3852978c05902394bbe571835915354bb61a7834d152d1d963b2884081fb03f407f8672a5d7044c05552e985920bf2807d00f21da081470a4555a75e0d342aa52e79d3e4f72921d243163d49660f69258a5cb1a4c33952df87f645e2749c3131d25403e101820d1bf10da68078d8286cf0d9c1b445158a2a2cea964d2c90a264b2429689de9727074c5c952c9966214844ee52c7a592149c9634515968a14544f352dd8a5214d44fb52dba5b6294c29a89a8a5b7147429089a485470a8c289852d1351294652885290a26294a528ca5f0a3a2942964cb831402147c5b052c793ea144450552c394d229cc28a89b2a5832c9c54c812d13b500f622f803d24254afe0e9818ca5771a145d4460b8b2e182a95ccde72136080485552b5851e0dea959c3090d5144f689e882ca55b411c3654d578d0e15e42638d570d914a9e2cc860ca54b14642998a04808f011c2da528f87be1222946c3d909f14a1e328854e8b7318942dc4edb9db616d23bad3b10eea21022dcc1d3101e1f8c93682d705a2042c32785b909f14a0e03b8de6a50318943108a84a4ff15c4509527d81b612f276dc7e51db535f613b8d7ca4f318943108a669efb37740a18f7ca4ef1a1c26385791aae1b32933c96f0d99497e29b86a69b0b146c6c291e6a4a719242a74f478a4e044c407928b0f6e3d1a7d2c1431f4916e61e285b898d331a42c641598ae2) (ReplayFast.packedGroup 6 0x39342ed85d10bc202f405d8027132223ec7c18379123e0d343778dfa83c7238c72680bd002a02540138093058a0cf40f188af0ba2178445581cb0dde378a457c015004e025404982c5067a078c64c80bd0162262c45781d30dde0adc6f28de291c7393405d8025002a009c45e85d111b221fc0a081e1120a04b40ff8da6917b02f401381f9017e02ec04a80931bee36fc49a863918ae19bc7aa8dfb279a0cfc18d88e3069e22f249ac0bd004e07e404b8e01012a36cc70585cd0c3a2652482c5d112e123763308665017a009c0fc80bb012a024c7aa833f126a315c48288dc98af025c04a861e920b265448285d106b237ea49acecd017a009c0fc80bf012a17f431c893518ae36cc2e888d906b223fa6d9cdf70c0e382a62bce0d0c0e38fa49ac0bd004e07e404b8e351b66380462b82dd11b120c61d6849f0a9224d441853cd801e4f2604a809327914f2e04a809306860cea9e4c3410675395e72b85cf1bfd393605e8015004e1bbc6ff81ff03c237aa707d399012a383c04b8e4d1cae181c4ca4f4f9e9e0b5246bc53711ad4f1650d8644a78717ac0e88c27984e4f729e0cbeb091d0b3e017802d059d4efe2a087ca9b6b15ac1f48db49b8718846e153b7805a134437a89390ab90a3e1a1825b051e48f40c780cca76b143465383df1a7d4ece1a193a904563a529d4c03102c236629ccc095012e20f28c9c3ef23254e362cf81d71a2d4d461a692ada55a4c9a99ac2c1021a0b4a0adcded02b6186a039c34d00e64c9a961c56d19fd4afe33c92ab822e26ea6afc4231abd193e460864f0b6d48762ad921c9a3b036406b8d1c826703b4099528f893212f27d8cfb10dd549ce0e88b90a4bb1a0c9558ea6a4a7193c1685229845e326286bc10f21ad35be0508272995b35bc65651f582fe4cd28dfc0d92731469e000855ca28f451c5c85141a28e2d6a892c1d31431444e08b8b94a2170a4431e50d78cf2435608b89f6a1630af410c8322a10f0744973489f8ad6227a83ac68d23e9411e47690270c7d15660c2846a877f0efc2ac9492a0830bf41808193020604ea802c6f5024215726f7cdef084e43327ecc1572719011e0e880469faf13ac29d4fcf81c606727e6c56b07d213ca148c4b505213f261ac86830dcb17944af86e527b93e6e0c8935092bf07b44af4f978cfa189495f4f858cf21ac42b386c09b0715c46c14f7f8d7e09ba779c1d1147d3b8699783b3000d3a8e92a84c124e50c761ac82c3063928b65168ea29d4b03ec07f855e9bbf456c2e890f69b732bac1ac8aa29aef0a5c11e4d038ae247c493d92530d91329e2b584fa994b411c4524c5798ae444c2e6912498af17442e791be986f3f640b68ea4945b05b47eb48d183a2072c51647bf809a1efa098c8d1019903ce079813081fb03f408c49778a8a05924b6c38b0d8119ae5fa866a92c700d403c494385860c7a49cc19102c524b60ca936c9197012c08e43b989560ee447b46d985c6232c03086d8922b11e437a48ed853607da0c6c10b27ad011e0c68647008d23962b7858c8dc71b8c7b048d5892e12f203dc07b1d4d1dd628c877491970b7c171817f02610a8e15192c2913f1abc5f448878ad6124a436c7f1108510063148c6e871b165c3f287fb275216d2142c345284508e602d9336838301bc807914080d301a46cc8101006106be2e985cf22f506961d685cd094504e695b81f4825f127c1d68402825308e411a81c10c31049e1c686c0818b166c30d407380e61e0a061c5671f2d03069548f5a8167227c9de40718ada1632036c519004349747b0401380da004c010850d1ec201ae41287d924150086009806d0a1a0084038810b016619f4060806b003e33647c2881d11da4aa449c8f11119502ce286806b00d224546818cd9034a0ae441383050f16329a038c06d00260314060858500e20304059812f10d901c6094892d0d2a100429e84cb0ace258a009c06d00e225dc00280c307fe007c00985370239030e038886d00e225dc002806d024e044c0618942824f01c44bb806d00d6049c09c90d71e3d04e6038806d12ee1a9409c41a591960aec48a8fcd245104e606080b3033a4012093c0c101662394352830703464012038c8d500e2031406085850166049c9db812f833a01a48438eff02863dfa093c5730009030e29b83fe80e3221c093800480db235406280c10b0a01b4035806900e219f40618cd9103647c409c85732762377c8e391291f923b847cd82850a0a2144076817f028604bc0d78c568273030c46a80c1016601a4033886d033a3df2061cc3700e301c406185730a363292061c129004224b493a897680e3235406280c10b0a00840388977025249d4496407180da01a42b980051bbe3f247708143110d0176937816e804301c406180c100421a441bd80050802017428681a511aa333c0938d770a363f34779407180ba04e402e807112ed249e823932680e3146c443405d8042017406280c10b0a001405981a30626418a02ec02100ba249c06180c100da01ac2b989770d220dec9da896d069e04a40388db922be467c88586a10ba2469a6dcc021018202cc00f80130a6e1a8c08e81a32162049a493c927000a15cc48a405d8042017448a85731b7101766dc867b0d36209c3c58387104a1f642c880db00ba0e0c13d818309362074392880b02521b427e6c915069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195432e86750cb60acc15582b1062621fc45588af0212317c01c80cd031e0bfc69581f9257e0b746744039915621ac1588675062619dc8098cc91a72036401c888f0416350a457c67505620c4c64e818705620acc0cd48ab90d60ac433a831310fe0acc0a18c5f24423272447c6770cea17ea01cc86b0072125420a88859a9a01e243fc675062630e243cc87921ad21ae00b82b3056221aa43cc6770cea19e4287851924e521c625988f690d7484c41c485fa7ce12f241cc67506262f72418c6bb0cee19e402d848f07660fc2006c00d08051dfe3bf90c3220a07f4717477f8efe08140ff8de68eff426c1058df88e1f0cf40c783368ddb403c97c46579f6626da303cd9b20223782301c1b703b917a62f49019040a37322f4c20b03fe373a092cf37024a36841008f2c824b04941018d8c8b0f0d3c98f4583898e14221c5c28b0c6e18fa002c63d0c6a001435386630afa16140c88914800b0014930857c80531a1c83940159a8a1632002c63d0c6a25143228005002a0e2c0c880cd01c23214014438b8afa3f5c1c54197832e1612043c423082e392a014cf650b05005600a80292732021c1f843ff871e19121c8c0e501090e3e0728082871711e42b1835792d214ea19dc019005e0fc2002c3ff0009098e260851309b9092604b809501260cec19f86bf0ce2158a0f1c117251502c67088efc8017002c04b8263016208746ad88790bd22192058c10f0016098c00a80250232078c1ab88eb016202441c588391ce209241c7877f0df620349098d88871f005401385a70b5a0784774438b821e0e2c0054357a76a002a131c35700160e3c13185dd10fe14b44aa438f83c60054012811d1daa3bf400586950a790d5e1c7800b03c60054012811d27323b541ab895b0a5a22121abc35711d64e6405f80bd0c0e18e4781438f8016078c76a9399071e252c4ad438f802a009408e8ed507170d5c475860310710d5e04b809101261c3c77342b7821e20e2131c8790a5a253a10ec56b07d24e120f1c0bb016206720e0cca512f9002e00580bf005223da0a9c09701220f842464131817e02ec04b809326890496102820d1e3901ee1a09354803b0af4903400f8bb610a4631400b83c602ec01280150016003c102807b024a3dac2e281190262007476a8eea803b081400e86910bb6003c03d81251ed602ec2e28015004a04643538027012a024413881e102623b2c1c5806f11ce024c771853716be055c2148930826302f401386ee824b003c092407b8416083400e8691001e02f40588015012a009c04985db0d5204c40a982b703b601ec7f290a505d20c6c85641538d2202ec058819b02a6098c105820d275e1d743dc8015004a04642ed86a70122024c5af84290382043c7774153817602c40cd815284373a6c7e8816d1dd1054e10593af0eba1ee400a80250232176c353809101262d7c21481530383219429b88711daa2fdc4354153821e3ba2098c20b041a02ec0588025002a0494471885f0232066c0878eef04c63ba2092c0bd004e1bbc03d4087817e02ec771857e803b0074007830880f702f40588015004e0adc03d401d803a02ec05f80b1017a04c404b80250126176c3548357111e05042c38639040a440c7c990fd1fda43ec88385cd1061003e2ed8f83001e007405d80bf016202f42ed8f830262005404a802701264f247aa86650d520e3c457807b83b60814106820b2131002e0f1820b041a081405e80b1002a0254013809300162424043807b1e26238c15b81db21320ba4855407b83c60814105800b1212021c05f80bd0176007405885db02620c2c0e0807b056d021e0498c412792237c1a482bb0d12195a005c087133e078c105820d040a02f401386ef00150276263854e810f4e644c885e11335002e043809d00160244012809501263fac757909702da4f8c78d409d812e02440128093213e3ae47f8816d27c63c92043c091004a024c75b8fef213a05b49f18f228017180c0f183910122024c214800b1d623a3c18d8eb5071e4814494400b875a127c10e82190436017c05d8087004a024c068803502a6002c04e86f70dda1b544b1812502763db20a9c15302aa4bea1c8c05f012e02440438095012643f47598fed21f643a4068803502a6055424f83ad0436087497d41e383c625721c5c2c526a9078e1c580bb004a00542ed81e31f0622ac2e28119072221fc0878d88872300540128119004e02f4377839091cf23fc2f3918511cd238e04a8093058a0cf20f1c1e3017a266c2f38941004e1bbc471918487230244049839120762d7a471c0b10122005404992150e022d7c2e88ecb1dd623760b68e9c917b1dac9d7438b92ba078c2ed88bd017a02c400a8095004e024c15b93cd001e0e2c91e81db0cde171a45ec95d1156025404985db11ba003c9e5833d071e22f433286a9133523760f188ab273202fc05e807b11c6237431c88bd1c1d238e2ed92b280f7024404a88df13360c2c34681ed11c60aec9e58343069209c416f81c500f5238e05e80bb06e6009c0fc88df125224244cd834b1bbd22be0488095115d22f605e81e3273202fc31c802703f2395c2e888bc915f0d0c13745af9ce616bc73e41e383c622ae05880152425078e47180bd0176176c0f188ab133623fc7c1837912420d3405e8015004e1bbc0f08dfb03fe37a2455c1e311c6) (q (ReplayFast.packedGroup 6 0x22dc52a83830ae2163c1c3835106a61b24707c49d25892ebe2d187830cde383c1c1829f06920c140f986408d531aa43528baf14ae172c726c4ef02352ebe336810b03a20b5c3ad87e514b217844bf8a5b000a438c67f857114a924de276811a8d5319bc333866d0d2219d4354893714ae38fc07c8baf18be046a5d7c1d10bb6164c085889b112e1afc60782d7078a1d6c3f2897f14b616842d18baf006138fe17f83010532241271ac19f1f69384634192e29c1f1cdc3c1820f0702079c8844e0d83a23802705c2c32869380640a86b50fca1d7c7004e098c4a074c3f092a91c03494c2da4dfb8f4619b448a4df79d3e33626f4c8470d99379631592a69ba314bc66c4dcf8a323d826dfc34d276136e6077861e9b6719bc16482c7210116965ee85a524d23b3a329c5950d16194a6d0c4cb08f2401427c45758a5e12e42ba8f389b370f842e54d81a55e35b641f831f8eda1f1c943831e80b3016457c83f09ad30a042054d67805600bc68083f09acb045c08789fc9abf17cc2cd85c724b6016c9c44d4da812527419b4d45868a3e126a1c10f029647e47884d2b8502103a694c19f20c1348e89c8a9c99c71634938854c8477187c2418270846b00bc11a823b052e32ea607c1d1181e0b5a652c5a30f45327664e8ca51ba207f48194ca5840e07ec6e74c9da03a37341009018990b01346bc4c7d845e0d0c1384c6383a20af49ad4c5f8ad62fa260fc5f31a0a016c64946e18c423b022f4c5e9205e37840fe90428c6f18dc3704c1587d61cca607cf5d0b6d302e03b8e2e97f3043c9454bdd805a006c08c49b78a6626da5d9c52519c528d604b84ad1ac928b62b78d84936f146c2938b82933f15cc5cd4995830a3f3a4c8c9911402143c50549918a4a307a4c5c6630ce20bfa4c1c2b1073925f67328e690d8e38e24b8c8e7085e39424aec34102c5256e2fd89558d22253e63b82fe928b0af431081d321620864609816d05a9250615d8d66926b045c80084e092630f7c65349298c520312490d22f17fd2426117861e8fe700c42d182330f4711e430f479b8cde198417e41838936060c3d1473d853a35a239ac11b1f69195e07d81648be3195c1a7835913911736025873c835312349228569092503de2f88e7501ee02dc0d48d810e6a173473b47358fe603da2f8c0f70352360473880e70f3503de07b873501ee17c414d938a8be303dc0d48d810b9b35ec1038e7281ef39dc2f880f70b99241695b86ee91ff013c90948fb8b3617222f8c5f11ce123ae256921c8fe7039c738479b840239da2e6c1a31ce10bc60be854913050b7601586ee847b3edc600833e835306a473841ef847a0d0c13940f79ce203dc73a81ef1b02080410282f11cee0b7474345af882e318207bc0c701ee36041788e891af616ba07bc0b5018e03dc37745af9ce6082c10385cc85e339c40c48e7b03161b1c742428381ce1b12104c497075611a20d4c2091cfe06a474380f51ce616bc740420983de06a474380e31cf203d40418e73089a082473b8d2907360bc493a831283df39d40d48e87050623ac73b41a98fe639fc0f78e7503521e6c74447f3889e3d323cdc79b03f607fc2e6c5cd1ced1e6e07a8e728e6b23fc73a45cd8c763a1a16ec63b1d110a0e07a81fb1ce507be0d48e8905361bbc00c9214835318a41418e6d03521fcc73b41a9844a39f425385cd1dbe3a0c7d1879b0e6a038c0b392131ce600645fe8e75050e174c0d481ef1cf20b741cd8bf91cf51fce07182231cfa17342538edf01063a0c20a8fa311f63a02141ce81030e0a0c73b85c50be30e6c73c42839d12129c2e680e3044639f41d4828311f6100a2e6c5cd243239b22e6c0e30a0e1604742407d802e01f22d7c20b0412360473b8e7912123a0c5f18e7d02ce39cc2d7806700160a4474283a9050612641cd85c5030e39b428384030f2a1e3c70445af92123a0c5f18e7d07520a0c74489050b9a348c73b879b02ce1fcc2d785f10d2a4bdc73c49098bb6038c1f9850d121211640414909809e4852141c423083e105c6c08e8317c639f2110c28304410efe25683be8893112404248ff83f639cc10088ff1b01241610682091b0239cc47fc0f51ce123ee99f87af24f923ae0ff81671ce5239e4738e47084646ca473c417083a397a46fc52f2601232e5168ef0915f48245a948ab91562a841ac8ae891570d3c1a68a90911f36e41a7834d152521fe9a58a2306b228d2435d0611ba6051c7bb4839828e0524768470f86861c3a418c11716751bee0878117134d00962fd863c803f007c01282b1106220e200fc01f05621bec33c88cb10d521e625981f3005e23da435c6750626059c43f8d3d10f23322418c6bb043e114c24946fb804a0ac441c44bd850e3e32012c67505620c4c01240399abe35b2012c039004a007c33c82b1237221fc43c8d3d092b19d433c853c807319d433c82b305620c4c01c811b10fd00e6607816d193a305463e402590d600e4418886b0562223c455886b007219dc75e8025003e1aec15982ab056208fc24980d90cea19e4605880d0df60c4c978887f0f62050c25e8c5f092a1b12455c2b10cea0c4c69c488f8cea0c4c60747ad897a1eb466584689063105435d88310925009633a82b1004900e6158803890d70ac413280398cea2eca012c3131939007e00f86790235007e00f80250056) (ReplayFast.packedGroup 6 0x4c6a447ab80261eaa390c0130e4131760098c5ca42b004c93540cd80260332018c013006147ae00991eaa4131fb483a509d8c4a4272010c56f0041481e0a88d0ca13b074c84e4407821e101a902c0a90ac11e060e88595057609043c051bd8ebe194a47ec8fd10ed46c63128eaca01346f48d8854920110ca633b92050cc60ca2902c01308f2166c30f8233122a0ccc930832d07da0f6c9d450b187d61fca199c013122a058467f8479066636e430e8c5d013e3d92454c22f11522422194c0132732166c94492610f460fb4119832921611fce009891502c21fca68fc5671a3d03be00980eea3f304440b750738ad230827c6cf8d20e524a610a8928a3ab146457951c18ad211e467f856109a6058a8dcc2b50c8146ae0098091237200c48f583d987b2139a870c33325b10ff628383fc9eb30ea41e6411d89ae04724a0c5330d06250278ed0e11cca07f48944f07821e3d626c7cf1d1b1e07f47834d378ace34da7d2cfa51e6946a66d481fb1b4d3e460fe8f909a770aec69d4feb85763faa885c595181d1b8e28986e32215455627792f0a27b42e42e990c4a23b35643368cfea217144c92a5109840e38127eac23324793cce2658bf0905720ac5dd85ed16ed20ae2f385e116e9021e0438e631faa4712043c82b010e395277dc3e90ad63cca67ac5f724bd32ce3308cf48367167c0d985c68dcb0d2c372460b9966182a755ceab02da3bea882c09322a91c1e3838c849da3138408b8ed099c3022c67050e382ae49da86bc343066d26de8f584f8932326dc4c847078e0e06cc5fe47078bea1c1a858c6b10ce642b626984d100612ff65fe81f30c851c1e02687069fcb17dc7f24f5789d23d5a855c909095e3222852c05303c1427e2d1822d0c35427608b8e9887fb16bc1fe80aea0cf025483345b78b2a07442db50998cf230fa84bc341066d331e0008cc6a11b387c9be43d387a63aba843c08d04ee4d027c6cd3f0a3627d23b5c76b04250f5e2fa8f8d26d60f5a840c22f018941ce69f8a0b0a622daa822c48f11e612225ded2811502188c5de504383a21a1c7de503b899e04622dbc5e10b6d40ce7e6866d1a2d40be3148c02a0331a142b886cca023043c9584f2f9e5e21d2807c19125b140061a592989fe3043c9de91f91fdf14c463c4feb8d063d627f2c3e119253f8607186c29faf19fc2f286989f6742fc89f81fb22013b66189906092e315c44b84d939b26051c76c475787061d5c9ee4f8d9f1a496a7d1c67d1eb13c960ab81171e493e3666a81d90b9536069b5908092e3055c6c0429993160a644b84f7f821e045c4fc4cb982de1c9c391926d24f632e27bbd00110e90cae1958c429edb043c08b8a009ed7043c00e4f61869a4d749a34f55a3e235aa777cf011b1208347774f4f8cde38fa75ac1d11d693d264fd862113fd3ce63a3933b09253cde59b862b16713cb66c28cd89e4b4e446214f1b92b22a6a781c7190fb2053c21d85909dcf045c08789cc9dc7045c00e4edf8b62008a76ac3131c7d3b4679782d49a1705446854ecf898e15e42844ecd86b24ec24adc68512b5300e3438c02810f10840434ecb88ea4eda760c5eb210d3af624e927c9aeb08046ba4933893e24ca695c6591a553ae635791828b5f12642d749638ad64a320f2d30303c9235e2b588d681a303444b14eb785621cfa663c567198d019e0339396859312b49a941038592040a154c34505513ad6310911c982718946094eb1828a4cc2757c56926413a7e1a293329d3b027c8ea4e9b87620eec27c4e8f8ae62d8a744c6190c3e12cc8224e8783ba07840da8f7e9d0b015c94d40f382f203ca741c55b244d3a0614b8615189125c63318fe091cf25c44738427083e1064722497192e23a04219842b1c9d3a068d484391c8125c64b891aa8dbf1b7c8ba4d2b8cc219bc3338d2a9cff0a640fb4e7d8a66242a73dd38104e539e64ba866318b139de2b981c092bf1a344af4e758be63e0a739c6ef180a167c2e34e7188963e52736c2b127024cca22fc461189a117a3a2c18b0e8928a651481cc9cd3055c89e4e578b2a41d26d0c0551db936163ab932692e325c48e04983868a260a6a1c7b51e91138608b84e09887045c0b74baf800a17fa52dc5b51eba1aa2075c2c5020a03aa521c6210c4a29324adc5990c56175a44dc3e11a4d225628e92dc8cf7442c32244e78ad613ca253c397033d0166277805889230b3c140427b8922289415d810b112a2264273875b0eaa1cec3f887610cf6176c2f98a5714b207442ca81ed0d1a3d3c10790750bb20b8c16f827b01ae129c0bf92590db919ee27387550ec2124451282bb134a226c353867b14b2294c0f6812d05c5226e2488a250a1a26945298897825a350a273c491066a2892248c10b112e176c2488a43060e139c2f98a5714b2074462187e90ebe1aa451b82c506ca256c62046a9857a0b52273c8970922290c183929d0be6295c0e8862114b6046c5e084ed09de294c2b98da10afa4302248c11b134a1aa4085801d146e473c27284e90996139c5298a550afa056428d8d85211a118c9ce8490912f1aa434886a702363e0c521810b09ca473c00e8a368d53164c348810b112a226444d88970d521a9c94e8a590bb617cc5218a5703a2303c16b83c50eb61d543ae92a90fca47c43ec878312fe296c2d085a3175e03e401880510d0a))) (q (ReplayFast.packedGroup 6 0x40064e0834f13c53f4e1f285ca87ab046401883d500253bae341867f15a93b560af8ed50ac219c47cd4ed582be158a387c7ab04ae1c3a4cfc0010ac1237677588dd1fa518462b8899e8b4b15ac1ef8d5b09260ee430841958bb606542d291ff1ab5169682781950bb619142ff863d095e18a476a85a510cd3b566cd83e1143612324a0d27914c6188c5c741958bde06544a08ed49c7b045c71e4f9d8396294a76ac00b0bca2ac2191c157064532468008cce84cb0994321400f801e3244720842d1c9d36ce9858e29085245d263dc62318f534a61898d289acf0fa42e542f58cee170417a4c6d87b6496a602c0a1091d1efe1f4925a8bc747c4601419381fe4bc2058c6610cde199c33686771c7e03e409d80c7032602c2230c0c71891116629e845e86ef166c44d42ada0aa08da0d4c3ef007902c62cf86ef0f35002e05883770d2a226c33086670cda176c1f08c93001636cc33b85e31daa0ab429e846108b2087c0d442ad8bb60ab477d45e391361984333866d07c2324c6cd8677274e18f42ff87bf096646121f7c8710c790db68c280530772123217ac4e30ce50ab607c811900ae002c2ed85cb0b8e0fbc66a41b78cde4a2a058cd3f1c0e1a5405883130bb60ddc456928c8367321499d85ca832b17942f789f08163176c1bb8e07115a34fc0db81951f3a02c4966933b17ae19dc322863d0362328c31485691d1e219a058c8ad1a7e172c92d8c930b3e02c40ed93a5050a4b1c90b40b1823631dc00b80530276061c05841958bb60ddc70388ad036e4a1c1b682ad0b8234fc99d8bd700160f6c1f68e1f18ee19dc08d81b30e3e410409d866305f203240ca91e3231a1afc2af8f431d1e178c6b242ad80160ddc2ed928706da0f6c1f68e1f267622b42e38d670cc20ab417a877e855b0bf415686ee86db172c92d859f180a1e6c1b6871f027522b61f488ad1f9906de69f8e0706ee19dc2ed81b71f3a046c636933b17ae191431e839b194618a47be85692482219a0d9c1b303e64e940ed42ad83e60ab431f4c6d8b96496c33786610b3e301418241b7a50e002c2ed811b036e0f6c1f68e1f24fa19842e3871f03b64e240d98c9905f60db40b18645143631b405841b78b96496c0db866124f94a3608d8f430bca35928ffd1ff0c793e762ed8f9c9a03172c1ed8d00a51706dc2e352878bb64e9a93ec30124fa0bfa602c1f3180a18fa93ec1b326552a6654c852516f949c67969044975b17945d645a58bd615cc2d252379bda35ec13551e3873a0e7c17d82ad050547865d08bf717190dde1bb86290bd623042d251d58bca2852852c98b120916962f28ba081fb169407e504f8bca2eca802c5eb0bde48da094c1290c394006265856720093cb605a904e9cdb0d147364e5b99461912703c6950a81079604081e49adb012c27c4cb7a73e20fa64dc36f06e2033264bc5850322158a594c26b214a09ba57ac01f25ad2b862318d5a9533148428989fa94ab4ebc64d93c6946f31dc1824a3186921dd24b8c34924cd250e1b680cc918315cc28c88668ca715cc03644a986864e6a110c359270e15c40ab8d6c825b088455a84a915f60b0c1ac868916ea194c4608b6f1a8a27d452e8b6b025a396c75d48c186b2055c93b8b6a8ca72d841618c690ebe2dac260865316ed12a61108335965e2ad460c89f485c30624969819c84430b8494582210952475476083590a1a25c419a8b6c8b5b15c415d8683270e4a0441d883f0b5a230219ad273199e1d5419a44a999b2207440d876d09520d644a1927302ae295493844a999b220943ec881d15ee311c51b8d4519be2bd2110cc4b25161a0c1708cd9103a206c3b691f10ec22a641ac82c3192e457416f93a1063a054494d8ae1035a12a42b686831462311c31082210b2a382c25f8e0695c3336440d8359103a457431491f125312a669458cd9103a4aa46348af085c3161c1708a9915c24a1c8f18cb71e592b8666c8ae1103a206c413876d24e61e2c4a18157264e2ca2796d00124fa49c254cca891532478479642e198960b8265bc5eb0ead0b8694686830b0e336440d876115c20b0c1708cb725812b8665b8ae0a51b2a247968a9899e719a484c4a5586b2336440e876d1bee33cc41981c5251a295294dcecd16c94a661ac9387188e31bc52a438d8c420e32946c2151d6d4a2e5578ec115113a3e2b88e8ea50f1dd4579527386b247c49b092970ada49cc4a152818ae24d3a93ec1c1200215b4939c151018549c60ab8b6c8b0f161c54c858706b22b82935c34518bd08f61628195032208f41825269858a0d0c86b8fb71f0a37b492fcfad060949662b7896aa4ab0d1484c40218a320082929c3470d8148de2f28b70a05718845bc4f738a82418244bc51b112d320e1e2810b19051fd63ef87f5246d3d766e6902b028e3dca6b4c51916cd0b3e1678d68936f3d742db4013802626da833c01320cd44160099104a15b004c8564e8580263a121ebc01307ad4236009908c9d13004c7444d818026360233dc0130cf536e60098db89b67004c6d94a35802628d26b3c0131acd18de00986368473004c11c473d80261cf2147c013051d488600993b2a43b004c9d44cd58026335274ac0131d293efe0098fbe8523004c148521980264cda1b3c01306cd387e0098e1e9a27004c6894d9980263662680c0131a011e76009879c9a93) (q (ReplayFast.packedGroup 6 0x385a904c473019947661dc91d88feb1fd44bf51d990e218728ddc21508c620f268fc10b15911fde2f085970fee4822603cc0717211a3e3478acb0d162b72347c68d0d1e2ea2564cd1f159146ce2ed8c930329195e1178656826b0a7c09a519597062e541fd8b609deb2e945fb8b90986f30dc77a51878a86312c7be47e789260144052848901721f9a899c6370c35315e8998c56a2fb00c423e8db8a2e31154279516b8d0219fc5d051478b2a175a899c66d2705095612a84888caf48f48998656910f0f7c4435141908e35aa1bdc33706f644ce19b818f24792bb65768b328dc7442469186e325d930ce5f58c330c31449e06581f8a23f15ac69851159ac218f20aecbeb025200bc88a410982ba042288bc51f22ed429e6e990a720b13d56065924a8f673d543d949938b2a17544c985b4878719c41e142358b4208d474551158b423f2a691cd2306b244e45725111a28214bc8a35109a5de0d341a78a8aa167469471c8423233d429e20e905a8253102c7ca8beb019604a27e5d3070c313b867398569026200c2745c4770c3d397e256861c9cbb3a2c2af4e478d6e3b842494287a1660a1a63ac62318e9212e7b48fcb1ccd086e10d884a887b152472e44319cbe391c21e8431086e39127e1cbeb1f2a341a6c5cd8b03f6363272fce471cbe10cc2158e629cbf392c21c91b69aa73f0c6a98db69c8f391c72f842d085e399a72fce5f086a476246ec59f0b91086e10d81fd11b93d267a490a6a1e72fac6b08d06a0cb2f8447680c49f1b41946fc4f799ef23e32865c4e7043a47aa85dc3fd07453de669f8f789fb715f47ed50b5a202051c7c94edba1763b6a6fecdff083237f2859d0b31c0610cc88750b3887210ac6fe50a7a2ee42cc7155065a1f6108c87f4fdb9d1e46327e2c61b0c3a025c0774e47a37646cc21d8e469f5f3ebc88f8df1040242d27d7d0f3221242827d2cdf121b6108c8674f999fb607f421790ca9f033e041008fa49f033ca40a18f98850f0a1c7024e13a172108c85e4287a22210bc893427f84fe0a1c7094f319e62380c20f8dfe9e63109c21c91148c17182c7024ec39c0a445c2119126862f0c5c100860ba222107488b43fd816e031c0ce40f7a2663ebc8c68ec322ee461c1fe916c810f182c4bf4035806e00d407b400f801e021a708ce111e6210ec2168e229e6338bc21791709b672e942bc8bb0909336cc79846df8dbe21247c08e289ef314c428b8a0a9e933d24714841f1c493d2621390a69e6338bc8c5842322f50f0e33783c29db73b6c8b64f1b8d0e085a424c849082e388a783cfc5231117468be91070ba2465276dce2b083a45da757d32b060138468c58e29086a45aa685c7370425254e6f089531bb9327e4958698959336d410e83e90ad64d7c249805300264e3405280b92926498a552c67f0d022d02511cccf1ef234da4e2c11714cd137e32684de91bf36d41f4938d03b2004a29ac5990c5641d2290c747044a09ca188c58d1a1605ba186c6830d3220749548f1102164a2c92e42558772116a060c0c104aa0c344e2852115910c3612a831101821464504425584aa0c34060851913790c3629980c084ab0c4434a830d0d0603040ca819f0d322074954825511be31a40ca90651c2217d47a442558ad60952188c683032a0aec78342558d061a6440e92a90a1a3c4408584fb1a7e14d41f292a481e3075c2e440c1832a03c406089c5193e2a92060c0f1032a1a0c34b881d2552030412a8bff1361095607880c113ca0654341869710361d8440e92a90622275c1a5825486230d0c0ca86830d2e20749548695062203c406089e51d4e0714413878b033e4872060c1950d061a5c060881c8dfb0f6c7574505a5520f02078c19501e2141437e89a11387188c7ba46fd832a03c4282869d103a4aa41d789c10cee25644dd856b07d21f0c4e186fd057a330c4da4505832a327c28246d9821e1b6416b45058a0a03c40ca8a23021e072c0114505832a141464fc69d104e1e2c4128719070e043c01186d9840e053a282c0f1032a3c6c08786950622067c4318c9f22462a1a1d7c5970c42074476d42558d063a9c85481fb1e6103c612a819501e10b8e9138000848336d437d40f18d061a5c40d876110461fc440e92a905763a9c7888043038e48846b2859903da090417185d901e20ebc2828f5b0db14a2e0e28db4a4fb045c08789dca4f307d400c8d78a4434aa4802cea7200a3c4236cc86f0db148761c3829f03f609ac5f09034a42f150481950e18bea366a12ac6950622065412a86830d2e20749548ea7104e1e2c34a819f20ca41841c3854108ae081c6e94255832a1a0c34b881d255209547ad89e284ab06543418697103a1f8412a5005838a042c6da4fd3881e0eee1dd84f2847b0dc411e482ba00a20aa372c67f0dc93b3e3438ece89d317d47e9419389d2064a7abc18f21c122a61a188a8996717dc6594ecb876a3d5a739c5691d9531b62ce8c6c92c713344b14955860e2552631c5eb18c5383e13e8e0e851f02441474d4b851a39ca124c249243901a66a58068a3c74f2c9104e959a963a5229ac62123c5147629a851c8a5b485c289852d139d485e4e6852115f947fe5f580068a3b14744ef4fcb82863f2a8f1cf7525c61a043418533137946161f9893c9cd3131c2bc8e68a0ab042c69b4263822e098a827c2bb1c79) (ReplayFast.packedGroup 6 0x36ac6c48da503f648742808da89b4b37ac2808da69b133d4c1038201225d051e0a490f1028e3b4a41ccf7d107236247588da49b1320e46c44daba15e14047c38f911b55228e8288ea12096228c8264dbb9c66107c71b4daf8d660dd40038463034e161c5f64d939e96364c0a481451b5d212e092884b1b7605140a48dab040636a26ddcf811c0a080c70e484b909605140a48dba90fb21f47db526f843e4afc0414e1b883e386a857d21d215d110e4f889ef0886269274dce9b081d495e20791769e0f3c1c71641c3858a31dc0e1517188ae45c2892d125136535a63318d689d971394765845aa3d7002c8fb46398c2a18e27efcf411e76105c79e4d6d80fe088c6b64eab8692260a61bc53725392d7e61b8b5f082e3aac7ef43379bda4cac19b459fa6d600c40ec8d00855300640ec83ed014623ec15440f18b3e03c28c9c66d232647aa7b4c6b10ad2460a3f9cf6919bd0a6614c87f29ed34a4c43a4cd58a2e499a10bc573042d214608d8f69239244ac4288d6486db11e496440678bea19dc1f090e1113631b438f866d0cce198466a806706d9491e31586231fe5085e34382bf10da085a764cf6d02363b22863c10f218d0bd670f82f4a437166c6ac52099a564b3492d520589563a224a7c2c5129e0ce2899c57116d9432e1178c71070a0d247dcc8472761355e15e868702ae131c6ab8df30c521f243e788030ee6164c7dc50b1a4de05d2852c117172d410608b8a68822b189408a503b8ad24812459c199116635ec17f80c702753e9e3488675214a0bea7b3c2011e093a6e5ee8e9a99173d9c35481c504e609ac04c821502ea322c4194f678eaa1d749b0872b106605d410a809904dd3b269968f6692ab0b141b2895518813a8e5ee89629ad319b43389040996f32dc6014d23858a31c2250c4c10d16128267fc5230d0a0fec2b98ea2992315cc9514aed8ace2bb232bc3430cad320e2b5848898fb44cc31b82312412186260accff1ab21e8c48a8f2d0322419a576c4cb1cb904560e98114950f1f64946498b8e8e124a462c52f1ad122e68098d5090ff0d0c117833317f51fce1bc898a8ed31da481d8930822b203c08a884c8dc7197c92346479976186c11980308b5b00bc92b45a188f232422c7c1571d190a3e1a28c04808f17ac023422d92c6132c60a87f282e30d0c117870518fa133404880a31a263a547aa828e808f16841168171008e030433c856b068634c20b8c171045a19f49ee881d10362094413872523e21f643c585ad25e64c9c3ab880b257a0d3c1a986c70b1e22e4641858c8b5b4f7441287d9103647c440e867d008e191c2d68feb24ba0aec08585a9286a12fc3d2850d19be2b9c7668b3c8b5b4f7440e87c725fe2a7c543883b1be6348a116c1710b4208b4023867d0d3220943ec881b23e2207495487250b5a1d5c4bd880b257a0d3c1a98aed19be486c4628c831b0516b6060887f0ae2360c977883a845b05c4023867d0d32209c3c5822d070625ec884422da7ba2074954804710fe25ec88485ad153505c602380c10ad211e433e8699103a1c9411684cb122a0544247809902e108b602386950182168497a856902623b247d39261078a1b8c116883b0cda4b0a764c0470182168434a92f51ce6312c29c840f06164a9a1bdc22f06f521fe5998c69153d1686865856b008e19f434c881d0f8e4aa440d8f970b42453c43f83df1ab61f0c2318ec924ba0aec2d487fe9d930f9c515487f8d3220943ec881d25520f045128a2b0a5e337a2d0c56b018204c42658cff1d9215b42d0883b10fe42c493050cb808e19f434c88270f1620943ec881d2552169c7cb9307219631a49815307818215a423c848f208a4d0c05b80e10d2a0c2c0ee81f71c294c0e4528a44a5f315b488e40478bd6011a323c56b0c8d4bd62b48131066530162b484792126196c32c855d0dea35640c88c050c6d0e361a282b10719447e508928d1739011e023869518de18a48fb834921570c3c4c1422d8f463b2411690ac9f4f028c1f188b69153360c7d383e6866711e448488a90cda0cca1b3c22f18e242ac1578366a197289c515852519bd28862008d82808f28840234ec99ab233fc31492f49443189497c867d2786318c08b8a211782289a6d8c6291cad339e3c59326990714bc70746479eea191c6418ce68b6331c46d88704815b045c16b85b10159191e97186471d910ca69cc83289caf178472b4e8b87d2432a67ac679223d13362d08e8a87b313341ec4cb3996633d2781c5311e0546ae02891aa86531abc1944ce182f23382147c0e1051d4c0637d86251b8d4be60e8925c99b72fbc690820719b50e36637862907194bde28c853314114bc67cd8584a5df0d24974c629095111ee23d8000a5bb0d0490a83670739158604980970ac128de1628a3706713e9e3148fa6a5b30a8495e52d3898e4eb2962cf53243a37aa7a7c66d0cce3d3a960cc99188237b47d682fa9ea34ba4a0082fa91a7045c4698f510d2d24ae9ee892b12b54afe07282729a0f118c683513fa17e38ac103913e84770d0c117823aa54f0dd48af91770b0f348c2c383fb111d497e2288538a0fb497c7db47099bda41f2042c225261a0212145c28b0e114a6e6f68e14a533176c6408194a51b146c905528ba6d242da925c2a114f5489e10f816704dd48865f58f950c3948767a98dff03f6)))) (q (q (ReplayFast.packedGroup 6 0x31040a88c99046208cc162807b24520d941a086af06fe076c0c884630c2a0e7c1b18641056a4854882815f0886002c84c824527ba207440f872516ba07447a942458236002c0ee9031048a3c2c980914e88870e7c64c8c4106820d940c886150c820b1403d921502be0d8c91481db03ba08cc4aa837f12be110c122932d21c9110e85b839b20410916363824486c701ec1a08f9b1f7d091614483150d5e17f416c8cdd0d82155c7d68f8f02fe0d8c3be8801048a127486e4245858a0ee4122439f88e60642122c2890c661b1c86883370ba6428a0c8c341193208cc162833706ca064433082450f3506461a08c99058a08c403d8c4106ca186431a819102be48541d087211ec906461a08c9904660b1419b922903b608c41b28955073e064410f9213009e12320c8c365068218d464c8231188244141d0863b058a01ec31b81911f5a076c91489550d5e11ec84c83c5189a046c4c8853d08b23b2441c81b1088511ee1a08c9904660b1419b863503b625543579099132214f422c8ec9086220ac2088e8f10a10e7e31a86af016a0ad41d0872101c6191424685fb03ba11447d790991321076e64c823104660b149148c4106ca0d044aa859b073e186496483370c6a18ec1d08185220a1c8407181db209a249c7d741db83b6016c246439f9932185462091b9058a01ec23d81910d5e0d0476392291846326430a839f04663d2c240808311f63f0c32081c506821abc84c811b090231042ab8fad12aa0e6c6258543230e239c76487a913d111ee2cd8c7c873f1abc1a08ec70b3632641188233058a01ec9148c4106ca11b41cf82b5030a18dc96e8d5d146a11ec96049938ae232e24afc1d11069249e2a093b90a7920d60e58a808e073d94381476598364e8c0fc46f99a2e1efc0e285db25cd183626385790df108ee2cd823b11f50b7e34482df0eca4a5a2eed2a90f6a17721afc9271b7d02b63da92a9015a1f6a122c341125d07ae311860c810f0ac4608402983d6294c1228b27010e2d945b381cb00522bcc9d787550ebe1d8441381a5155639d47eb8b6a834b0d644af402983d6294c1228b27010e2d94014867716ce1acc1a08c21106a2dac73a85f31556482482382bb03da2ffc3aa91f124f61d8416f835f21322d642b48e8f0afa2d8c42d92470d9244640d2912c906b091459381eb14a6072c5b38fd7103a4aa416b8bc1022e2d620f5c245164e2d9c41a8b6b1fae207439281eb1556264c5798c4113d6054451bc10f02dd264e41a8b6b010e2d945b38fd7103a4aa42f292e727ae4e4c0e2810b1b6a2d620f5c83516d609145938b671fae208c3f885e505623f2492e853515e607140f54835848a2c9c0438b6505622d9c73a85f31556411c0f689eb0366043c5e18125230615ac08d45dd85a6194453c4245810e2d945b385dd15e620d4314862b16d24204529899316d63f5c1228826932742046af80c4906b20d49218aab0052264c5b5800b0d32207495482d7021e27aa4c9c08716ca20d42f989eb188a42ba497c2c50e1228da43fc5f306864dac4974835805221fc3658835108d21fe2ee8af306920d3c555887f053e021c5b28993182317cc3224993858a2dac005836927ba2074392899306863e724c9c56d010e2d9419c81511d1e310c1948cc716b121fe1a78aab069217745798029010e2d9443f81cb14a60d0c115892f16d6002c95e492f8be61a445fe8a3690ff17745798349069e2aac16290d71f391776014834d255a021c5b28b670c5218ac5b4859b018a08542aa81c50b8e48442ed8c1116d5021e0438af30bba1fae1a682bd0e0b07443ac45dd810e2bcc0148b270bba318c5b545dd83a217740438af3057a00a45b38595275e1d6c3aa87e50ffe1c1452985e112fe2da43578f6918be2d8c2618b588e0b07345b345dd810e2bcc5b3834511fa294a0f5c70516d1021e18a802916ce16542ee8b690c5618840e885e10b6a1fd404389930fbe1fa410a812f0fd61e2c3ca85350bae4d2455581eb03d232649f493d1164d17762d38b6721b22dac2ee8f9714a608bc1a1802922362c9c34c88270f162074954892f03a20f049ad8aab057229dc4a685b1202621fa86cc1d10cea446c59390d914a60d0c67a909316b22d8c747924d022e2aac65c82c5240d44be1a48d22a237169c5b3892f0372294c1b3c1cd0c4a48c20dcc341045e0ac475b8b2903720b2c1b350f1858a435a877c00b1f2d43660e982a113d642be08790d9070d3e962b48be89bdf3e946f78439083e37aa828c0e304452fee1a1822f17f541367bc93b91321412e0ec81d70061385e1848691062500d601a80788c07388487b820522c50cfe689833e826f0d1c301833e821304dc0844dff9c2e412c72a82031bfd412e10682012235385e8a88e17040a43ba5d7c5f3175d3e463528644949707440e58a4a9f0f115499d4f7d8396298a02ac05b00aa4d9a713ce271c5a15246e04f53970a47e45064f4b913617d42cd82ac9da72ed40f68ad287df0fbc22e4eb1832a453a750cf950c7938761e292609b57343433789089b5315cc287896f92de300a4dbc9b710ed0dee1a1859b210208bc8d084cd1d2a344c14e837a98e7074c63942cf859e102a10cc9b3043227626d3c81d10361f1c8f888a88f27105c947400da61e1e4c28384a5001a22026d2d40326da005c05a92129b13) (q (ReplayFast.packedGroup 6 0x162488141e5a202162487f417d888a2faa0bcc64517ce171a095c44d010503465a085e1167d02be6fc804101a202bc759403b823604ac87d817d076243fc01d910102f216243bd910282fb43fc01d9101025643ec3e5811c825700ec88090ff083e05e4095802882f300ec1ef87cb220243fc0bc811d21f505e61ef803b220243fc1f9845b0b1240d4881818b1f9d05261dc8d5a825713f4280910328163e4a08ec589206a493c881403ba1fe135c09f84ef21f200ec3808df880770474020803b237e1bac3c78f59079a43ec1d5817c823b04fc20b842f21f617346fc4119885e00ec8df83ab1f6103fe9968047037d010602090fe81a7046c08c80ff09e50106020821f206a04fc0ce81871f2606240cf80411bf2050c78f8983273902be3768a1b0efd010606980af1f26010487c8df9216a050c7268f1e81a7010487c813f11fd02be81a93fb1e3e3acc63b81a6809703e48aa4041827e010420a842f010637e2020ceb3078a012c02080d3206a092c06a811d047e217c057411da06a472c1cc8ce91bf233ac2358559030e3fb485a816d1e3e24dc36040d3812e1232020c04b1bf23acc87680d30f22012c6fc90ed1d660104069c6f70f4e1ebc40680d31d7a08fc121909b220e43a40da8e81052e08dc87e85fd041101068768df90082022481a933f1aea083470a81491e3e015c0bc811d21f64fec02f8f93216a112c0958e0f1ac2441a095c12b0051047678f811d1eb105e678f805f005a03e407d8f93216a3fb40bc8e0f220e39c487d83a9093210147ac85af079e1a2c8a38d430fd9052681a8149028644047c981e521f6112c9fe802d081d07961d483cf0b4e404c9fe404b9d6607940258f1f206a05b44ca8fec84b71c540a7424b893a126c88382912205079609f9212835b087c75941a782da3fb20bec3b921f904fe09f903501721d4a0b5c8d521f904fe87f80b92206162481a910101c6039c6fc90ed027e43ec2098d74827f440c0b590fd016a02dc05c90ff206a1c84759808901c637e402f80e721da04fc0be823f0496090c84d90e91d02441c2bb8e0e82fb02d405b80b921fe40d43908eb301c637e424d813f019e217c406416ba1fe40d407390ed016a02dc05c87211d66038c6fc849b027e0eb40b5880d0dee1bcc99f878d025e15bc233416ba1fe04fc06780b7047e092c121909b21d231242fe87ac827f43fc05c8415027e4404215841f21f230c487d413f82d602e409f857b21f104fe87f842f027e37e20b5cf8d027f038c81a40db92ae0732040c1cb2649018e005883a807f045c08789e8800f4dac5fe93a71ace171c33081b30efe474c18940038cce46840018c6d0b8e496c1f093c50d72001c03f8391016e181413740078d621abc7d4800703ca4c1401940038d6e04fc00185c32455000e35986af027e0a4c5fa8c0d0d721ac4333823f0b920f841ed85210cd62b5c5e1806301b609cc3988081007e09640018bd517be05f425e40db8d661abc1498bc300c6025424180a104b6001c5e88bd51792125c06d82791dca2f7c7ca8c5d179a0bc45ed413f8cce1ae40b582710b9209ac2418225027d05ae35b85c3092611fc0508a1b0d6e170c9c28667047e122450e816b13361ac43579245267a118c3358bc717922f545f6931717862f7c24c81ad095e1cf40d3831b02f635f20b5c16b0e0e2f7a50eca1b1dc911fe333847f1337226c3a34743a7261d5493d93610e8646ec63348518986045c61642219f760d2441b41359336294c889822116aa287451a8b9510a22c841a18135038a076416b875d25521cac3c1817502de0e1c1c1809902a20a7c1a4826f1f763edc6cc8ded061619bc57c8d471e3e226c7f082011b2104d6529911304422d5450e8a35172a2144590834321c22ddc29181350f761f7443a84dd0b1a2ed425f856d0ad2469a09ac78b0e5a0e1c09a8174946b2eec4cd8bbf14a6444c1108b55172a28744288b210c4220dc7f1832b06922b740a88fba933728745298b9510a22c841108b55133608bc1998bb50ae2070456e82c5070a34343e78a3494a728744289265164128761108b5515060a841c38a8303961e0c9548a7905ad0b267e382c90c391ea61898d6884432874637822116422aac3d48add0d120d2431486cb107e4aa45e08a52955728743d490aa94a731a45ca480382c245f2110ca1d10060d141108bb513d71ac42b48ec684431ea41108adc900727ac5da8a530f522b74161815715562e54261868906b24e843b787710ee6200c3e688470b261d0c2318f6f0c312aae50e8a5314b70d1467a49eb943a27ac529cbbb177e294c0e88a1d056218842cb86452226176c52d4a5397762efc31087a915ba28741ac86891a8a4a045da4a1d94a62f0459087a915ba28745dd8a830c4a2aaa50eca1d0132294c2b59362943b1ea456e8a8714392aae110882d24e62ed2543c10f21623d6a53cc10f1439137e3dc84de94a72ea43d48add172a34ec50e4a3582a23a324f5c99b051d1ea63d48b2110a32ea450e810f277a2006543875c8f5328745d48c4102a2431c946477d9b8e011c7b64363a1660d8c6dd429b853635ea319cd6111cd11ee08b8ac088cb36247d74459a55233f2221c4150ef24b34207802d2806354a1cfc01908c90d8e21c8427233909167988ec2846315142be4191a18a450c1258ec480f7) (ReplayFast.packedGroup 6 0x4da049cc9b1e2501260da82ac8087027c1948569013e19dc610801f019a01240b080c1012634042f981350616438404281ed201a010a042c0c1154e2b7c5598a32809315a404f86771842033406090e10d62267c042830b026a012405e866d0cc2167406f81390ef604cc01b40bd8ad219dc61080c1133e021409a830b21c2171c2e483db07da1dec067813300862f840fb8e7f017a0cfa099c1fd2279033e476863b1fee00da024c09f019a15a433b8c210182267c04281350616438400f804926ea1bf433d877b201a033c2e483ed20a236840be8819067e3d942389408819f19dc61080df0b7a262c0be40858ad219dc610921101be39ba024c569133e027c33b8c21019a0c2c0678dd3013e15a433b8c21019a0c2c87080490b8e02142e44049a1c215a49e086771842030409a86b10cda198406f8139006e01242de849281bf206460440cf803e4d0c6e940cd8ad2007c138809f019a0fb41f486fd0ad24dd406f82c505b21ac476386771842438400f847100022fac74183bf0bfe2ebc2de80850ce608ac192813305da0be464d8641006e033c6298735047a07f480f423d9c4a36b46e08e2904fe1264670422b867e50243208d0f25ae3a4a066c09f0dfa15a49ba86b11d8e1c742e4849308e200047418661047a4ca464d80cd1812516c78940df813e1ac400f80df0455092615f886d12b508ae00f856904e1037e6f686771846000474183bf1e260dbc124409f8ad2037c04f827908ea000474183bf1cba15a406f809f04f2000423a8e8304563084238801f018e4b5ca12407d83a201f213cc569003e037c04f827084eb07ec1038bd282bf080465e409f8ad211e462b8dfb194a187c30e880302be19b431b855d013e1c0a138c48f26524112115c6bd0cba48f206fc22b0682037c23c801f08e209c496b8d7084e3037c23c800108e21612115c6b10ad2037c23c86c1000211c432e92f081bf3d942b4801f208a08ac2b486b10d820cb437a84d3003e4d0c268809501c2037c04f803103763272115cf650cb61bd40b0801f268615a433a8095208a038406f809f0c8a08ac1198275006108ae6008c9c803f15a4358834304e208ac76a86c1003e09e4139826b0142419c3204279845615a41a186b10d823b1c138827904be3d9213cc01f0cba0d0c7bd826f21ae028462e864084eb0f4c2fd424985ee2412115c271068615a4358855b08e2092436083430cba007c7cd8fb7247a3524050822a849309c423a84710ab6025c1a1802b002e0b341248f9b247a35243d580a104e615a43588ec7202509c62b48561066600042b486b1068631942ae423993223d0a115c34304de09cc249822b0471092e0e287f484870d0496a42378a1e029a104c46324c503169c480c483cb01448a541af83da00da0d6c64502ce349c8ee83bd07dd06ae78b8f2b03fa367a0d3d16125ae1e720c5c66d0b8213e20c3c579168d061633f8c9f0bad05f69d58e3082db1204484416b988a259a09fcc8524dd04be5f0902704d504ae33092b2823b0c1c34888c881e70d3c4b340ed888e4b3203ec1cb1359011609a92ed008901e609a8d6517663d0a024c1af0ba101166ef916280833b9c16b4037808201146fc8043082a00ec78f803721fe036403c86f10f6200340b54043a1fe003487e804321f201146fc8041237e1ba4375878d02fa321c2b8910280874b340214045808608dc024910121fe010c00690fd00763c7c87c80450856136479f854502390126021813f0255010e81a8043030e04fc0ce4043a1f640d409f8f930086141c2c091028087069c7c9800d21fa43ec0f2812f00861c2c66589330a8a012488185491fda40d40c2841500fa0592024d0fb001a43f41d6849f1f26079420480430e16332c23485990bfa24cc2a287110c12069c81a813f031603cc83390e901da04cc87b80491fda05948078017005a0d0474a404986fe18a481a800d21fa00ec78f854b184a05b434682db1d66151c02492871db904ce25a949c81e743ec00690fd075a127c7c981e50812010c3858ccb08d218ac88340eda06a062c09f81a08087003487e90fb1f2607940978415075a127c0d3803b1e3e03b4032808f008204fc099888101e647d416c91031fda43dc361909b008606b423487a70daa06ac3a090e8835b04fc0498c5d001a06b20f2c03b1e3e03b400690fd075a127c020813f0f2a1e64665923508d204cc44080f323ea0b648818fed21ee024c62e81ad8e8222420d3cdf91f1a00ec78f8037001a43f487d849f008243fc06c888482fb332c1188c86815f325c2be400da06a43fc00683b921f500d62a29492801b010400690f9006a37e48df86f10f620364006879321f100d60d6803b1e3e069c0f282091f2623ac881818100763c7c07680610112003487c8041027e43fc06a8035093643ec2558beb220a1054226844b04ea4c240574035882e126444085070e264fe4630400d83ca00ec78f804109063acc0be90fb21fe03540b690351fda2f8c6fc8f8d006a1ba41048f93001a090a104c10127f9079610481e5220508261048eb30496121409f8ce919d640d40c5887a84970824759848321f204fc87f80a500763c7c88084d9008a10ac020804900a637e484d91bf0dd61e3c0e883d08413082481a424391d6440a11bc13f08910826880803b1e3e43fc0b68fed11d6))) (q (ReplayFast.packedGroup 6 0x7dc4f8808703da4b2401b84811cb502064ed80f313e60ab409685f31a0a0714649859b0cee02044d2937b139605b4661408193b603cc4f982ad025a17cc68281c51926166c11f82a10102316c4e589b90d22473c1ab86a6855b0f3c15689a50c4a0b244ed855b0bb63e0c4dc922f1d75156e15689a5089b18940e98e00879f0ab44d291b113e90ab616489db01e627cc1e789f5055a3b044e543cf8592276c1a285a701e627cc35788650372272c62f828f13d23c944f642c983a20b244d2862513e2178470042c983a20f3c4fa937b139627c42ca80f313e627c43428343045e0dfc3578c5f001a27a401f811b13da067c428857113723bfc16282c91a450f3e2f581d101e627cc7cb92e724ba26944e589b9089a348a0f5d12f134903ce079862b13e103ce079812d079e276c0f589cb208600a20f5c1eb01e60f3c4ed812d0c421b843ed86b5042a20fc58f89b9058a0e121e7c0f3025a074431083cf1dda272a1e7c0f303d60ac41a2812d0ab625544dc87f713e107ae079812d0b2e156c4d2856f03d6272c4aa89b91b86176c1e7456f93b62acc4d240f3805203cc4d286230dce300a1e7c6230ab63e0c49089b881e7156c04389f10d0a156c2f9936b17fa276c0d9819f26a2181c2f489cb053e104c0798967079e26e22b0c6211d61156e2fe89f5032a27c433f8699103a156c189819f1ef23dca2adc5fd032a25ec971913113d218844d2812d0ab30d1400190988a971f840e8864e8a8f44bc1c145458cc2229a299c81d25520b5c085806b87d2329c03585408a4317cc280c59b0f7d12768f4849c89fb17cc77d40158bf2311400a44d98732477a25ecca3109112be2f98d671df64e9c255c71f27c5127e7978f108213134c084449d8c4a31ca147cea9051d11ae330846a873317dc1cc43af843a0eba23fc67d0d1d11d60f38f9888ab1154290446b8cb23d3a234c2e70e11119e1e28e3c88c3043c9468fab0fa902064d2808113b5112657d835f165d001e09689b90892001c4dc810f05ae1d743ec846a800f07140e58007144911262ed85f3156a19f42998e7d1f1615c4544800d155904b60968af70892295c2348b2b08c22554557847517fd11862338b750cfa11843af882722221a6a230c461093e2aba230c46908c22caa233c467165611a62248a57054227bc0e590ae88cf04b45e08af6889304b457b86b3068611fc5ba844918be2d6a224c449155e04b457b8c690eba1ee408b846910ea119a23fc47f1656125e34a85fb274d11fe2248aaf025a2bdc0069133038111262308449165511860968af712aa27bc5ba8f7117822d6a224c44916e204b457b83430d662fa41628461045e31c4686834908fe0e14423447f9ad640643148b6d0aae1872230c6b316e618ac62f8b5b1b5200a2224cb75025a2bdc22483491f760544230412d88fe04b424b93af08eb1d743ec8474892f125c24e8aaf06b2071475b821510661dbc936849f9eb627ba24ec1c5060e072c52b82b11d3e3adc3a3929a825b0c545ba812d00164f5c08789ee892f072c52b447f96560d3420389ee88eb27bc235d28d005111a6287802888c3002c33e8699103a1f1c2304467801a2db2230c00d16da4fbc014444d801619f434c88270f160d248fb9085070111263ba8028888f18ac7de4445a1ae104e12b864484e30dd47aa83431a9a4d541384409a7320dea1f7c1ed061e0fba202c5c3090e3a7a1f9c5f5274d0fbe4c18e7f006d0f4e15891f287a3326c69143998732366a1e7c34921e10f367098de687871a2c2f3921e877f31b42cf43bd8ed64eba1d8c69118b102c618980b0875f15ac46f43ad83a23eaa1d5c1d10542382468543998be60f840d6436f86263aba199c10f14310ca615e8a96813314dc0358a0b065202641b78333142615bc2638ae124010cce33c833286df14dc03581c509d20cfe0e88a188667159c6618eed13b10266194853700d6282c1998a19224a026450f83df1ab60b6c2318a1323ce1f243f18a531dee169204cc5fd0a6e01ac1999125143226cc19488871ab63a8c04c846305c608643a843338bea1692194c06b0a6e0ca41998a18865314dc0358a0b0a1a188450f83df1ab60b6c2318a13098e15bc671406b80d6002c18d804723a901ae1998329140a1434035869c866717d427483e503590ca629b850d0d3a207495483290ad60f7c6ad8ea305c61f0c1998a230216218c1d789d68667118c920869d103a1f1c7ba854d0c422842171c00d05c50ca6286869d104a1f642868d5b08f249042c643258b364ee218dc3e523650bde28682f685f313cc069866d1d7d0bde456903307d216fc27d8ebf01a50bc61ec840f238e15f400685a085b722dc2658d3703ca2452156c07b008d0a4639788bf074109fe3318671099e22ca13cc03f1aca0fec86a42718e1e18fa11ec8d313d108ae99c85c6826f170c1e1904a81bf0b1483e40cf957a2ffc53240cd8d0a259a05ec00d068d027e2ce85c8812f4d64860409395f63f645b7408582ae1d0a024ca41069a293a021c685248d007e4a88f64801b007c2b4804303ba0ca4006800104e100362b486b10086007c0ee8ec7001a1c742e18c170c8900362b486b10086007c0ee8ec70cee308419492cb012e11c474180490be60034796858508c2024a006c0c11fea0c2c09a808503da0032024c049032e) (q (ReplayFast.packedGroup 6 0x8940fd85311e2908967938f2908563c82069c03b253a2b1c0148a0700ee08947ad875b0fca043c33a856b1d36090c15682e101a613cc02b86692066460c0dc86c1094e3732170c56b140e043c1e283e9174220a42f681d10b762b5c8c18a6e855b15ac6538d9d152a365c1e283e9084a460c5d0835514dd090e99d898709f508965038f5b0eba1c64087802916fe14ac0a74145828a3eba0dcc1d1055906c60d892cd0861064610f8c2904e50456909801b035103de139804d1d0d025e73f81f7204e42ea01dc1b90d56198c356929d0bf217cc04b858b09ee13cc3e5811510522f7435f857d081e0e7401d8f491d1d025e04b86ad0be617e40dc819103a203dc7ed8f43217e1f2c45c40f79e86261c6b140978d5a17cc2fc812d012e4a7407b8ac513820fec2b9851f22ee313c8c640f78d5a17e40dc80970d56198c94e81ed01ee00dc2c5839d0d7e13ca0dcc6ad0be6090c2fc812d259a4a741128097062e0d144c18d951ef60624170819d03724b1c637431783ba0c5c502928314d90c5e0ee83fb222e01f485c4243812e16541e281910d5a176c6074225844a414418b822304860e8a08ac38f02290f963058dfd0866109c88643cf881e10440179126822b13dc27993571c31025e35685f30d560644356929d012e08fc0ee85db0cc2198c08a8ba115aa15cc0e589212182188c2be8c151771025e0c886ad0bb64a7404b88d9158e2b5451781d107ca2a4c0dc8adb12fe0f3c3ef43e58d521d541e7d1f11d564ec204bc46903a21ab42ed81911f5620fc4b9875d0f721d6c3f2897f08da2fdc1e793b118060d244c181dd14ca0f9404b446d8d5619945378ba708da4a5c7b4861088db0d241ac8c71161511a61e781910d5a2e842b98469231a15f43e591cd23c111a65d085170bf204b21f2c7cb0af90f3e35683cf0bf217cc0ee83e514fa29bc52c81d10a2e42fa1f2c3cf0d5a17cc0ee85db03220f142fc81cb0b7604b485f851717410f3e1a286ab0cc2199432f929d17d236544c182b1090248e417086411212353201dc03b071743040fe8e2c83230e2c0c88d6487171aac085838a862f089482883a483231aac08586630f4a045c18b86ab0cca4a740d788ed17c239fc7fa81f5204e0e7484b801900560e8c1a28edd1f8a4eec315916503220d6451c439d9cfe409c1ce40f78d56197c356929d03da00dc5f08e7f1fea07dc0fa9027016e031c0658019005600bc1d1846d227e088c2c288f70282460c76e80f6862f042c35586630f4a0c5a1c5c6630f490c5e94e8303821e4aaa17ccff5081e0ac418b8db71cca141c72842f196120d3459f42ad839629b20a9c2ad02a64a9469f83e50a1a40cc0d6c5f503590ab62b092f682a71a544c84147832a230c40e85730ae205648988b9c80cf054c03341458592051c156814523510b266c78d8b040e3d9a156c14721d50a8e45190528527145c386424198da16b203cc2bb06063c4200fc01f00f214344e7857312dd07ae1cc853a803f18a44ea862b13ae19040f5847924c2007c30e41eb93aa0084314863d0c56275c320807910a61a940f58cbb252a0204207857d1e0d07ae2b68571223a274203cc02103d61a9c34889b5139e275403c81ed0482274c823912b0a2e143c0408cb31399090601081eb0d4e1a444da89cf13aa01e42ca87810982131c4e689d10f96333c1e2810b181d07ae01080790be6274c2fc808113aa07ac47489cf13ae145c2b983fb05e106363538e170d5906161f482f9159101e603c89d3004206141cc8080830b179c4ea40798bc22752010c9d900f2273c01089d3030a276481981c50a66373a010c9d900f206144e78dcf103a01e401089d1199e042c1d641858132150203cc9cf0d022734296880680d70744502404180f2063431082c922621db495485fd032a09049ee88270f1601044e993af27ae4c9c0e28dc713c63adc6a28215207e2832020c18d0c4217f40ca82c9255244c403c82410cfa0a4c020806b159227244ea810b257a1664315818503f60b5a020c5fd00f2065416492a92262063431082410d2a0a4c189819f00820714870854318964182149c003032a1a541a2909905260714020d2e700810a4e1a2800321320ac48708eb724de150c62582931f5d09064d689a3275e4f5c0e2810b048101e6006818d0c420b2489887b50d2a17f403c89ad055a0d5c4d382a30df621d21abcea307d20b8c6414079801a063431085fd032a0d0c03c8a0d12f615c49ee89fb06d2207c5e0860101820b145ae40798cee1a542fe807901820c3c1588c211b2a260c9249239293a46e203cc5fd032a4f7440d91f124ca003416492a900f2071416b8d650c56360c7bf407986861a54870926f0a86312c03c831308d20ac47d740798d2a046c2fe819525fa01e40f3892a831b17f4758406b832a1a540c6806a859319f42fe81951dad0ab689889aa81b7036c787423d81a613ea0f5c9cd079205b608b80f383a20b5c60784df0eb902060b6808113ea002c07989f3055a04b42cd81eb1a2e312c11e41eb8592276c04089f5001603cc4f981c50cfa4b9c4e592bd0eae0a840f542c982da02044fa80f313e60ab4096859b001601ec4e592e727ae071468b803e82db0204156812d01e627cc4dc830f20ca06bc4f8408181e627cc156812d0b3619dc35785f30716324c0408e751372) (ReplayFast.packedGroup 6 0x26e0fa808d10c2022c044811102e61c9c3db809b122d0236046808f03f6022440587270e5649b438b878910aa043c5438387111a1a4436c8fef0a1a49d444c408d83960a84044808d04a21d343c393d0811f09ec045808f011a202c39487230ff649ec67881f7044a26020fbc27b0116023c0fa82a310161c8c93d8cf10e561e24122829103ee252408b88c70a8e233a151c29104f607d4045808f0112246c67887cf0e5a32bc48881f783f607dc62f4295845e3434638855706923dbc30e427b84f60a461a182910116023440587230e5a4d843ee832111de4a3442e429183ea022c47090690ee21cac51b886084f707ec0fb8fa483f7022c405872324f607ec13d898483f707ec405427ba7de25e213cc691125d0916045808d26c2091448d832111e9091693d808b011e33c210dc7731f7107de5fa8c0c83eb07dc0fa888903ee07d44c2808f145a25e20fac08b03ea086c122886910de4fbc3e7877320d22f0442e4245811e022c678808b0f9e1cb451b421b8076143408b8cec83eb2594439808b043607d447a421b90e6255444b88ce83ef07dc10d85691f81086e10d8f690ad211e482280b524e24702112d20d0aa5086e0478089011a086c4818c8d11f239d445d8a8710b9086e63f808b1ed241a43b8872b146e2154311888283ef022c044821b116a089435a8d090e5a1d3c4b0817303ee4152112c8b50c4618944ce898f00ce49844bc893f078a0fa42a98cff12c1086e10d8d4512c1086e0458089195e07ee391936120d2003448341f78112023460983e9131d07d614a8a36837b0fdc251409d82de1f1404e41ab86d6250a0d4cab503822cba0c9cdef048a07ec0fe8faf1c364b120bece7d142d002600481e082672dbc040901115f504be7b68ef0824b04cc0be41158dde35ec46e40f58c4632a2069cb8b0a4e284a03ccf6d13223c5202bcca707be4cea01fcc3918761b0201ec44f0ef100ee01d803f0bf24a5415a803d035212cc00d921308bd00fe8f9803b81a6064c02b8079253a162c07a803b022a3c541818d65007e0fec0f690cf079e428208ac1cb0df63cd410381fb1b3a49e4794403b8326034c02b858b01ea4a7401d9027071e2f5c1ca8be90ad215f40de40f580764a740ee871f190a500c07a839b107202042f981b081eb4b2c0ee840f253a3fd4642871f280617cc08a40d38326015c94e834503ee04bc07a83d301a609042078ff505620a4408acdff024a212c13c40d38be604bc0fb805707a6064c07a8079253a404ca0185ad074e162c7b480d31fea15f417c80f7810200fc7c08d9c81eb0d1494e821f01ea32140b380f70bee0454353412f825e087c74f412f9ed2064c02b857d068a4a740d58d1b0bee162c09781bd80f200ec94e8faf07363c7492086111d1e20e41fd80770246110c72841ab837a01e494e821b044a07440df81ab11da427c0fa421b9b8e0c0c10d87811ac9086e2638f7e837b4a740de8dc7043617846b241bd868a4a7411281bd03a2409c0df81aa844b01e478b8f150a36490210dcdc70606370c9dd41f79ed20d140c9805700f24a748c186e30afa000c35381f704362a5456b81d11b8d086e10f8455092507de809940303ee087c7c3849283ef2f6c5eb84ff159d064e08d805784360e7c0c98e8b00ae40ca0c9c21b073e01e494e89010ad639e412183d9105208940c9939523063d740e588d10eee09ea0c9c21b105239e403c8081032601f41a2851703ed089603c803b253a0e6c1fe923903f2102c232419381020e7c2b58243044a133c0c991ab1bde2fac2464225807615ac1218ad700f24a74480867509ce4b3465181f508c9086e5e0856b09f613d44b485db0cd2460c1f483c500f24a7401d914d097e333c73c824304360e5c41c801f00fa4ebc3ad87550fca49ec11282a31be62832151c78106aa26ba112c9c106aa268210dc56b19e613d20fbd0990cd22f5c4ba8986828b08541914115868a19846d2922702ce02541d08d810e824de203cc079055a01e408a83d303b9045603c81450bf247cc0728114828b4a7401d807903ee0894151839b043639e40a2421b9a22240410d422591da4a520fbc079253a0ab41128be103ea3fd40fb9027003202dc39f80a4855b17dc2a286a6844b089450d82a3a3e601e2112c21f00f208940a2893100a21da20a2c03b253a046c0a289bd140e28144fb81ed03a2045c782414590720e6c0a242258076087c94e867526e2500c9b68017005a02d406480a511ee4cbc1a282911b7a116a0dec2c917c209aa069c2b103b901e601d929d0052034c15189bd0d1a07b41568079037a08943bc92cd050d089694e803b054626f4069868d03da0ab403c81bd00520bdc1f28987044906f61a489bd17c206f484b831685ef0a8c94e89bd055a3c443ad87f10fca034c0f680290bce0f142db8a0505ee419429a8a0885ef4cec014836305ee36342138f2285ef046c27882f686c73ca41f4811a855b034c94e82a3137a07b4014810b022e27dc1568363081e4b347d04363a53a00ec4de8029048a2f840de8e7f212e0d8c18bc359003d0b865e0801e855b4cec3a380830ef213dc05a80e31e662d7a151c10f005201dc01d929d05460ab41cf81f50a623fbc6ee871507364aa48a98fae855b01dc2988d9c854700a41c7933b0e8e020c4c38c850ef202dc07181f70546))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c006822f04f507ae0f5808706562d02124c0871ed62d020f5c087168219d40a681d10ad6330c9bd8b0a8367011c09a8675010e2d0456382bb029a0cac2b58cc316160d2c382414d94de021c5a082a10e3605345d08c4714dd053653781eb140e021c5a08a6f054217cc1c387850f121c5c3ec8399005206cc29880771fde337c0a6810b1736048c27e800d0a76477c1ba91391b2507ae15f8134810f0fbc0438ba1049207ac01d408787de2dfc12480870bb63e0c56382870076143450391ed0b5638f21f7c249010e176c7c18ac7007614dc5038029021e3d6c781875c810f021c12483ef086229bc1a2889e88630924503803b0a6e00a414388f107ef1d7438c810f1fdd0fbe1248087050e00ec2868b7f07de29bc2268ba10b3617cc233925a87df021c1a283f717422dfc1a282490cea424c1f78b9b010a2c2a1fbcb7f050e092401d850d0cea074484982f71735021e5d383f7010e23a45d04087810e09221fbcba7050e216453743ef8492255456383410076143433a889f20e62dfc5cd8117093d0f0e45e8210850f092415d82bd158e25545854249826a0f0c5d0824907de2b1c23f90050ebe209c34d828711890fbe12483c3174204d41f7800b0c2239f450343ef9a8a0afc5374249849204d21e1c135008e060c40e92a90fc2002c0e893af12fe2c2c03d8ba686572dfc08b88c7158e4274056801d14de1e0c5858383058a0d247db8d2302a22e9c310832a857f09241f491b3057e0c3456342bf849215ac1f48183103a4aa489887c3174e166c9308da7173509264bd8b7e848b0c2484a406d8c421f6a002c249000a2cec0368b30800b001459a81d1048900161248b37000a2ce42cc8f37057e21043f78399164a0f0c59842498ae62cc2002c00509b22a6a002cd05038a2cdc00285e707322c92002c245166a17cc16c8b37208e07b45988573049244b459c8fe50009091659b85e1166e16541228a9b109e2ce44268625148a3a9c3ad87550fe21d84346928520ea0d24974910887cb1884407424587ca2ce43108b37246209121f2cb3707ca0d9c52243e587ca0fbc41f927d1f550f961f289dc87df2cdc691800d0692406459943e595c60af493e82d30eba1f649468b3086430c2c19043d991a6299a1e7cc85267617221d7c8db0307002c9ee40898112060a1d3c0891c1d0e8e04492fa87430224368439d81121b4a1c2c08926250046044801086d702249b2436581121b721b1cfb500f10d568f786ee867f21ac03c800b02a6463a191c0b925a2391a190c08b02690c6e33b8c3e862f4ac417cc10f00f10bde08b8f2f05a9086e10d883283e307c46f942b585422cf202bc98700ad0ab67519492854700ec6aa4291a0d62d32143c31b0d31094653081171f4508ee4bd8b8884731a6440e92a90432347c16b42198d32207495493af04322bfa112c9f91572225c5bd4219822e309a0c2c1130bb9051630a848c81eb14f411c408b835e2b2a00ac11d16661a4493a850d0c5e005203cc18500f2287c04589e71782051450c81350b3218ac2ac89b3043203d20a2c079143e18840c2808b13ce2f0400f82bd102a1ad43a6875f0ee625144d983451dda351415881c514260514135418580f2287c0c289b30c463db47fe41859eda280403c8a1f0116279c1a28185038a0b5c3ae875f0f721ad43108a190cee000c0d686c1189615a443a8a12830b3db403c8a1f044a28643108184844b022c4f3834502363db40018ec721c23adc74f80810a86312c93784871bda0a1c23a8d9c80f301e419f8079038a022c4f3859b035a23ec6408d17010230cc7c3854303963a444d98345056248dc0c940798116279c11289b300f20084006807b1782284c4e38a010d120aec753892109861d543ae86250ffe1ee450c859304a23db443a4079844a26cc3578315275e1d6c3aa875f0fca49ec11d856908f204d40e68a1924c23b1c0d6874b07d2046c2a1807884770c544d98a1324fe163c50086b50c4a28640ab859b0aa2345c2319322844b022c4f386af11160d14602909914262804112801f275e1d5493d858e844b022c4f3807b026a0fbc4e341fb839a04d2045c1fb143e022c50c8621044a284c11d8185021607d47bc9259141506160e88e98811707ec1bf812f06fe067c2b5818507d22b2404c898701024dfc04542458bc2142a0fdc24503f6007a122c245140215ac33c8cc313660a4450c91250c4a380474c810b03ea20aa148c56b06fe166c1f4889b26fe02044c5819f011509161128a1306fe130c08b82451432427405689b30f060d0c11781350b2a215c4e382c504f7253453b85b120262fea122c24509ae166c128c89b1895091608b82251426127c43a89c70f760b143c5875f05ae07142d881cb136504be189812e84770dfc50089910a7a067c08d8cb4844b07ec006802083f7339c4238dbf141504be08d819f025d06b687083e1035907de638822f06920e146f441f5813224c20b9c5770b1904463118de48113204440e8088813708ec0e282d702160eba044c0891fae154a047cc2305c502360ed8365058a0d04158828524723534320408b8626429a044c1f5011a2184087808d03ea026c4888861011e224c0fd808b011205cc39387290e2e1d340888c1d123a32cc7f7890c822302340fa809b1222023c44981fb0c46189449185211239) (q (ReplayFast.packedGroup 6 0x188c50b410794a2234a080c53f269903ee5d590a5195503de68b856b1b6a0fa43f340df8d0619fc7b18ab1019b14a446940bd832a1bec4e193ba81771ac433b80bd2511000e1cc80bb095e000a05dc00300d314ec01d4003982217cc6a585f301be1a44353850d000606dc60892d70b8a0a7c33b80bb02ce1c7c965813b060a0d246a793150c7a4b1c35986290b36324c60f80690ce60f1425f81b3019a00143d984da8177304400191610175037e2f980df0256496a06fc5f307c20fa412240bb8be634142ff4003800602ec04986610732474a05dc3990126001c0c687bf0a7501a6357939905e9000e049800318be0fa42e5856b02110116049936b0eca001c007830b0182024c33b837525da34b40228693092200dc09a837525da01148b188710b9e4592007c00f001a15f2007c00f0126171c03482410686024c11585c708263a52034c00700d2024c007822b0b8e3d54a4e824101764ad432140bb8176344c138406980d2024c007925b0d66001c33b82c501be03ec1ee83b5076e473c17982ed0a720f3c07b40fb86e20b1447180930456171c1a186b3000e19dc8258115067a041c08080fb239e423409881a1032a054c493918e82630acc963826504dd045604984130b8d03de0cf833e81bf0b14049800f088a171a034c89b001f024c337800f21ae104c870866f001e435c113859d0cc219b43598093000e19dc48280df00d221fc95940df800e030400680de80d3001c1a1935501264dac07b8135081e0d0c03491e3060a4cb4185832125be06a207bc017077d003e000800701ee3d5408a80b90cee330c06586610cde19b41a186b301264dac482800f06260dbc0cc8fad002e48f490984130efd003e33080930d4e0e648ef84eb0b96076405c92130cc2024c35386770cda032c48280c9000e068c2ce91df1d4213ac0078e8f201504561a1866f26aa1984336809326d6001c7c2856502c231dc1eb91df06dd03de2ff8093822a03dc04985c30262095c12f814d828a1902098c0f70006024c2df86770c3620f431d86c1090a09ba08ac0930b861afc084c269092503de0a685f3000e024c08a80f70b86075c0ec85f5035615a473993bf02623b844c58e1f215a0424189811b01e904262b4810b02123974153810b033e4eec8c380408357053433e85f30126071408a8183103a4aa407b881b23e21f1c2fa85db03560ebc16882d7043219449dd85711b0618042a641ab83ae0874046d193011903de08a814d000617d42f9800706860b14124815301ee3b6418d8538829b045400180930b86075c2fa85f3000e05341a1800d058a0c6c19b81ab189614e4124857d265a1b0c73291290402455c15592cf091905362f981350bea176c0a68afb1646085c587414d8be604d400385f50bb605345978b57042e2d1211ec685088d05360498133838a4dea08ac5f3000e024c0e28ff5061600dc08a8133018204d40f68aa7152e0af49768758826704540998007029a024a099c0070bea024c0ec81d7022a04cc2f981c50bb619fc34c881d04f6170c92e82870ad6150411e4287a5524ebc4698a8a84f71434292852f1d16001455486e515e104ce04985c324c2001c08a8ff50be60c2c01b81c50bea04d4769813304f60aec1944133800e17cc049830b0b86498408a85bf0bea15ac0cf83cf02664dfc8534115800e102408a82b9001a0d0c0498ff50be6001c1858037000607142fa80c1026a3b4c18d827b835e3d7c17b8ac0822b0d0c2f98007000619dc9aa837b01820452124c2b32619068636181a106c506ae00682e3000211bc7cd857e822b30fc09740f78686483c4049105034221f41b8833881e30acc6b740938bea17cc0498c4b0a82001c69440938bea17cc90b408d8a823f32003c2b10c82001c9d3808d0492024c15780a104b2201474f40938cee0d1400186c1000e3aa49d385f5011a0aa42ac80930562190473a81ab00fe10144c1828501e20ff4362922503e6312c31980f681270ac43208629000e4e9c2fa808d1cea09241a28677019602e431a84b30006156415486c100fe101407881151aee3adc0e2809324721504625828511ce0bac07b409393061b7c1a491eb0125001e00393a6826f14bc2918b8a800f31bc2f9830f000e0ac409b827b052e0fcc12483450cee260c6ca8f5703120df4610832f1b56353425984050dbe3f843a38e9e800f18a409b8ded0be6176c1f985a7000e0a1c4c18037069207b48fb8134850f17cc187427b852e48fc31c413787e60ac43208d6104920ac433b93a7068a09bc00186410d82121441e831904f6059475b85f31d5242ac09b829d067a0df213dc2b10cee4e9c1a2826f0006190412486c1090a20f418c8eb70b7e17cc855829d06fa0b3419e8bf125c909261a289ea81ef046c07b41eb83062074954800b162637dc9eb9393038a042c6da8b868367359408d9002829b0714043814d15462a4c9d7875523e236fa0a6c1c5010e053457593af0eaa47c4766414d810e0714753875523e23142043c1b316fe021c2938a06810f06cc5bf8117010e15a43f98b9a810f021c5d0814d03662dfc08b867719862c2c9de8f770eba2e6c39587b90fb2137425f8310836706cc5858249140d06ce932814c810f06cc0f581350306209c3c5881d2552021c5a085a7029a3ab40e888770c420b445858ba70572) (ReplayFast.packedGroup 6 0x4dc08a816b02fe2b4c5d88b8b0576060453d80ad0fda31bc6d881348303045c31281d3245e0b520bfc16b026e011c4bd8b8482d704dc0b58047159a2eb492e93dd0302071440e8eb70eda2f0410a817e830329d433e925d27ba4b8c40e82470eda2f040bfc31d162105ae09b811515a62ec40b58345176205fc67a8bb682ff0f0493683e482d7045453d81a115a504de08a816b15a60aec0038a7b026e2f0458b813506b2122c5db906519ea3b4c0d78389072e40da09bc115000e29ec5698b8b00ce1a240148137022e2b4c15d8f1103c638f40e5875b0eba188c1e2873b0fe21ee45db84dd192604d4769864d0bb6084420e85d882d719f40038067005205ac0ca817f05764974186818082ff06545158ad10a5e31d20b5c00700ce04542cd816b17820fa437c91b3061a2a3a0b5c029112a336440e87b502d6176c0bf82bb24ba06060e5825082ff256455c416b80522254649818d078a138455c415f99261204964411582be04540148ac314060fdc7ad415f8076045429d815f021e15cc4df8a0f057607b416f835905c1057e0af89bf1e221d548f88ecd003e15ac7e0415f80761434091c5730d0e225c94692670faa0d2439292a902de05d416993bd02a2093c15c8a8f1f6e28aa08ac3d3007614dc286811502463dfc1128cab121e072c515412396f6280c0c28d7e822b18bc92092eb14d64274071c003173100fe16c8047007e2cfc48f80c12346001428c8dcf1fce206c412810b0fb223945a3822d24e62ba202fc5a3005608cc16581150f46204a026c5a30056006484f8647068d00fe1a7804d053e00fc77291f6809b0d3c34190a9007f176c31e86290bb60d3c341816a8073017c01c86770d7a00fc02681dd07ea06d4913403f807e038c33a86791ed900fe33c811b007e1af40bf827301c619dc33a81d881c700e409180e30d760822091c62902be15b41b481230cea077a0bfc21f0071057e33a86790a7a32b2091c03f0246191401c86750cf2115c4c88d3c8247048c6b08d32824734e40148123082e34ba091c0390d7619dc33c804f07e20ecc3a3848e80c310ac0144039807e00e433a8679132214f45f78cf70402348202fc03f0c8100e60918039082a01842b6803f0d7a191432085db053618a48068ded04d6057c5e78cd7198a334c6b98cc11992017c24c827705de0ba462a8ccd02fe0e820afc6770cea0da44af4123807e190433b887110f216b40af4061807e048c03081f70cea12546908d3d18d60c3c177820119ed048e0fb86750cf214f45f7403983ee00fc32086750cf235840cd80290cea19e429f803880c307dc01f86410c8a176c33b806120260a6c0c081230cea19e45c1803f1aa2045c5e28c35040230ba091c6770cf2048c4698b7c8247048c314915d0caa19741a48305008d060601f86410cee01842d68871053606045f98d25040233e20c0c507007e34545f2820119dd01860fb803f0c8218a433b86bd0cea01840af8ded10f209ac0c0895f10ce141c68a820717c9060666e850719a5018601f86450cea19dc2fd806103ee190435e815f1bda21e413581fb08a207f45e78cd719ba33146608cd319a234740c0849b210e4cfc2d741fd8cee06e20fdc03f19b507de33a86791321057e0fb827502be2f3a0fbc03f17b233140fe8ce4833714fc5f7403f807e1aec9ba40e79532301a01fc6550cba07ec07381f707360e4c01f82fd05fe0a3416e813a81cf039c57a819a8413087c47f849283f719e433a853d132232c20fbc0c9018e195432e839b07260a0c17f803e83bf002c187403f8d7619dc35e86750cf2046c01f41d992be30aa01fc77d007d075e0e881d6825b045c3f94081858a07da039c117015500a6040802900e604b40e8846080e7000c03941a58b2a0d64161868503da17840d282df0ec61d9c70587f10a0617620ebc10f1d31023610e938d011906de2a088ac8357054c90541a997d634ac744407380e6194c014418d8b36171c0e28c4b0ff901ce03981a9035631040a8818d16de02040d9c10f132506ae0d48b2f00e60b140c68b6f127606ac0d9812d0ae206dc5bc8621044220dc35a882d252205441a9878b1a060e9c1c341b7a57607da0d9c07303520b140c68b6f001e4dcc2b881f683572974597818d16de24ec2b881ab025a072c9e8878325521f1c47882d70ca2045c1f3820916c106ae31281d3188e20dc94881df0f060d4c3258387074e3fca0d4c07303560d0c35981a921322d820d4c1a9031a2dbc55a812d09861e0409a41ab94ba06a40968ab503430aec0d088f083532ad4039818d16de068c52e8335057606a4344857111e21d548f8927b17821b245b086291a0e216a0d4ca5d16f2188c49041a3800e102402240738346297457d818d16de06a40038b2f02ae01ca0d4c18d025a2bec5b780291cd2355c8154025804a18a4673914083472bec0c68b6f0346072c98d81570eaa31ec681923312522de20d1c12d0c4a074c776418d8346063452e81cb001a2bec9d78eed0eaa188c8f88b79243640bc01441a3831a297409681d3001a2bec9d781a18eb61f940fd418d801a2bec0c6812d03420a7c1588b2f03a229520d0c00d0342063457d82bd16f204b432285db1d690636006800703190686147800d031b11240144161823a14ea098c00316f904ae2d59136822b0b2c7ea4109935a))) (q (ReplayFast.packedGroup 6 0x4e3c8dc8e171c29048e44383df0ad6087c2728254820f19c470f80510e65026e26592a10136030c752816281bf0b8c6ad40d58dfe04ec26784f8819f238c691822f07a2317472f40c583a23df205dce11005102b62b48014808b02c434a80ad008a041c0148895032a19f434b8959103a4aa406780bb157e44c451340bb90461fc440e92a9032a07b47f38bff12b62712056c0b10d2a166c05d80070126068c92d830b06ea02b461991630b0e45ea05dc0bb018a041c9308015005222542ed80df01aa1a5a062c1070052225405d85db01be1a5c41287d9018a045666f8014818b02c405d859b1866170c8328695020e00a423c8d591eca497c31d8747032502ee01c80b11926166c35781070052225461980c50c5202ec322817902be12f205dc67d01761a6c00a8111903647c46c140c58b3608ac0628c80820f02c408a8111020e166c68b92cb1f86170c34a856b131600a418785411db504560588107022a15ac564931126c5045606092c72371044601c80b107ba041c6b38ef90e3e1404088866d0cce19847428ac882231efc058410781621a5402280930a01034e40d91f101824ec4460834925d222aa058c02901a6011c2978cd9103a4aa46e3894b0161038e01c8c2081a7011c069801524a2336406ac8250fb2337a069c04724a2336440e92a901a64ef47f3800d1521034e26585670216381c27a40b19e222aea056c0290bce00a42f781348137065c0c7855e811f1b7c014405d84863944733840f01da0eea020c531005100f61e48028803b00e46614015807a0104047819f00ba000c00a8a0d03a200747bf83b10052283c2b5857d24823a6c40b8a02803b007474c82d7003e188431292a9142226ac3c18546802b0104047805d01360054014810f03a2480c7f7401580820174047803d0136043c348819f0bf2316493a8015023614340e88f4702563c0204dc10f003a1a4400180d5058a026c7f7802918b2038c9758b848137043c38a87190e4a1f6c3c48a3702ea09341c1815109aa29d2047c08f137e2b0c087851b0245023e02e8c192482070202ec03d13c200f40208003168e01745a5862103ad017601e89e1007a017454f88971679017601e804116921abc0018b4703a20d9c524805d15ce0b1411783430cae34344a68c5f00be05940028b292026045c2e28ee880bb000c5a381d1275e1d743ec8b3d251a2782020c03d00ba2d34047809b168e01048d88183149220749548b3d015a21dc57340ad808228c4691409b807a25ec002859b064a345c01481c50a5e336440e881b25521ef41688b3d187a19449518b48811f00f44bd800501822d2c0ca8183103a1f6c898862114922d1c04983571ace2a940e2823880bb023c02e8b8b022e02ac5cf405d815a026c047805d162e0c9401480d305f2231c56980b114f62e7c996824d0a2e05d439c858c81a72e7c28b80a6813702b4047805d162e00f45db800f14f6188c04d40ad811e2ec40568bb70c42034c81e8b8a81a7023c01e80ad17622edc310829100ba2c5c932924a815b023c5d8805d162e02b453d80b115a639dc5cf40b1858a432c5cf40ad811e00f4312809b85420a42047c05d011e026c05680410306209c3c588250fb20e0c1a48d231a322e648d88a6a815b01040c188250fb23464583409b811e017404d897b15fe0c94014852f1ba220943ec920b160d026e047803d015a0c94014852f1ba2207441292a90fb2026c1f491b30cfa163495e920b056a0562056c08f0b36169c2fe889b005214bc6e88f9f104a209c3ec878b12f60e0c2c68591128e0d4425d808927a2189a047c05d015a02c4007808f06ae08ec01e80c1030620744bd913124c62982058c03d0182060c40e8b1512f644c457f8a3d07d22b2404980b124b502b601e80c1030620743ed8195015a18840a98cbf121502b601e80c1030620943ec81ab17310176099805d06be2e7a02ec05d253236149ee405d808236140c14041807a00fc0238acc807b02b401e805d0016010408a80d3008200f402e80ad030620742b987db000e18845cc40d3807204440208345015a00f402e8183103a4aa40838cbf01a634c42b5862e822b10041b44111820e02b46208151007a01740c1881d0e4a15cc51b8a02820f02b401e805d00160da43148c6f008302b401e805d030620943ec800b020e054c0a3911f1cfa0102083c0ad00f6041c01e805d022229d47608a3c822302b401e805d030620943ec90ef1a322e62083c0ad00f600f402e867d0016166c03381110432072c0838a60822300a41f4856b007a017429780ad0306206c3de881d25521be40f587c319222c1a06ac0031621034e2b99393160d00f601e803b02c202b201ec0ad1f060c1c01d8c37000615f401e8a0f141a49046a0836724d626aa01ec57d0052043c06981bf00ee074401e89871052379a069c0291e8a13b427789871d3645bc716841d22f100f66c8803d1f0e3f7a02ec1151762017458b82bd02220d1405682d9056201e40878bf9277a18843ae8bb70e321cac3ec8c8b19ea05bc0ba928d02f60d6c06981550b2216340a5849b01aa0daa08ac0070221017608880ad188205440038bb100f20744087805d05ad04460568a7b026a045403d8c99176e085408881cb0ff201e493685b2822b2c5c08a8bb100ce00a47f88078822b04d447e8a7a815b) (q (ReplayFast.packedGroup 6 0x4f74413878b104a1f6401086951a322c249938022826f06549ee881b23e200846c181770c5231bc0a482f0822b06549ee881b23e2207c33e8343022a0b1400680151b062d7430092e2822b06549ee881b23e203040068a210029044600580d481eb15ac1f48ac9031634dc6d3801481ab019c02240479a6e0052010c047030620943ec81110052008409b800d00db225408a40219e1a008407a8047030620749548b0d277a043c5044021808e060c40e87b5022200a48fd80210ad21ac407a88270296158406a806d02164f0a06acb0319ce0354002406d8042011c0c1881d001605a469b4021822200a40238183103a4aa440d801500424ebc03681590b522cb2036c021008e060c40e92a9277a043c07a806d141100860e880470306207434a802082cb0d0c162800d045e204c68640f582ca03d409bc69502ca0c4c088856b1d463ce420780290a823d22067c8e3045e0f4406784cd244204da0b2c1110296169c24b41118026011c0a5816501ea0a3c1588641002a18a4088818281eb011c0a580f524fa039c1a4834d1a463b9a07ac11b0d2a0c4c07a4169878a152a0b2c013008e060c40e88230016052c0b2838d27760eb20b2c0130d2a011c0058313229e067c08d862127763bc2073c183103647c400591eb255e05dc31480e680433eac087802082c71e8c4548014820719a408141618aba0052061c0c30029056634092d28297011c0c1881d255221dc02381832362052c41287d91a3228ea0a5c00d2362056400a8047030620743ed801325b600a402381830c4205840a589a882c3060c40e810f0759052e40d87bd23e220743e388b10af2052c14492ae82b3011c0c1881d0016382437d93c282ab04b4297858c8297131c76792a3037a4792096c5710029039e97c8014813b14440144071813a2c740388078813b003404e8b53002a2f045c880e7025902760a58333174a056400a8db31cee2b643438155013a02ac0a88b911f76004c1a4815f99aa00a20acc00d02ab0dfc58e88af080e2862038c2bd021e0b4c3ae87d90f721cac8088a37002a05445d28ef50a3601c4061414b906a052c3c192a906660b5a0a5d3d11501052640e881b0f8e1f6c8f891e70c02300a0a3d16f22d215247fc413980060772093cdc50a92390a08fcda31b2d035e473845b005103461ce879480bf049c06b8a9d01a2021c59f891906ce23a45238b43023e00341a1822f00be15f426691d9129a2ca43d5813788e618d425b40d7824e2cfc48983c10eb61d543f2873b0fe21d8404381cd0d1207442f081ed1cae4a14108820f04fa18c41b080d706c904ce0e9849c824f000c011412383060112011cb450046277a08fcae5023e005480889de823f074457293af0eb61f940438e1d0b6d008e34a8023000a145408f4023802600a4022851d0016043c01181c5020e074459f41078d2a485a01cc039059d040e01c8d6881ff00e448240fd807238fa07cc039024d037e01c813881b300e408140d5807248ea051c039256d026e01c8280813300e45464091807248b2045c0390d81014601c8672802739e40d680130116011c7758051254a00541ef856b01fe1a6c048881c811701e40098051002a356c2318135061e4034516808a81231f1c24484630a9a4794328898d1409014602883df05b50146443809100260f7c69b85f500a200e4358869301f9024626583df1a6e15ac443821f08ba0ee40f2856280270f7c2b58091270a221c10f8255029211742ed80990a6e143405184890126035400983d503c2042c0f280f901b20c4c0cf905901be11c40068aed0136031c9b740df8afa418c99681bf1dbe0ada06cc0391a8a31bc61082591d6d03560488887043e0f7c2b58255013214dc051848900560e7c8488d370cd249541cf802b1d46087c2b58313033e09fc7da813b0192524c05282670245029601c8d3081230f7c0488d37110e07949708aec8123029475188871ab6524c05c9311007215ac05288871ab63a8ca4980c901220f7c06a81071cf2036427c86630cd2037c099864112da103417f413386260a6206cc0d9014a356c31d923f0559036606c821f110d036605283df08ba49146ad40a587be15ac4438489043e02941dc845c814b00e42b583df028e13ec22585db014a13e4336861b099e1434443821f026e04cc03d86af002a1054192863b1a6207740b4857d029600640f98d69072e03620a5c1dd043e3b7406c4147910e079410f83df0ad6122402883b908b63b2c2be845d0bb614349ce80a5026e005420a8c8f21221c7c19280d981b2257c2b8890a826f0f7c2b5848908ee235c0a38974826700e405283df0ad6221c10f86af026604dc27c81f5062635a40e18e34826f02941ef856b091211dc443821f026e051e3368ecb10e2186a09bc039110e4e7402883df0ad64e142448477020e087c35781470c260a2c33981371c2e048a0a3cfc50c3603e4189846a826f019c0ee41338ad61abc09540d9a0364094814902d1b9a408c7e8901d04ee0ea406c86d6825700e49294123a03e374c1039048814b029409180390ad60f7c27c88d709121854357807b114235a42068640824715ac1ef84f911ae122430a93850246004c74e81a70c81048e01c86af03761ea2052c03907be15ac24486170c2a4e144438477020e1abc0918673191e01440528ded043e) (ReplayFast.packedGroup 6 0xa200ac55f002905ae2b1801482d3159400a416388f200520acc47d002905562ab801482a7134400a414d89a600520a5c56700290516358801482231a1c306405580320152084c50f196d037606e8322820324bc4a740f1a2e235b2067c54f0f9e1f343b988451ec1012603180490112339c42393b1004502f606682bd18963b42055c029033e4cec80a40a58236067c6e38efc8143416c352907a80b7016c005409f836200a2048c093165101660ee802900b23e1c7da807d079901d60ee85e880130244004405b8bc204a2029d265000e04ba006c34301e2033c0b84007801a0ac40038326801b016c006802100ea014c1148345056248dc0c8801302360404164405b85620034010805304be027c02d814c813f014c12f80071cd9014e0068021068a029475482b1000e09bc1358053090a404c6dc4075856219040068021000e0abc05080ab02890036003800b068a0ac432286410bb618a400682af00ea03c2006c2b10c82027c064923f096a02f4006903a817b027c06482b10c8202f41a48007001619142ed838d0c5204a4421868502121b3a05ec19d050902ae1f18e6c813f0ac432085fd293a0a1418c819c80eb08541254067852600a2010c02100ea49940554021804202f4058806680eb02ac03a80130bbd01d601080bd00ea02ac890810b1592041c053809e81630d342038078815702c408880ab013d01c641f86cc8017002c038412f801604ba0a4c00b257101e600580788093002c024413580164102096c00b08f504a600581348247002c4af411580164652088c00b21490426005932c820f002c5de410180163db207dc00b25d903de005883081eb002c98c40e78016249206ac00b1705034e0058aca819b002c58740c180162bba05ec00b16ad02c60058b96813f002c5d5408d801629a2044c00b149d01d60058a8480cf002c591406380162902022c00b160900fe0058a328047002c53940218016008c5918021062e0052011c00b17822e5c07d800b15be008400a8c4102a206cc03c40218d62052400580211646002c03c82bd021e0b4c3ae87d9251a2eaa010c00b004231040a88a8500f2043c51b860f0e4d00860058bc1172e429456f8a85001a005484e849f00e2019c8a2401187b6027a007c4cb0029002e00780110b36226c008800b012600440058007005217bc00780110a02225434a810080230084011801117422b142f28feb008a01d2008c00b0022100446040238022008c0078a5b0015008e008800f030620743da92a900f600840118b011b8e4ef2011c02104c64e4c58440118022060c41287d90042008c01f8d19167d00fe0c188250fb200846c28d191611008e00780110016348c1a48343058a08bc0c188270f16206c8f8802122d647ac0318629213e2ca414f8381167e061c14a80a48023008401f800b158a034c0108fd715a9002e00581dd0022008c0e580210d2a046c6e382d71e121d7c1878827030501d608b8b7c80470044005802114fa298c2f288d30a2629b2008c00b0042004c091881d255200440118a3f277a4ebc087807c8047004c34a85fb105600a42b5802117823ce41898c0b1359004600581dd0026048c40e92a90d2a17ec4158021001e072c98d90c305ae00445e083128023042c4b18013005204a458c90d307f62c22005c0110396003c06a8183103a4aa4168865100160b5c40d91f10f8e08d403381290052166c34a80230a72369c0b180151bda0db423c856924364c8c822863b091e03740c940238216003c2cd80f51a2d002e0078011039603540c1881d25520b5c08580230b361a5400583e9124e329a005c1cb0306207495482d10c960b5c005811725b20012011c00f03b60352008c023001e166c06a818300f6207495487c70022345c2b583e9264649843e1812d08c6153400a40118046003c06a807b0306207c0338029022217f4010880f0db61f4444a8183104a1f6441187a1103a4aa400780cd266a299444e8a390aea039c0b992e7039e0d6c0e38011070a0fe425d80750881008e088800f0b36226c01493dd104a1f6401183e924c20552011d3dd104e1e2c41287d9001e17f4010869521ea25645328a45113a19fc2c68383257a453c2c88351054a0224313400f811a02c40078023000e02f40c1881d255202340118ac901ee042c8a9408d811a02f60078023000e0352046c00f0046060c40e92a9011a072c16b800700ce00a444a80bc811b008c00780070306207495481950d2a019c01490f507b2030404693930052060c41187f114ca3c6c52f40c18046003c0038183103a1c94620815112f628dc4d3408d820e1f6a036c0130119003e0118115001e1a5403680930212003c0a580c1030620943ec897b1a322bf20a5c023022a003c03680930182060c413878b103a4aa49c9862d000901b6060818300ce00a40368107103a4aa49c98d850009041e0ca80cd1472188c581406d8182060c40e92a91592042c16b81c5020d003e011800f0182060c41287d900ce00341ab806d005104561d780c08213004c0db404580260112058c0230026132c7038fcc804704540588183104a1c64014815300460654010914f0212043c63c41378af206e208ac013004606540a98eb111a62502011c021004606545d1857302f9008e08a8137002a1ac40ca802302930d142b4808a8047)))) (q (q (ReplayFast.packedGroup 6 0x1ec0c8817f1c9101ee730817b236901e60e090090326074a036c193033646b2014c18f1c4a063c014917a80cf044c0c2825a80a7001c01b85f922c6079c0ff82030c0642dc0b3913a808715cc043403f9c42457c0ca818d22b64b348ac40319c4242dc103913a805306448ba40238bf2001a010d1c323ae065473040118006001a005c0070cc61a9c003803b033e176c02080a103be066c8444007800e002c0368010800f001c01180110026022402f8031025215e41188171008600a40104023804600c6005801107d2075c0a58145000e0d5c0954023801600441f480230ae20a84890810b070e329c3c4850d1b0d00a60058011000e004c879831322f1008e00880230d0e15e40098129036605bc3eb87c100f500965f58062801700c400880290ae2004c012800b007e05bc0d98fdd1d9d00fe0118625089a25ac0c592908063014c018803f00ce0d340664067802200a42b88013004a131c343816f1bb206ca01fc011005215c40098025000e017c41080c1098e1a1c0f885088063001c02980290062017c87180c08063014c00880290ae2004c01f8031019900fe343815e8053019c008802924ca15ac083816324e200fa033c0110052499400780130ad6002c02485b9004501260b780a68053001c00880130ad600940248149018203340b781b30d0e1f543eb87dd25521e7c3e0878b0a1238ec1c387c305a220ac1e282070051012602480070022003c009856b001602141a480fb069a0d741ad80e700be019c0108163007e01e40b5810500e2048431a82a7008e123c30e861904c2254433092370609019e34382bd0b2e18840338eed1d2e47f40d381a30392075408684c9074502160059373002202140a889970ee6211c35a86cd0c4215b401f8020809300442b5800b0022003c00385b90091016e8ff8d34804b016c01280110026002c226808d0045009602980110026024c05780070022004c0948171004a017a057c0af0022004c003834d011a017a057c0110026014c049c0cd011b05c409440858022003c2b580c302d615b40b1934f0c42008203cc56b001e058c057803f82c6018a003c007007e12ac03c403f807e0044274921680f3004401f80791b6901ee0b8858280f3004401f80790b8617d42a08ca680f300fc77d801080c7003c0b0403f801604a42f0812900f201ec0088007001618945e08023007e0694031407b80f2004400380130252002c2ca81230b6a1fa43af81dd0bf604a488a90d302e23a9c0694079800e0774091812900161654046807b010a17ec415815d21a601e40b88023021e18945c9408d800e0774091808500f2008409485fb105601dc3158df521ce4b1c041408580260042038c0c7253d01162b880ac802304bc003801100e2072c02281c680e304bc0038011101e1f6c40a8e9924da20fc3fd8071026a2ffc4788341025a0ae403d81d9004101c60088eed02b1011611b80228063055c03840118022002c3128031010a014c066807300890216003805302520214058805e810b004400586210042021407a89b721c60f140eb4085857a13048de93928023023404280bd016602140468011004202f404990e10252071448780f7047a056205ec0cd01aa3b8c02f4093812602ce022835f0009024e08b8bf70f6a1f540d9408d810a00440108623000e018c011808d026a02ca042c0110042188c0298031811a01cc011401186ee14e46258093010a00442078031029a312c094811502e202f408b807b093e034a018c59b02c6187c11980ad27321abc045832d03ae0fb4018414d8ae208c48e3408586ee312c049859b010a01140e380d5029a355c34385730eaa06d43de84bf022a1422042c09302521a141bb8c4b0b36054c0668085126a058c1e293230b91054e0b88153026a05642b9931b04a624f20a9c90f0166072c03140bd8046017c08b91208127166c049837724b6014c90485c7189614e409483c5038a060c8e4811502e202f20a6d3af02b20b5a018c15302d6053401841439bce3e240a18f08837b016463b88ca828f06f40a381931c4d079601d86a5043e3d344c3808310a635e405a83a5002e257446541e3832a41e20efc9531bb606846eb41b7837a389c0cd91791ff615248b9418f836e063c0d58e28836f06dc71741db83b6388c0cd916683b706b40c98e2483b3325409441d7815a058c24441d3a02e476c2a491d0839f074410941cd9cb2152473040cf82ea3892038c571019e0c7c324807082b3045c0224133822604ca008d2cb0021054e0a9815902d506f60de917e817f032405c80bf2409071e0e5808c838742e46f3819b21790706735843d1b9506fe0df90792116063c6ed41bf837e066c0d58de0837f375c0c8907e837b46242a48ffe83772f340d58bd4820b05840b58105127105860a58160836f066c8c541b582c602b47e5816b02c200ac49c41b38ae605bc2c6400182c600020d8c415080500a621f8028835b105c01441ab884200a20d3c4bb0051068e25c80288343107c014419d883a00a20cdc423005106562138028832710bc0144191887600a20c7c429005106362198028831710dc0144187884a00a203bc0770051060e2f38028830317b4014417f885a00a20bec41b005105ee21a802882f314ac0144177883200a20bac439005105ce28f802882e30fec014416f8a2e) (q (ReplayFast.packedGroup 6 0x66c7154027806a009c0ba81a11c6500d671b919d032a4692013ce390336467a000c0191af20002010c021233e46940d6919a804300848ce81772331008603081a1232d0006010803504660064013802b01de000405c802f0816015430f80d7090603a201ad30d000302e4017840b01ae049c05c802f01c2027c01086b3016a009c2b5863b0b0a022c247804d006a0002010c0b9005e102c01080110676035a010c019005e009c01f8e1f016602e420580b5005603642c2932f004204ec18280810ae2003a01fc055016a02dc052802b028201e401f886b01d5001e2ed812102ea066c003412780220cea010c021024e394c0d08e64824f05d40cd91c68247436c0ca90cc8157376c0f190888143012486f808d21b5001e0508006805300a4055412183be001a026c029009904764a98006822b09e4003410d80524002083c0291b5d041682e800681f73e9c00340f99192001a07bc02924f903d60148a4281e700a444740eb805217c2073c0291495038e014916081bf00a498e40d980524c5206ac0292071034e62c8006819b4a5400340c580524a82060d275000d02f6356800681771a8400340b38d22001a058c537000d02be0148b50800b00a400240a980520de2053c02906e902960148372814700a44f140998052279204bc029169d024e0148aa0811b1a9400340898d56001a042c02914990206051835480f300a4184405f8052017a03ac01502d612b40cb404980520122031c029000e483c9bb922303123e9a02ac029033d01260cf905e804b1e5c01240459942001a01dc56b259a3f4a01cd33b130e011a001c039007600a40028e77009205bc0d989890fa61f741a4910923e21e2c60186290052001c00293d1070e289c14f8003095218fc55d85db008901260148007000a39dc1af8a8b000617e455d92b30e92199451390cb157a1784022403b800e00a401c8005007605bc08d819f0a763bf400180a50d0e01241af85730c424c047738081277500ee01d829f00a900ee0148005070e1e0c3c487d9255200443ed803900764a344fd403b805200e400281d110ee188416b82d126023b9c9dd82b9219500e601c803a80a30a8c003403b8262001a01cc029000a00e43a48a5e807300a4003803b000a00e455b869117021884417880f0d6a1c64936878b070e014493a89f70a1a1b62028c62103023832022c8e9157d00ee01d8044801b00a40b29013001901160148005156e01b40e8937b15fa0204022801c807700a40028039914a14143c14029800e00ec014850d00c61a9402880750576000c01c913705a21d6c95487e519fa2df42db808680eb01d401cc00700a2000c01c808480eb001c031830700520c0c028803b0a1a44d416b89bb10022ada028c00700c60c1c014805100060ac403a807901120b5c75383028113001c044803b00c61a9422c4089800e0144158800300ea01e4044802900c60c1c5be8ab714be16ac4904075800e0144158800300c601d40b3839b0052046c046811703723ba2046c00700a20ac4001802900c60c1c04683032602248437d408d800e0144158800300c60c1c4878cab11a101d603a8051000e018c183902680eb001c031803b0d4a01441cd8003056201d2028c00700a2018a044c00700c60774014811b00761a9478c8dc7089a1bea042c00700c60c1c01d850d11a2413c03c4039800e018c01c803a80f300a40624063800e00a401d853b023a00a40318d650606025c0d7406380c600a408d80790ae63d1203cc02902361d147784063800e00a408d8063010a27dc04493a70bf201e2044c00700c600a4042811b14be072c09c8f08810b018c014810f13ed018e08b800700c600a408d80030bf24e9c0ee81b91e1101e6042807880c7018c0034085a676020c6bc8f3b1e8202e400d81ad08163cf203dc03d01e501e603b8d9080db1a14343808680d308c42b8838a80c700a40344055a3e6001a01cc6a5274d00a6003803b0a6e00e4966802926761a9403d8055072a317a02ac007005201467c8803a8053001c01d803909d614dc96680290e8e01444798483016a3f0479680a9036e018a028c007007600e4275834500aa2fa2014c051005101560038039007614dc99d803280a3001c01d803909d63ae41a28003056239ec0718054805301440038039007614dc99d92cd0052001c01c803b0a6e4cec966800303ba00cc27584ef09c61a7c0de80df01323852028c007007614dc01c933b1f0603b4028800303ba01f40e14051800e3e0c01c80ed00761a4429b933b006613ac27784e3000606f41fe80ff00a203e43cd4051800e1d140ee86910066014406c80eb27fa01b40614039800e00ec29b803903ca001c03c8047007200ec35285370462023c5f58411081e03240168977028d01e6003803b0a6e00e45ee840f0d4a023a01cc007007614dc1ff8007007614dc01c86a3017501b60a18137210500e6003803b0a6e021435f8f83068200e403680c917d612c403180a900f10216003803b0a6e021484c4039810a00e4036c06d011202348db4089811205ec0be8e4e80db01b40c8817f03563902036c06d1c9606b472a408da38a067473140899c8a0814105820d221e43249f69148810b04f45e5817f17a901ee0dd813c80f301e403d8085011205ec0e68dc8811346bc2a49006810b06440bf812680f7) (ReplayFast.packedGroup 6 0x57400e834d01ce0114867401d82ba18a4006801d01be190200ec02b004d002e3148cfb002a0084005801d1ed6017a00ec00d0042008c015801c801718a467d8015001a0084011802b0016007600e8077003100762088d2b017d0036011838f0c81002e3148cfb002a0084011800b00222c2403b801d0ad601040338b7c801718a467d80150042008c01585db004a18646448beb001a013c57e856b0486002a012c62919f6005401080230056176c33680290c3a08bc006c595001a00946078afd02161e92014c66d0042008c01586170052003600883c5007a139c0068afc805300ac2ed8025005215ac27a810b221500a6011909f0bb62bf41a180770a96024439b829f039d0096089910a8043008c0088025003e0b14686801d045e00840a8856b0c3a27dc2c5846302aa281401e88cc804b008c008802b004a186c30e866d0b2600a450289b7078a00f427389f680530af4231811102c5009601282150022017c0358554804b025415e802300221abc0158171006a009405181d1007e00140b7909904ba433a012c215069a086a010c2c51a463434117801d0692054430e927702a900660b881731ca1005667d802300220064315801519f6176c012802101ea3832012c07703ba00ac53f8053039615ac1218ba302e637c2010c07703a20eac0878fab0e2a053c0b98a70803318ac00a89b100220d9c50b4015802a18ac67d802d0056176c00c80210132004450b80250d8e0d3400f82c5003a3edc93480ad02a24eec65c402580aa41b46ea8383031a152c3c14021804a33ec00a8020804b005400c8077005200940f3802f1bda05c486b801100ee33ec2ed862b00620d341e181d1015d00c63158b0c803335e4041821f190a0e3c00c80b703de09b2014ccfb005600942e98e050342380a012c01519f600ac314804112fa313c728402180ee00ac01080411c710086015933b0ef2008200accfb0056176c3158629069200cc0128029008e008c018856b0092007400f8b0d00ee05cc00a404999f600ac314862b069200cc0128029008e00c4011856b048600ec00881dd009201dc02581d1039629fa025cde30ba637aa018c023002200b401585db009607740248053009a0214018800480a701dc0158b8f14fe05e408981cb1e2a261c6f8404d8b2a036c0268a66809302640248a16809700440258a1713fe00f49dd910a809700440258b1b1606013e2ca804d807a044c607404b80ee1acc1a1813f02364eec08f8839013648e4205404981b626c2023ccfb0046004431585db0c52011c04c80af00ee07449c583bc808f00441a484070fd6285a022c17100bd00fe01e8595013a128201cc629019900de16c801680030454000403385d20002017c2e7000100b605d800080570234000402985d60002012c2e50001006e0598016800f001c055401780f2000200ac17100b9003e007811b0396004402a823f03ba3ba2007c0f71aca00445148dc68013000406b808d08b9000601280b301f2009400b80010a7602cc0198009002a00ac01782c7081e066404784e301fd0026000853b0066009400b800f0b4e02cc06583fd0822023c27184eb0012013a00ac0010a7600cc012800f0b4e02cc377801b03c200a418082c5002900a600d80010a76005c01b802d081e00a4047403798ee04eca0080c9018610440479219036d006e000853b002e006c20783eb011d00560128103006e005c07d8069018a035400a4017804a02cc0418d79016e02d400c80170dde04ec0cc804d05f500ce01286690d6e00cc06e80f10209003e0088025016603e401f80010a76135c0228a0502e215cc0c1804b001e011c8bc919117d603b48c0916f02320122007c0010a760094059823100e2313c007814b007203fc0048e251fd200da025c6b31a82031402d4045800214ec01280b3008a08c40388145001e052c07f8f51018a01d41988c7701f90116000853b007e14340228571030601dc01c8055023901160229062808f38b43bc9178808b00946a0806300ee38b201fc0250002021c04b8a1525d615cc1af8b8d163202c43598077007e018c3a28e2c807f418c6e98f2d010500960008045004a22fc9b694030056031c0fc80530e5e2404058803f1de101160128045004a00046d280491a2224b48a681db00961cbc0238483119500560568014808f06dc0b44045881e104401680c9028100d620880b9019206a2018c03d026500960008045016201540128747130e020c6bc8039016a005c4bb88ca804b000402280b1004a2f74277840f011d00960088045000202c408380551f6a00940ee912301d6029c82b402580020114018803700aa004405881071c2a1dfc034863b008e052c012808b00b20d0c0538034806301547da80111cfe409c7fa8031021a013e0e8901e808b015408d8ef100aa359418181ed006e39fc82b803f86060d3c07b4001808a000201ac037251604940794001806a000405e8049034200fc11180ed1e5a16248bc403f834201848b3803f082100d604080bc8003004402280bd011202cc03f86411ac223b40249177006a06b48b68223009e00040f08fb280ff02f40228049006a03941c8807f22da006c0d69256810300d4024404d858a02a201ac04d006a03b40679176809b013403081751c4501368b681931c5500fe0d09167096216248b740358342))) (q (ReplayFast.packedGroup 4 0x3c00c401d80ee019a00cc01100e629b2007c007001d003600981170bc207447d585952216003416b83c707961d543ae87b9107e1fb4342800b0d92175400e80190982266200ec2c1098a1ffa00cc83f0fda002c36485d50bae129403281e901a206c200ac50d018205e2000c3430001004e0038002801b060403d400780260054208800d00aa001c00c9079030e05f4844845320e1006602a817f03564cec837400780aa001c845907f034206b4847845320ed0056009800d0172020a006c013001a001c88a400d80aa06fc003c02d01a60154003802b0075001e006802b000d003601580568017002c67d802d00560142005ccfb0bb618a400a800b003200e4008800d03ba008400e807d004a012c6f581e702e205dc10887370a962812012c1dd005605d4091401d8c5233ec00a800b00720064010801103ba05cc0dc801d032a0154812401d99f6002c00a8019007200440b981b90c5200840ee800d0096056c320401999f6008c005801519f600ac31480190022003403e81dd1be20074867802182ba0b14010401d8bb6066c05040198016005467d802b0c52004400681dd003a01dc6f8801903963bca00cc629001a00440ee802b00ee37c41628021003206e2010c6af005a026c32080e308150076005801103ba33ec00a802b062a) (q (ReplayFast.packedGroup 3 0x210400487c12309000e0088002800f001c4fe4003800e0004006800300162852006c007001e000a002c00d03a2001c0028117002a0b5c06687550c52178c02f4015800e0014007c03d030205b2006c097000300dc0038001000a003400880930166028c00a8185003a008c67e805e801705e400e4001800e00440018117001a000495487b518d20b4c32884dd0a1a002c05980188017001c008800300e62b12000c00b0d0a1e0c41f86cb069a001c0088003001e003400d8017023600042868019802a030404e8a0480030d2400c8001003d00660038003022e019c1c3806f00ee0a7c01180551ddd003e003800d0006) (ReplayFast.packedGroup 2 0x17000602cc000850d018100060088009000e0744002800101661d249bd801f135e0d0c036804312e20402003c0070015002600380130012004400980731409002e00980098a4e019a003c06f0002001c04392eb0025001e0008087000e143c0008003000e021c01c80030d0e15cc0848c03078a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39846 : (runProg 6 (evenMask 217) (s39846,get4 s39846 0) p39846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h48 h63 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R Z7359 u28 28),(R u1 Z4 1)⟩,⟨(R u20 Z976 20),(R Z4866 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1782,Z6040,Z1782,Z1782⟩,⟨Z2722,Z6812,Z2722,Z2722⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4033 u76 76),(R (R Z7474 u16 16) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1955 102),Z6260,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z3021 57),(R Z6896 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4406,(R Z7593 u28 28),(R u65 Z424 65)⟩,⟨Z1391,Z5545,Z1391,Z1391⟩,⟨Z2198,(R Z6456 u28 28),Z2198,Z2198⟩,⟨Z3385,(R Z7080 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4635,(R Z7756 u28 28),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5757 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6713,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3614,(R Z7200 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7402 u16 16),(R u65 Z26 65)⟩,⟨Z1046,Z5208,Z1046,Z1046⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨(R u62 Z2777 62),(R Z6839 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u102 Z289 102),Z4215,Z7497,(R u102 Z289 102)⟩,⟨(R u20 Z1193 20),Z5437,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1992 7),(R Z6314 u16 16),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,(R Z6935 u16 16),Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4452 u115 115),Z7620,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5579 u115 115),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2252,Z6518,Z2252,Z2252⟩,⟨Z3447,Z7099,Z3447,Z3447⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z4769 u76 76),(R Z7782 u104 104),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z1656 u128 128),(R (R Z5802 u107 107) u115 115),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2550 121),Z6746,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,Z7232,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7420 u16 16),(R u1 Z42 1)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨Z1843,Z6144,Z1843,Z1843⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6856,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4322,(R Z7528 u28 28),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5471,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u57 Z2086 57),Z6354,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6995 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4508,(R Z7695 u28 28),(R Z545 u107 107)⟩,⟨(R u126 Z1530 126),(R (R Z5620 u107 107) u115 115),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6560 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3521,(R (R Z7132 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R Z4807 u76 76),(R Z7823 u104 104),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5954,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6769 u28 28),Z2596,Z2596⟩,⟨Z3719,Z7281,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3999 u76 76),(R (R Z7449 u16 16) u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z5269,Z1110,Z1110⟩,⟨(R Z1870 u104 104),(R Z6196 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2955 121),(R Z6875 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4371,Z7561,(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5509,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6400,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3333,Z7050,Z3333,Z3333⟩⟩,⟨⟨Z644,Z4583,(R Z7738 u28 28),Z644⟩,⟨(R u63 Z1572 63),Z5670,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2345,Z6644,Z2345,Z2345⟩,⟨Z3572,(R Z7163 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4830 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1750 102),Z5996,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u20 Z2670 20),(R Z6791 u16 16),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3776,(R Z7303 u16 16),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7375,(R u1 Z14 1)⟩,⟨(R u20 Z983 20),(R (R Z4872 u76 76) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1791,Z6052,Z1791,Z1791⟩,⟨Z2738,Z6816,Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4043 u76 76),(R (R Z7479 u16 16) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5419,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6276 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6900,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z436,Z4416,Z7599,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5553 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2210,(R Z6476 u104 104),Z2210,Z2210⟩,⟨Z3422,(R Z7085 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),(R Z4675 u115 115),(R (R Z7760 u28 28) u104 104),(R u71 Z739 71)⟩,⟨Z1633,Z5764,Z1633,Z1633⟩,⟨(R u48 Z2459 48),(R Z6733 u16 16),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3618,(R Z7205 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z7406 u16 16) u104 104),(R u65 Z30 65)⟩,⟨Z1053,(R Z5213 u107 107),Z1053,Z1053⟩,⟨Z1828,(R Z6112 u16 16),Z1828,Z1828⟩,⟨Z2825,(R (R Z6843 u28 28) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),Z4229,Z7506,(R u7 Z305 7)⟩,⟨Z1210,Z5444,Z1210,Z1210⟩,⟨(R u7 Z1997 7),(R Z6326 u16 16),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u128 128),(R Z6940 u16 16),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z499,Z4464,Z7627,Z499⟩,⟨Z1478,Z5590,Z1478,Z1478⟩,⟨Z2256,Z6532,Z2256,Z2256⟩,⟨Z3455,Z7103,Z3455,Z3455⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4775 u76 76) u107 107),(R Z7798 u104 104),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5809 u107 107) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2567,Z6751,Z2567,Z2567⟩,⟨Z3668,Z7246,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R (R Z7434 u16 16) u28 28),(R u65 Z62 65)⟩,⟨Z1086,Z5239,Z1086,Z1086⟩,⟨Z1848,(R Z6152 u104 104),Z1848,Z1848⟩,⟨(R u57 Z2940 57),Z6860,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4332,(R Z7541 u104 104),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5477 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),(R Z6362 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7022 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z561,Z4559,(R Z7707 u104 104),Z561⟩,⟨Z1553,(R Z5627 u115 115),Z1553,Z1553⟩,⟨Z2310,Z6576,Z2310,Z2310⟩,⟨Z3527,Z7139,Z3527,Z3527⟩⟩,⟨⟨(R u26 Z873 26),(R Z4813 u76 76),Z7828,(R u26 Z873 26)⟩,⟨Z1726,Z5964,Z1726,Z1726⟩,⟨(R Z2611 u118 118),(R Z6774 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3737,Z7287,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4011 u76 76),(R Z7454 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨(R Z1894 u38 38),(R Z6216 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2959 121),Z6880,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4383,(R Z7568 u28 28),(R Z386 u104 104)⟩,⟨Z1372,Z5515,Z1372,Z1372⟩,⟨Z2171,(R Z6410 u28 28),Z2171,Z2171⟩,⟨Z3351,(R Z7068 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u78 78),(R Z4598 u107 107),(R Z7742 u28 28),(R Z650 u78 78)⟩,⟨Z1582,(R Z5676 u107 107),Z1582,Z1582⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6664,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3579,Z7168,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z921 20),(R Z4839 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u102 Z1755 102),Z6006,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2680,Z6797,Z2680,Z2680⟩,⟨Z3783,Z7314,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,Z7385,(R u1 Z18 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4879 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6066,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2745 u61 61),Z6823,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4200,(R Z7485 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5425,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6292,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z3048 121),Z6923,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4431,Z7608,(R u14 Z453 14)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5560,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2244,(R Z6496 u28 28),Z2244,Z2244⟩,⟨Z3428,Z7089,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4688,(R Z7766 u28 28),(R u71 Z746 71)⟩,⟨Z1638,Z5777,Z1638,Z1638⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6738 u28 28),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3635,Z7216,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7410 u16 16),(R u65 Z34 65)⟩,⟨Z1064,Z5218,Z1064,Z1064⟩,⟨Z1832,Z6120,Z1832,Z1832⟩,⟨(R u63 Z2842 63),(R Z6847 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4237,Z7516,(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),(R Z5449 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2021 71),(R Z6334 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6960,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z515,Z4484,(R Z7646 u28 28),Z515⟩,⟨Z1485,(R Z5608 u107 107),Z1485,Z1485⟩,⟨(R u48 Z2260 48),(R Z6540 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3501,Z7122,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),(R Z4780 u76 76),Z7806,(R u1 Z827 1)⟩,⟨(R u65 Z1689 65),Z5826,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,Z6756,Z2579,Z2579⟩,⟨Z3696,(R Z7254 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3967,(R (R Z7439 u16 16) u104 104),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),Z5248,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1858,(R Z6174 u16 16),Z1858,Z1858⟩,⟨(R u57 Z2947 57),Z6865,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4340,Z7549,(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5484,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6370,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,(R Z7038 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4570 u115 115),Z7716,Z599⟩,⟨(R u63 Z1562 63),Z5639,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6592,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z7149,Z3546,Z3546⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4818 u76 76),(R Z7835 u104 104),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1738 u38 38),Z5976,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2623,(R Z6782 u16 16),Z2623,Z2623⟩,⟨Z3756,(R Z7293 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4016 u76 76) u107 107),(R (R Z7463 u16 16) u104 104),(R u20 Z155 20)⟩,⟨(R Z1127 u118 118),(R Z5281 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z1899 102),Z6232,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2963 121),(R Z6886 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4388 u107 107),Z7582,(R u1 Z396 1)⟩,⟨Z1376,Z5522,Z1376,Z1376⟩,⟨Z2180,Z6424,Z2180,Z2180⟩,⟨Z3359,(R (R Z7072 u16 16) u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z4604 u107 107) u115 115),(R Z7746 u28 28),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1591,(R Z5693 u115 115),Z1591,Z1591⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6684 u104 104),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3595,Z7182,Z3595,Z3595⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4844 u76 76) u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1762,Z6016,Z1762,Z1762⟩,⟨(R Z2687 u56 56),Z6802,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3789,Z7326,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7398 u16 16),(R u65 Z22 65)⟩,⟨Z1032,(R Z4892 u76 76),Z1032,Z1032⟩,⟨Z1820,(R Z6082 u104 104),Z1820,Z1820⟩,⟨(R Z2766 u118 118),Z6833,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z247,Z4207,Z7490,Z247⟩,⟨(R u71 Z1172 71),Z5431,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R Z6304 u16 16),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6927 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4436 u107 107),Z7615,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1459,(R Z5572 u115 115),Z1459,Z1459⟩,⟨(R u48 Z2248 48),Z6510,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3437,Z7093,Z3437,Z3437⟩⟩,⟨⟨Z754,(R Z4703 u115 115),(R Z7771 u104 104),Z754⟩,⟨Z1646,(R Z5790 u107 107),Z1646,Z1646⟩,⟨(R u57 Z2518 57),Z6742,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7223,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R Z7416 u16 16),(R u1 Z38 1)⟩,⟨Z1073,Z5225,Z1073,Z1073⟩,⟨Z1836,(R Z6130 u28 28),Z1836,Z1836⟩,⟨(R (R Z2877 u115 115) u127 127),Z6852,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4313,(R Z7524 u28 28),(R u71 Z322 71)⟩,⟨Z1235,Z5465,Z1235,Z1235⟩,⟨(R u48 Z2035 48),(R Z6344 u16 16),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z3199 126),Z6965,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4498,Z7676,(R Z540 u76 76)⟩,⟨Z1496,Z5613,Z1496,Z1496⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z6550 u28 28) u104 104),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3510,(R Z7128 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z847 65),(R Z4801 u76 76),Z7812,(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5853 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),Z6761,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3713,Z7275,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u76 76),(R (R Z7445 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z1104,(R Z5253 u115 115),Z1104,Z1104⟩,⟨(R Z1865 u104 104),Z6184,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6869 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4352 u115 115),Z7556,(R u7 Z341 7)⟩,⟨Z1341,Z5497,Z1341,Z1341⟩,⟨Z2151,(R Z6384 u104 104),Z2151,Z2151⟩,⟨Z3323,Z7044,Z3323,Z3323⟩⟩,⟨⟨Z615,Z4575,(R Z7733 u28 28),Z615⟩,⟨(R u63 Z1566 63),(R Z5663 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2332,Z6620,Z2332,Z2332⟩,⟨Z3566,Z7156,Z3566,Z3566⟩⟩,⟨⟨Z909,(R Z4824 u76 76),(R Z7844 u104 104),Z909⟩,⟨(R u102 Z1743 102),Z5986,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2637,(R Z6787 u16 16),Z2637,Z2637⟩,⟨Z3762,(R Z7299 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4028 u76 76),(R (R Z7469 u16 16) u104 104),Z163⟩,⟨(R u7 Z1135 7),Z5288,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1905 102),Z6248,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4399,(R Z7589 u28 28),(R u65 Z415 65)⟩,⟨Z1386,Z5528,Z1386,Z1386⟩,⟨Z2187,Z6438,Z2187,Z2187⟩,⟨Z3378,(R Z7076 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4615 u107 107),(R Z7751 u28 28),(R u7 Z716 7)⟩,⟨(R Z1603 u127 127),Z5703,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2413 63),Z6700,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3610,(R Z7195 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R Z969 u115 115),(R Z4860 u76 76),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1768,Z6028,Z1768,Z1768⟩,⟨(R u120 Z2709 120),(R Z6808 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3805,(R Z7354 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,Z7364,(R u1 Z5 1)⟩,⟨(R u20 Z977 20),(R (R Z4868 u76 76) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1787,(R Z6042 u16 16),Z1787,Z1787⟩,⟨Z2729,(R Z6813 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4035 u76 76),(R Z7476 u16 16),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5305 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1957 102),Z6264,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),Z6897,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4407,(R Z7594 u28 28),(R u65 Z428 65)⟩,⟨Z1392,Z5547,Z1392,Z1392⟩,⟨Z2200,Z6460,Z2200,Z2200⟩,⟨Z3386,(R Z7081 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4636,(R Z7757 u28 28),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5759 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6716 u16 16),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3615,Z7202,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R Z7403 u16 16),(R u65 Z27 65)⟩,⟨Z1047,Z5209,Z1047,Z1047⟩,⟨Z1825,Z6100,Z1825,Z1825⟩,⟨(R u62 Z2781 62),(R Z6840 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4216,Z7498,(R u102 Z292 102)⟩,⟨Z1196,(R Z5438 u115 115),Z1196,Z1196⟩,⟨(R u7 Z1993 7),(R Z6316 u16 16),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3107,(R (R Z6936 u16 16) u28 28),Z3107,Z3107⟩⟩,⟨⟨Z493,Z4455,Z7621,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z5582,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2253 48),Z6520,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4770 u76 76),Z7784,(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1657 u128 128),(R Z5803 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2551 121),Z6747,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,Z7242,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R Z7421 u16 16),(R u1 Z43 1)⟩,⟨Z1079,Z5235,Z1079,Z1079⟩,⟨Z1844,Z6146,Z1844,Z1844⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6857,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4324,(R Z7529 u28 28),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5473 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6356,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3229 63),(R Z6997 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z548,(R Z4554 u107 107),(R Z7696 u28 28),Z548⟩,⟨(R u126 Z1535 126),(R Z5621 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6562 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3522,(R Z7133 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z859,(R (R Z4808 u76 76) u115 115),(R Z7824 u104 104),Z859⟩,⟨Z1706,Z5956,Z1706,Z1706⟩,⟨Z2602,Z6770,Z2602,Z2602⟩,⟨Z3724,(R Z7283 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u76 76),(R (R Z7450 u16 16) u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,Z5271,Z1113,Z1113⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6876 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4372,Z7564,(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),Z5511,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2164,Z6404,Z2164,Z2164⟩,⟨Z3337,Z7055,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u78 78),(R Z4590 u107 107),(R Z7739 u28 28),(R Z646 u78 78)⟩,⟨Z1574,(R Z5672 u107 107),Z1574,Z1574⟩,⟨Z2346,Z6652,Z2346,Z2346⟩,⟨Z3574,(R Z7165 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R Z915 u90 90),(R Z4832 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1751 102),Z6000,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2674,Z6793,Z2674,Z2674⟩,⟨Z3778,Z7307,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z7377,(R u1 Z15 1)⟩,⟨(R u20 Z986 20),(R (R Z4874 u76 76) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1813 u107 107),Z6056,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2740 u61 61),Z6817,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4044 u76 76),(R (R Z7481 u16 16) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5421,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6280,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4422,Z7601,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5554 u107 107) u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2212,Z6484,Z2212,Z2212⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),(R Z4676 u115 115),(R (R Z7761 u28 28) u104 104),(R u71 Z740 71)⟩,⟨Z1634,Z5766,Z1634,Z1634⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6734,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3619,Z7209,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7407 u16 16),(R u65 Z31 65)⟩,⟨Z1054,Z5214,Z1054,Z1054⟩,⟨Z1829,Z6114,Z1829,Z1829⟩,⟨(R u63 Z2836 63),(R Z6844 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4232,(R Z7512 u28 28),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),(R Z5445 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2016 71),(R Z6328 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),(R (R Z6941 u16 16) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z500,Z4474,Z7628,Z500⟩,⟨Z1479,Z5592,Z1479,Z1479⟩,⟨Z2257,(R Z6534 u28 28),Z2257,Z2257⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z817 1),(R Z4776 u76 76),Z7799,(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5812 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,Z6753,Z2572,Z2572⟩,⟨Z3689,(R Z7250 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R Z7436 u16 16),(R u65 Z63 65)⟩,⟨Z1088,Z5241,Z1088,Z1088⟩,⟨Z1852,Z6158,Z1852,Z1852⟩,⟨(R u57 Z2941 57),Z6861,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u107 107),Z7542,(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5479 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z6364 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7025,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4566,Z7708,(R (R Z569 u16 16) u28 28)⟩,⟨Z1554,Z5628,Z1554,Z1554⟩,⟨Z2313,Z6580,Z2313,Z2313⟩,⟨Z3530,Z7141,Z3530,Z3530⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4814 u76 76),Z7829,(R u26 (R u20 Z875 20) 26)⟩,⟨Z1732,Z5968,Z1732,Z1732⟩,⟨(R Z2612 u118 118),Z6777,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3738,Z7288,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4012 u76 76),(R Z7455 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5277 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1895 u38 38),Z6218,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2960 121),Z6881,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4384,Z7572,Z387⟩,⟨Z1373,(R Z5516 u115 115),Z1373,Z1373⟩,⟨Z2173,(R Z6412 u28 28),Z2173,Z2173⟩,⟨Z3352,(R Z7069 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z651,(R Z4600 u107 107),(R (R Z7743 u28 28) u104 104),Z651⟩,⟨Z1584,(R Z5678 u107 107),Z1584,Z1584⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6672,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3589,Z7174,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z4840 u76 76) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1756 102),Z6008,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u20 Z2681 20),Z6799,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3784,Z7320,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,Z7386,(R u65 Z19 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4881 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6068,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2757,Z6828,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4203,(R Z7486 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5426 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6296 u16 16),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u127 127),Z6924,(R (R (R Z3069 u107 107) u115 115) u127 127),(R (R (R Z3069 u107 107) u115 115) u127 127)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4433 u107 107),Z7612,(R u26 Z456 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5561 u115 115),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2245,Z6500,Z2245,Z2245⟩,⟨Z3430,(R Z7090 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z4695 u115 115),(R Z7767 u28 28),(R u71 Z748 71)⟩,⟨Z1640,(R Z5779 u115 115),Z1640,Z1640⟩,⟨Z2507,Z6739,Z2507,Z2507⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R Z7412 u16 16),Z35⟩,⟨Z1067,Z5220,Z1067,Z1067⟩,⟨Z1833,Z6124,Z1833,Z1833⟩,⟨(R Z2848 u56 56),Z6849,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R Z7517 u104 104),(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),Z5450,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2022 71),(R Z6336 u16 16),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z517,Z4490,(R Z7648 u28 28),Z517⟩,⟨Z1487,Z5609,Z1487,Z1487⟩,⟨(R u48 Z2261 48),(R Z6542 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3503,(R Z7123 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z4782 u76 76),(R Z7808 u104 104),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5828 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),Z6758,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3707,Z7261,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u76 76),(R Z7440 u16 16),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z5249 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1859,(R Z6176 u16 16),Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4348,Z7550,(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5486,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6374,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7040,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z602 14),(R Z4571 u115 115),Z7720,(R u14 Z602 14)⟩,⟨(R u63 Z1563 63),Z5641,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6596,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,(R Z7153 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u26 Z882 26),(R Z4820 u76 76),Z7840,(R u26 Z882 26)⟩,⟨(R u102 Z1739 102),Z5978,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2632,(R (R Z6783 u16 16) u28 28),Z2632,Z2632⟩,⟨Z3758,(R Z7294 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4019 u76 76),(R Z7464 u16 16),(R u20 Z158 20)⟩,⟨(R Z1128 u118 118),(R Z5283 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z1900 102),(R Z6236 u16 16),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2964 121),Z6887,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4390,Z7584,(R u1 Z398 1)⟩,⟨Z1379,(R Z5523 u107 107),Z1379,Z1379⟩,⟨Z2183,Z6428,Z2183,Z2183⟩,⟨Z3372,(R Z7073 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4606 u107 107),(R Z7748 u28 28),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1600,Z5694,Z1600,Z1600⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6688 u104 104),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3596,(R Z7188 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z4845 u76 76),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨(R u120 Z2703 120),Z6803,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3799,(R Z7333 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7399 u16 16),(R u65 Z23 65)⟩,⟨Z1038,(R (R Z4894 u76 76) u115 115),Z1038,Z1038⟩,⟨Z1821,(R Z6084 u104 104),Z1821,Z1821⟩,⟨(R Z2767 u118 118),(R Z6834 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u14 Z261 14),Z4208,(R Z7491 u28 28),(R u14 Z261 14)⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),(R Z6308 u16 16),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6932 u16 16),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4439,Z7616,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1461,Z5573,Z1461,Z1461⟩,⟨(R u48 Z2249 48),Z6512,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3443,Z7095,Z3443,Z3443⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4704 u115 115),Z7772,(R (R Z805 u76 76) u78 78)⟩,⟨Z1649,(R (R Z5791 u107 107) u115 115),Z1649,Z1649⟩,⟨(R u121 Z2538 121),(R Z6743 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7417 u16 16),(R u1 Z39 1)⟩,⟨Z1074,(R Z5226 u107 107),Z1074,Z1074⟩,⟨Z1837,(R Z6132 u28 28),Z1837,Z1837⟩,⟨(R u120 Z2911 120),Z6853,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4315,(R Z7525 u28 28),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5467,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u48 Z2048 48),(R Z6348 u16 16),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 Z3205 126),(R Z6972 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4505,(R Z7688 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1497,Z5615,Z1497,Z1497⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z6552 u28 28) u104 104),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3512,(R Z7129 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z849 65),(R Z4803 u76 76),Z7813,(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5855 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u58 58),Z6762,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3715,(R Z7278 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3992 u76 76),(R (R Z7446 u16 16) u28 28),(R u65 Z71 65)⟩,⟨Z1105,Z5254,Z1105,Z1105⟩,⟨(R Z1866 u104 104),Z6188,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2952 121),Z6871,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4354,(R Z7557 u104 104),(R u7 Z344 7)⟩,⟨Z1353,(R Z5499 u115 115),Z1353,Z1353⟩,⟨(R (R Z2157 u46 46) u58 58),Z6386,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3325,Z7045,Z3325,Z3325⟩⟩,⟨⟨Z625,Z4576,(R Z7734 u28 28),Z625⟩,⟨(R u63 Z1568 63),Z5666,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2336,Z6632,Z2336,Z2336⟩,⟨Z3568,(R Z7158 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4826 u76 76),(R Z7846 u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1744 102),Z5988,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2666,(R (R Z6788 u16 16) u104 104),Z2666,Z2666⟩,⟨Z3763,(R Z7300 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4030 u76 76) u115 115),(R Z7470 u16 16),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5290,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1911,Z6252,Z1911,Z1911⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R Z7590 u28 28),(R u65 Z418 65)⟩,⟨Z1388,Z5530,Z1388,Z1388⟩,⟨Z2188,Z6440,Z2188,Z2188⟩,⟨Z3380,(R (R Z7077 u16 16) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4628,(R Z7752 u28 28),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),(R Z5753 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2415 63),Z6704,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3611,(R Z7196 u16 16),Z3611,Z3611⟩⟩,⟨⟨(R u20 Z971 20),(R Z4862 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1773,Z6030,Z1773,Z1773⟩,⟨(R (R Z2716 u84 84) u115 115),Z6809,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,⟨Z3806,(R Z7355 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,Z7371,(R u1 Z6 1)⟩,⟨(R u20 Z980 20),(R (R Z4870 u76 76) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1788,(R Z6044 u16 16),Z1788,Z1788⟩,⟨Z2731,Z6814,Z2731,Z2731⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4036 u76 76),(R Z7477 u16 16),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5308,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1959 102),Z6268,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6898,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4408,(R Z7595 u28 28),(R u65 Z430 65)⟩,⟨Z1393,Z5549,Z1393,Z1393⟩,⟨Z2204,Z6468,Z2204,Z2204⟩,⟨Z3388,Z7082,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4643,(R Z7758 u28 28),(R u71 Z733 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5762,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6725,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3616,Z7203,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7404 u16 16),(R u65 Z28 65)⟩,⟨Z1049,Z5210,Z1049,Z1049⟩,⟨Z1826,Z6108,Z1826,Z1826⟩,⟨(R u62 Z2790 62),(R Z6841 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4220 u107 107),Z7501,(R Z294 u78 78)⟩,⟨(R u20 Z1199 20),Z5439,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1995 7),(R Z6322 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3117,(R Z6938 u16 16),Z3117,Z3117⟩⟩,⟨⟨Z494,Z4461,Z7622,Z494⟩,⟨Z1475,Z5588,Z1475,Z1475⟩,⟨(R u48 Z2254 48),Z6522,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3452,Z7101,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z4772 u76 76),(R Z7787 u104 104),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R Z1658 u128 128),(R Z5805 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2556 u115 115),(R Z6749 u16 16),(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3663,Z7244,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7427 u16 16),(R u1 Z44 1)⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨Z1846,Z6148,Z1846,Z1846⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6858 u104 104),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4329,(R Z7530 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R Z5475 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),Z6358,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z3230 63),(R Z7000 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z550,(R Z4556 u107 107),Z7699,Z550⟩,⟨(R u126 Z1541 126),(R Z5623 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z6564 u28 28),Z2295,Z2295⟩,⟨Z3524,(R Z7134 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z4809 u76 76),(R Z7825 u104 104),Z864⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R Z2607 u118 118),Z6771,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3733,(R Z7284 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4004 u76 76),(R (R Z7451 u16 16) u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5272 u115 115),Z1114,Z1114⟩,⟨Z1888,Z6208,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6878,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4374,Z7565,(R u71 Z366 71)⟩,⟨Z1368,(R Z5512 u107 107),Z1368,Z1368⟩,⟨Z2166,Z6406,Z2166,Z2166⟩,⟨Z3339,(R Z7058 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),(R Z4591 u107 107),(R Z7740 u28 28),(R Z647 u78 78)⟩,⟨Z1580,(R Z5674 u107 107),Z1580,Z1580⟩,⟨Z2347,(R Z6656 u104 104),Z2347,Z2347⟩,⟨Z3575,(R Z7166 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4834 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨(R u20 Z2675 20),Z6795,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3780,Z7309,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7383 u104 104),(R u1 Z16 1)⟩,⟨(R u20 Z989 20),(R Z4877 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1814 u115 115),Z6060,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R Z2741 u61 61),Z6820,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4195,(R Z7483 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5422 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6284,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4423,Z7605,(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5555 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2242,Z6488,Z2242,Z2242⟩,⟨Z3425,Z7087,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4686,(R Z7763 u28 28),(R u71 Z742 71)⟩,⟨Z1635,(R Z5774 u115 115),Z1635,Z1635⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z6735,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3620,(R Z7210 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R Z7408 u16 16),(R u65 Z32 65)⟩,⟨Z1056,Z5216,Z1056,Z1056⟩,⟨Z1830,Z6116,Z1830,Z1830⟩,⟨(R u63 Z2839 63),(R Z6845 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4235 u115 115),Z7513,(R u7 Z310 7)⟩,⟨(R u120 Z1217 120),Z5446,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2018 71),(R (R Z6330 u16 16) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3123 u128 128),(R Z6942 u16 16),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z503,(R Z4478 u107 107),Z7630,Z503⟩,⟨Z1481,Z5594,Z1481,Z1481⟩,⟨Z2258,(R Z6536 u28 28),Z2258,Z2258⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z823 1),(R Z4778 u76 76),Z7801,(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5823 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2573,(R Z6754 u28 28),Z2573,Z2573⟩,⟨Z3690,(R Z7251 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R Z7437 u16 16),(R u65 Z64 65)⟩,⟨Z1092,Z5243,Z1092,Z1092⟩,⟨Z1853,Z6168,Z1853,Z1853⟩,⟨(R u57 Z2945 57),Z6863,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4336 u107 107),(R Z7547 u104 104),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),Z5482,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6366,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7026,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4567,Z7712,(R (R Z571 u16 16) u28 28)⟩,⟨(R u63 Z1557 63),Z5630,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6584 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3531,Z7145,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z877 20),(R Z4816 u76 76),Z7830,(R u20 Z877 20)⟩,⟨(R Z1734 u38 38),(R Z5972 u16 16),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2619,(R Z6779 u16 16),Z2619,Z2619⟩,⟨Z3739,Z7290,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u76 76) u107 107),(R Z7457 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5279 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1897,Z6224,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4386 u107 107),(R Z7578 u28 28),(R u1 Z389 1)⟩,⟨Z1374,Z5517,Z1374,Z1374⟩,⟨Z2175,Z6416,Z2175,Z2175⟩,⟨Z3353,(R Z7070 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4602 u107 107) u115 115),(R Z7744 u28 28),(R u14 Z657 14)⟩,⟨Z1585,Z5681,Z1585,Z1585⟩,⟨Z2401,(R Z6674 u104 104),Z2401,Z2401⟩,⟨Z3591,Z7175,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z926 20),(R Z4841 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1757 102),(R Z6012 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u20 Z2682 20),Z6800,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3786,(R Z7322 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,Z7387,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4889 u76 76) u115 115),Z1023,Z1023⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨Z2761,(R Z6829 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4205,(R Z7487 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),Z5427,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z6298 u16 16),Z1977,Z1977⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4434 u107 107),(R Z7613 u104 104),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1447,Z5562,Z1447,Z1447⟩,⟨Z2246,Z6506,Z2246,Z2246⟩,⟨Z3433,Z7091,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),(R Z4696 u115 115),(R Z7768 u28 28),(R u71 Z749 71)⟩,⟨Z1643,(R Z5781 u115 115),Z1643,Z1643⟩,⟨(R u57 Z2509 57),Z6740,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7221,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R (R Z7413 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z1070,Z5222,Z1070,Z1070⟩,⟨Z1834,Z6126,Z1834,Z1834⟩,⟨(R u120 Z2854 120),Z6850,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,Z7518,(R u71 Z320 71)⟩,⟨(R u120 Z1228 120),Z5452,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2023 71),(R Z6338 u16 16),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z6962,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,(R Z4494 u115 115),(R Z7673 u104 104),Z519⟩,⟨Z1490,Z5611,Z1490,Z1490⟩,⟨Z2262,(R Z6544 u28 28),Z2262,Z2262⟩,⟨Z3505,Z7124,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z4799 u76 76),(R Z7809 u104 104),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5830 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R Z6759 u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3708,(R Z7267 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u76 76),(R Z7442 u16 16),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),Z5250,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1860,Z6178,Z1860,Z1860⟩,⟨(R u121 Z2949 121),Z6867,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4350 u115 115),(R Z7552 u104 104),(R u7 Z338 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5494 u115 115),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2131 u107 107),Z6380,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3321,Z7041,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z605 14),(R Z4572 u115 115),Z7721,(R u14 Z605 14)⟩,⟨Z1564,(R Z5645 u115 115),Z1564,Z1564⟩,⟨(R Z2321 u61 61),Z6600,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3563,Z7154,Z3563,Z3563⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4821 u76 76) u115 115),Z7841,(R u26 Z884 26)⟩,⟨Z1740,Z5980,Z1740,Z1740⟩,⟨Z2634,(R Z6784 u16 16),Z2634,Z2634⟩,⟨Z3759,(R Z7295 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4020 u76 76),(R Z7465 u16 16),(R u20 Z160 20)⟩,⟨Z1129,Z5286,Z1129,Z1129⟩,⟨(R u102 Z1902 102),Z6240,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6888,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4391,Z7585,(R u1 Z404 1)⟩,⟨Z1384,Z5524,Z1384,Z1384⟩,⟨Z2185,(R Z6432 u104 104),Z2185,Z2185⟩,⟨Z3373,(R Z7074 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z4608 u107 107),(R (R Z7749 u28 28) u104 104),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u127 127),Z5696,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6692,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3608,(R Z7189 u16 16),Z3608,Z3608⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z4847 u76 76),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1766,Z6020,Z1766,Z1766⟩,⟨(R u120 Z2704 120),Z6804,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3801,Z7337,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7400 u16 16),(R u65 Z24 65)⟩,⟨Z1041,(R (R Z4896 u76 76) u115 115),Z1041,Z1041⟩,⟨Z1822,Z6088,Z1822,Z1822⟩,⟨(R Z2769 u118 118),Z6835,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z4213,Z7494,(R Z270 u38 38)⟩,⟨(R u71 Z1175 71),(R Z5434 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),(R (R Z6310 u16 16) u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6933 u16 16),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4447,(R Z7618 u104 104),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5575,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2250,(R Z6514 u104 104),Z2250,Z2250⟩,⟨Z3445,Z7096,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z4715,(R Z7777 u104 104),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R Z1654 u128 128),(R Z5792 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2541 121),Z6744,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7225,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R (R Z7418 u16 16) u104 104),(R u1 Z40 1)⟩,⟨Z1075,Z5227,Z1075,Z1075⟩,⟨Z1838,Z6134,Z1838,Z1838⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6854,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4316,(R (R Z7526 u28 28) u104 104),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5468 u115 115),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6350,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3206 126),Z6976,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4506,(R Z7691 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1498,(R Z5617 u107 107),Z1498,Z1498⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6554 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3517,(R Z7130 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4804 u76 76) u107 107),Z7815,(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z5858,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z6764 u16 16),Z2589,Z2589⟩,⟨Z3716,Z7279,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z3995 u76 76),(R (R Z7447 u16 16) u28 28),Z88⟩,⟨Z1107,Z5256,Z1107,Z1107⟩,⟨(R Z1867 u104 104),Z6192,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2953 121),Z6872,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4356,(R Z7558 u104 104),(R u71 Z361 71)⟩,⟨Z1358,(R Z5501 u115 115),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z6390,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z7047,Z3326,Z3326⟩⟩,⟨⟨Z638,Z4581,(R Z7735 u28 28),Z638⟩,⟨(R u63 Z1569 63),(R Z5667 u115 115),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2342,(R Z6636 u104 104),Z2342,Z2342⟩,⟨Z3569,Z7160,Z3569,Z3569⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4828 u76 76),Z7852,(R (R Z912 u84 84) u90 90)⟩,⟨Z1746,(R Z5990 u28 28),Z1746,Z1746⟩,⟨Z2668,(R Z6789 u16 16),Z2668,Z2668⟩,⟨Z3764,(R Z7301 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4031 u76 76) u115 115),(R Z7471 u16 16),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R Z5298 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1914,(R Z6254 u28 28),Z1914,Z1914⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6893,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4403 u115 115),(R Z7591 u28 28),(R u65 Z421 65)⟩,⟨Z1389,(R Z5542 u107 107),Z1389,Z1389⟩,⟨Z2194,Z6448,Z2194,Z2194⟩,⟨Z3382,(R Z7078 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4630 u115 115),(R Z7753 u28 28),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),(R Z5755 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6708,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3612,(R Z7198 u16 16),Z3612,Z3612⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4863 u76 76) u115 115),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1777,Z6032,Z1777,Z1777⟩,⟨Z2719,Z6810,Z2719,Z2719⟩,⟨Z3809,(R Z7356 u28 28),Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7372 u104 104),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1790,Z6050,Z1790,Z1790⟩,⟨Z2735,Z6815,Z2735,Z2735⟩⟩,⟨⟨Z194,(R Z4042 u76 76),(R Z7478 u16 16),Z194⟩,⟨(R u7 Z1148 7),Z5418,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1968 102),Z6272,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6899,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4415,(R Z7596 u28 28),(R u65 Z431 65)⟩,⟨Z1427,(R Z5551 u107 107),Z1427,Z1427⟩,⟨Z2207,Z6472,Z2207,Z2207⟩,⟨Z3390,Z7084,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4644,(R (R Z7759 u28 28) u104 104),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5763 u115 115),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6731,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3617,Z7204,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R Z7405 u16 16),(R u65 Z29 65)⟩,⟨Z1051,Z5212,Z1051,Z1051⟩,⟨Z1827,(R Z6110 u16 16),Z1827,Z1827⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6842 u28 28),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4224,Z7503,(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),Z5441,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1996 7),(R Z6324 u16 16),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u128 128),(R Z6939 u16 16),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z497,Z4462,(R Z7623 u104 104),Z497⟩,⟨Z1476,(R Z5589 u107 107),Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6524,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,(R Z7102 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z811,(R Z4774 u76 76),Z7792,Z811⟩,⟨Z1659,(R (R Z5807 u107 107) u115 115),Z1659,Z1659⟩,⟨Z2560,Z6750,Z2560,Z2560⟩,⟨Z3665,Z7245,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7428 u16 16),(R u1 Z45 1)⟩,⟨Z1083,(R Z5238 u107 107),Z1083,Z1083⟩,⟨Z1847,(R Z6150 u104 104),Z1847,Z1847⟩,⟨(R u57 Z2939 57),Z6859,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4330,Z7533,(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R (R Z5476 u107 107) u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6360,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3231 63),Z7003,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z555,Z4557,Z7705,Z555⟩,⟨(R (R Z1547 u78 78) u90 90),Z5626,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2306,(R Z6568 u28 28),Z2306,Z2306⟩,⟨Z3525,(R Z7136 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4811 u76 76),Z7827,(R u26 (R u20 Z866 20) 26)⟩,⟨Z1720,Z5960,Z1720,Z1720⟩,⟨(R Z2608 u118 118),Z6773,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3735,(R Z7285 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u76 76),(R (R Z7452 u16 16) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,Z5273,Z1116,Z1116⟩,⟨(R Z1893 u38 38),Z6212,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2958 121),Z6879,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4376,Z7566,(R u71 Z368 71)⟩,⟨Z1369,Z5513,Z1369,Z1369⟩,⟨Z2169,Z6408,Z2169,Z2169⟩,⟨Z3341,Z7062,Z3341,Z3341⟩⟩,⟨⟨(R Z649 u78 78),(R Z4592 u107 107),(R Z7741 u28 28),(R Z649 u78 78)⟩,⟨Z1581,(R (R Z5675 u107 107) u115 115),Z1581,Z1581⟩,⟨(R u126 Z2380 126),Z6660,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3577,Z7167,Z3577,Z3577⟩⟩,⟨⟨Z917,(R Z4836 u76 76),Z917,Z917⟩,⟨Z1754,Z6004,Z1754,Z1754⟩,⟨(R u20 Z2676 20),(R Z6796 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3782,Z7311,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7384,(R u1 Z17 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4878 u76 76) u115 115),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z6062 u28 28),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R Z2744 u61 61),Z6822,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R Z7484 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5423,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6288,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z3034 57),Z6919,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4430,(R Z7607 u104 104),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5557 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2243 48),Z6492,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3427,Z7088,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z4687,(R Z7764 u28 28),(R u71 Z745 71)⟩,⟨Z1637,Z5775,Z1637,Z1637⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z6737,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3633,Z7212,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R Z7409 u16 16),(R u65 Z33 65)⟩,⟨Z1058,(R Z5217 u115 115),Z1058,Z1058⟩,⟨Z1831,Z6118,Z1831,Z1831⟩,⟨(R u63 Z2840 63),(R Z6846 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4236 u115 115),Z7515,(R u7 Z317 7)⟩,⟨Z1222,Z5448,Z1222,Z1222⟩,⟨(R u71 Z2019 71),(R (R Z6332 u16 16) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6959,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z514,(R Z4480 u107 107),Z7637,Z514⟩,⟨Z1484,Z5596,Z1484,Z1484⟩,⟨(R u48 Z2259 48),(R Z6538 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4779 u76 76) u115 115),(R Z7803 u104 104),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),Z5824,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z6755,Z2576,Z2576⟩,⟨Z3691,(R Z7253 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R Z7438 u16 16),(R u65 Z65 65)⟩,⟨Z1095,Z5245,Z1095,Z1095⟩,⟨Z1854,Z6172,Z1854,Z1854⟩,⟨(R u57 Z2946 57),(R Z6864 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4339,Z7548,Z334⟩,⟨(R Z1282 u90 90),(R Z5483 u115 115),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2119 121),Z6368,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7037,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4568,Z7714,(R (R Z572 u16 16) u28 28)⟩,⟨(R u63 Z1560 63),(R Z5638 u115 115),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6588,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3534,(R Z7147 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R Z4817 u76 76) u107 107),Z7831,(R u26 (R u20 Z878 20) 26)⟩,⟨(R Z1735 u38 38),Z5974,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2620,(R Z6780 u16 16),Z2620,Z2620⟩,⟨Z3741,Z7291,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4015 u76 76) u107 107),(R Z7461 u16 16),Z141⟩,⟨(R Z1126 u118 118),(R (R Z5280 u107 107) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z1898 102),Z6228,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4387 u107 107),Z7581,(R u1 Z392 1)⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨Z3355,(R Z7071 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R Z4603 u107 107) u115 115),(R Z7745 u28 28),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1590,Z5685,Z1590,Z1590⟩,⟨(R u48 Z2402 48),(R Z6680 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3593,(R Z7178 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z943,(R Z4843 u76 76),Z943,Z943⟩,⟨Z1758,Z6014,Z1758,Z1758⟩,⟨(R u20 Z2686 20),(R Z6801 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3787,Z7325,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R Z7390 u104 104),(R u65 Z21 65)⟩,⟨Z1027,(R Z4890 u76 76),Z1027,Z1027⟩,⟨Z1819,Z6076,Z1819,Z1819⟩,⟨Z2764,Z6832,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4206,Z7489,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5429,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),(R Z6300 u16 16),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6926,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4435 u107 107),Z7614,(R u26 (R u14 Z459 14) 26)⟩,⟨Z1458,Z5564,Z1458,Z1458⟩,⟨(R u48 Z2247 48),Z6508,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3434,Z7092,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z751 71),(R Z4702 u115 115),Z7769,(R u71 Z751 71)⟩,⟨Z1644,Z5784,Z1644,Z1644⟩,⟨(R u57 Z2512 57),Z6741,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7222 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R Z7414 u16 16),(R u1 Z37 1)⟩,⟨Z1072,Z5223,Z1072,Z1072⟩,⟨Z1835,Z6128,Z1835,Z1835⟩,⟨(R u120 Z2855 120),(R Z6851 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4248,(R Z7522 u28 28),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),(R Z5464 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2024 u104 104),(R Z6340 u16 16),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3198 126),Z6964,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z531,(R Z4495 u115 115),Z7674,Z531⟩,⟨Z1495,(R Z5612 u115 115),Z1495,Z1495⟩,⟨Z2282,(R Z6548 u28 28),Z2282,Z2282⟩,⟨Z3509,Z7126,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),(R Z4800 u76 76),(R Z7810 u104 104),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),Z6760,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3710,Z7268,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u76 76),(R (R Z7444 u16 16) u28 28),(R u65 Z69 65)⟩,⟨Z1103,Z5252,Z1103,Z1103⟩,⟨Z1864,Z6180,Z1864,Z1864⟩,⟨(R u121 Z2950 121),Z6868,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4351 u115 115),Z7555,(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5495,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2136,(R Z6382 u104 104),Z2136,Z2136⟩,⟨Z3322,(R Z7043 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z609 14),Z4574,Z7727,(R u14 Z609 14)⟩,⟨Z1565,Z5648,Z1565,Z1565⟩,⟨Z2330,Z6616,Z2330,Z2330⟩,⟨Z3564,Z7155,Z3564,Z3564⟩⟩,⟨⟨Z897,(R Z4822 u76 76),(R Z7843 u104 104),Z897⟩,⟨Z1741,Z5984,Z1741,Z1741⟩,⟨Z2635,(R Z6786 u16 16),Z2635,Z2635⟩,⟨Z3760,(R (R Z7297 u16 16) u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4026 u76 76),(R Z7466 u16 16),(R u20 Z161 20)⟩,⟨(R u7 Z1132 7),(R Z5287 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1903 102),Z6244,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6890,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4392,(R Z7588 u28 28),(R u1 Z405 1)⟩,⟨Z1385,Z5526,Z1385,Z1385⟩,⟨Z2186,Z6434,Z2186,Z2186⟩,⟨Z3375,(R Z7075 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z705,(R Z4614 u107 107),(R Z7750 u28 28),Z705⟩,⟨(R Z1602 u127 127),(R Z5700 u115 115),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6696,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3609,(R (R Z7192 u16 16) u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R (R Z4859 u76 76) u107 107),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1767,Z6024,Z1767,Z1767⟩,⟨Z2706,Z6806,Z2706,Z2706⟩,⟨Z3803,Z7347,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7401 u16 16) u28 28),(R u65 Z25 65)⟩,⟨Z1044,(R Z4899 u76 76),Z1044,Z1044⟩,⟨Z1823,Z6090,Z1823,Z1823⟩,⟨(R Z2770 u118 118),Z6836,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u102 Z286 102),Z4214,Z7495,(R u102 Z286 102)⟩,⟨Z1182,Z5435,Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R (R Z6312 u16 16) u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,(R Z6934 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4448,Z7619,(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5577 u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2251,(R Z6516 u104 104),Z2251,Z2251⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z4716,Z7778,(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R Z1655 u128 128),(R Z5794 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2542 121),Z6745,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3654,(R Z7228 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7419 u16 16),(R u1 Z41 1)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨Z1842,Z6136,Z1842,Z1842⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6855,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4319,(R Z7527 u28 28),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5469,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2083,Z6352,Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z6986,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4507,(R Z7693 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1499,(R Z5619 u107 107),Z1499,Z1499⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6556 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3519,(R Z7131 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z853 65),(R Z4805 u76 76),Z7822,(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R Z5864 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z6766,Z2590,Z2590⟩,⟨Z3718,Z7280,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3996 u76 76),(R (R (R Z7448 u16 16) u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5268 u107 107),Z1108,Z1108⟩,⟨(R Z1869 u104 104),(R Z6194 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6874 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R Z7559 u104 104),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5504,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6392,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z7048 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z641,Z4582,(R Z7737 u28 28),Z641⟩,⟨(R u63 Z1571 63),Z5668,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2344,Z6638,Z2344,Z2344⟩,⟨Z3570,Z7162,Z3570,Z3570⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4829 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1749 102),(R Z5992 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2669,(R Z6790 u16 16),Z2669,Z2669⟩,⟨Z3775,(R (R Z7302 u16 16) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4032 u76 76) u115 115),(R Z7472 u16 16),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5299,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1923,(R Z6256 u28 28),Z1923,Z1923⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4404 u115 115),(R (R Z7592 u28 28) u104 104),(R u65 Z422 65)⟩,⟨Z1390,Z5543,Z1390,Z1390⟩,⟨Z2196,Z6452,Z2196,Z2196⟩,⟨Z3384,(R Z7079 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4631 u115 115),(R (R Z7754 u28 28) u104 104),(R u7 Z722 7)⟩,⟨Z1606,(R (R Z5756 u107 107) u115 115),Z1606,Z1606⟩,⟨(R (R Z2449 u107 107) u112 112),Z6712,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3613,(R Z7199 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R u20 Z974 20),(R Z4864 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1779,Z6034,Z1779,Z1779⟩,⟨Z2720,Z6811,Z2720,Z2720⟩,⟨Z3810,(R (R Z7357 u28 28) u104 104),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39846 ok39846)
