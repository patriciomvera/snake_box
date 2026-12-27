import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 1044957172628963398) (lf 57349)) (node (lf 11476983971) (lf 12885491776) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 125351439925300) (lf 13758931139) (lf 13758931139)) (node (lf 136355080093924) (lf 5903624713299868942348) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 614411) (lf 12885426183) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1008892084880834588) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 8486511185782886891584) (lf 112713499443340) (lf 112713499443340)) (node (lf 991351) (lf 6051225691885624573972) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 123151745187847) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1026926274868150312) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977352) (lf 1035947768177016922) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260681) (lf 6493992592248802672672) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 1026943867054456839) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592311) (lf 981879282807259180) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668568) (lf 792721498568917000) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309873) (lf 1044957170481479718) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 16643981384) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 918834385313693750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 6051225687487578062860) (lf 893005) (lf 893005))) (node (node (lf 112711552966797) (lf 15033171979) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 85767678918684) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 136347495612488) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583256) (lf 7305703368091958116372) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182836931262867980292) (lf 918839882200645643) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 1035947767908483112) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765561280206010400794) (lf 891789699885613068) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227925) (lf 1044943975939096608) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 119857237147676) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 9150611975841031946284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 127554354970632) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 127555698294832) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 14630600794) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101460469257547055112) (lf 8412724203990356328502) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449960551) (lf 7453223273088327909388) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 1116978478555529244) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 8265123215508996046876) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 8412697194487219961932) (lf 5839151171) (lf 5839151171)) (node (lf 893021) (lf 7969732112650693017622) (lf 893021) (lf 893021))) (node (node (lf 100066162565254) (lf 136348502523976) (lf 100066162565254) (lf 100066162565254)) (node (lf 135801968320663) (lf 94565113954348) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839366271999406604316) (lf 972854491231649800) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3473693) (lf 999900283352629284) (lf 3473693) (lf 3473693))) (node (node (lf 35736342749213) (lf 15435874344) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545776) (lf 1008911876090232884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 909823886718533640) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 891820490707484740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 1333088032240467976) (lf 981870486713860124) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 891813890684928012) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 94567060275244) (lf 139277) (lf 139277)) (node (lf 4362477615) (lf 981879282806915112) (lf 4362477615) (lf 4362477615)) (node (lf 14497120404) (lf 1026943867054456918) (lf 14497120404) (lf 14497120404)) (node (lf 3162371) (lf 828752501724708890) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 7114244107) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259563) (lf 864785693569187884) (lf 12819259563) (lf 12819259563)) (node (lf 1008928926708908190) (lf 738672804676943880) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 855785095410728998) (lf 3424553) (lf 3424553))) (node (node (lf 1008894837821505680) (lf 13690830900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 1035940071326974004) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 909834881834975240) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277145) (lf 1071975470918910040) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548869) (lf 3424615) (lf 8781650096957661364312) (lf 548869)) (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 13758931077) (lf 136347495776308) (lf 13758931077) (lf 13758931077)) (node (lf 61030076604459) (lf 6493920523659648335884) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1105992) (lf 1663115) (lf 1663115)) (node (lf 11068532857727317475340) (lf 8043600157037493141532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1035933474525855808) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 6051252713483388846100) (lf 974951) (lf 974951))) (node (node (lf 10403094675) (lf 7113965579) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 7114129448) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 125351439925259) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228309023) (lf 94565114232876) (lf 4228309023) (lf 4228309023)) (node (lf 140752589619360) (lf 909815090625380360) (lf 140752589619360) (lf 140752589619360)) (node (lf 3473717) (lf 909828291207708714) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 125358016593996) (lf 125355399856260) (lf 125355399856260)) (node (lf 126457663250566) (lf 918834386655871030) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315497005) (lf 7305604284502109274124) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980976582794) (lf 16644104312) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 85769021095964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 119853881704520) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456473) (lf 999900282278887444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312389) (lf 1008911876090232843) (lf 10537312389) (lf 10537312389)) (node (lf 11437512780695877238806) (lf 1035951066443415592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 127555160940592) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7969741127546529169444) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 10469851164) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 100060390408244) (lf 106115691389089) (lf 106115691389089)) (node (lf 107598678076771388835266596) (lf 891803990382395400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 7453376415266868084784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298467) (lf 15033253984) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1026920777712959542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040706222) (lf 828753600296828940) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695883) (lf 100059182333963) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 8412724189696705167388) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 8412724216084984234060) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 7305658333195195957270) (lf 1941693) (lf 1941693))) (node (node (lf 85232590831888008332066826) (lf 981896874993221643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 819749695953223724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 720657306387382280) (lf 6510338135) (lf 6510338135)) (node (lf 3211553) (lf 7305793448880598712356) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884652048) (lf 105564659515436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602263833815416992) (lf 112155286896692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 65427854647335) (lf 104465953177608) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244363) (lf 127556503666756) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 105562176487435) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 85769020833820) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132458688581) (lf 9150503900445091135552) (lf 51132458688581) (lf 51132458688581)) (node (lf 13651122103079349665842) (lf 7305766414088694906892) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288604689) (lf 981879282806915083) (lf 3288604689) (lf 3288604689)) (node (lf 4362477609) (lf 1116987273641295912) (lf 4362477609) (lf 4362477609)) (node (lf 52232641470487) (lf 125351439925334) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1008926172627337306) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466222563498) (lf 981879282807144492) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510338141) (lf 882787994900283400) (lf 6510338141) (lf 6510338141)) (node (lf 3195179) (lf 972878685722574886) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 15301640244) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 123151745466420) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 972886377069330440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 7453376422963449479230) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 136352327729216) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535279146) (lf 7305577262904345001996) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81000833945388945089052676) (lf 13691314252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 864776895194464284) (lf 130304007577771) (lf 130304007577771)) (node (lf 909391) (lf 1008918473160097864) (lf 909391) (lf 909391)) (node (lf 7986798647) (lf 6125057704176870785044) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 100060390408203) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 1026932871938015272) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 1117018059967381604) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383))) (node (node (lf 846764701413179532) (lf 136347495776267) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575583) (lf 8486484153190006341676) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 747687700647411720) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 7305793452179133595690) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 30239321546787) (lf 15033172054) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 1026920777310191670) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307430383788) (lf 8781343810401557757964) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 385035) (lf 864776894657298443) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 8412634117704157593628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510190665) (lf 126450951569480) (lf 6510190665) (lf 6510190665)) (node (lf 141303956185273) (lf 7453376399873705295892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256632915856606773254) (lf 1116998269764829248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 819749693805723692) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410617757850) (lf 720652908340805640) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 828759099465662500) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 12214255656) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 1008906378532012084) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 792726996127137800) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 8191327243009885143088) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 136354743648356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 105558888218688) (lf 113813212455107) (lf 113813212455107)) (node (lf 909361) (lf 7305676342096147333132) (lf 909361) (lf 909361))) (node (node (lf 1433759) (lf 126453166161960) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1035913683316555804) (lf 11745452199) (lf 11745452199)) (node (lf 14564352197) (lf 1026932872340865100) (lf 14564352197) (lf 14564352197)) (node (lf 210014640652350) (lf 7305793441184017317910) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10671595675) (lf 1008918476045942860) (lf 10671595675) (lf 10671595675)) (node (lf 12886417590) (lf 819749697295401004) (lf 12886417590) (lf 12886417590)) (node (lf 6376087583) (lf 101165002031112) (lf 6376087583) (lf 6376087583)) (node (lf 3195173) (lf 8191327236412815376420) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516209168) (lf 123156845821996) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5570601027) (lf 125351037042740) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777123) (lf 118759604551688) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061023700435124228) (lf 10470088732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 8043555121041219354652) (lf 11745468587) (lf 11745468587)) (node (lf 5167947789) (lf 105560230510656) (lf 5167947789) (lf 5167947789)) (node (lf 1859795) (lf 1044943974596919308) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 119852807651368) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 136347495776342) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 828759098794573850) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 1026940571136852058) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 104465551409306) (lf 1116987273641525292) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510338081) (lf 127553415331848) (lf 6510338081) (lf 6510338081)) (node (lf 3375405) (lf 7305766428382346068006) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1008926169741606964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 127556905418760) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277151) (lf 8191246189211708604484) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 15033172040) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687883331) (lf 1008906378532159542) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742821) (lf 1044916486805815308) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552868493) (lf 14630469639) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 8265006121918684200988) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 123151745466440) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 6494001592850987663380) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1116992771199516683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716796102272647188) (lf 119852807929896) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 50033349713947) (lf 108859503460360) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 127555698163744) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 105563585773596) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 8486511174787770613804) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 882795691481792520) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 882806693846089776) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 16643981398) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 8412697182392592056374) (lf 5973286981) (lf 5973286981)) (node (lf 909415) (lf 7305631306099873546252) (lf 909415) (lf 909415))) (node (node (lf 81605370723245044590002182) (lf 981870486713761803) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 981870486714236956) (lf 4228259887) (lf 4228259887)) (node (lf 598033) (lf 1026932871938097228) (lf 598033) (lf 598033)) (node (lf 1153058410315186360) (lf 7305631311597431685142) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 100615985488019) (lf 9328836680) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 981879282806980652) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869853) (lf 855760899175186440) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 882806693040783396) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 704552) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 105557948629044) (lf 141300197695665) (lf 141300197695665)) (node (lf 1062977070778040484) (lf 127554757672968) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211591) (lf 1071984266475061296) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 774704900767809564) (lf 22542605918217) (lf 22542605918217)) (node (lf 927853687049044106) (lf 105560230395968) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958563) (lf 828759097855049740) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 136347495235595) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 864785690750451752) (lf 16040452263) (lf 16040452263)) (node (lf 14497235140) (lf 1026940568519524438) (lf 14497235140) (lf 14497235140)) (node (lf 17249018081) (lf 6051252716781923729434) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698143899) (lf 119852807929867) (lf 14698143899) (lf 14698143899)) (node (lf 136352328261814) (lf 864785692227010604) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 909808493555515400) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 828759099599880230) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 136350985551916) (lf 123705863938193) (lf 123705863938193)) (node (lf 6644359235) (lf 112155958018100) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 891817184522125320) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277139) (lf 999910180299456586) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1138699) (lf 1138728) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 85766739230748) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8486484164185122619456) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 1044957168736649228) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 4832264203) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 1008906378532012072) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348809) (lf 9150593986731289870426) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7305793443383040573466) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 1117012562409111559) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559213) (lf 8412634126500250615852) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 999883785980035080) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522861) (lf 7969885243834116915238) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 1026943867054456884) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835916005) (lf 127558247759880) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 1044957172494745668) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3539301) (lf 8781650087062056714310) (lf 90117)) (node (lf 12013854883) (lf 112163071557696) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1117018059967332404) (lf 125907840311491) (lf 125907840311491)) (node (lf 16644907238) (lf 6051198665889813790732) (lf 16644907238) (lf 16644907238))) (node (node (lf 1155211) (lf 12886007872) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 1026906483658752028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129756131049612) (lf 1008911876761583680) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121147495) (lf 6125012668180596998164) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 123151745187851) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 1116998268757737512) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498056) (lf 1117012562409242714) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 123154362876000) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592303) (lf 1008900880974135340) (lf 4362592303) (lf 4362592303)) (node (lf 123709958062240) (lf 101165807435784) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375413) (lf 1071984265803972646) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 13690912844) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263053914246) (lf 8043699250522946633782) (lf 113263053914246) (lf 113263053914246)) (node (lf 892973) (lf 6125012663782550487052) (lf 892973) (lf 892973))) (node (node (lf 6346382602072256233604) (lf 15301927012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 981870486714122268) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1008926169741606984) (lf 16040714443) (lf 16040714443)) (node (lf 206716307144792) (lf 855785094202769428) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1243008891726479364) (lf 105562176667712) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424633159703) (lf 119853881704488) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287405265141786) (lf 999887086058979360) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 1071984265401319456) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1035922479409578028) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426180) (lf 792724797103849480) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440961) (lf 1071957878195994672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 136354072559706) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8486511180285328752694) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 7969732107153134878732) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 1116978477548142603) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 8412697168098940895260) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 8486484170782192386124) (lf 5839151123) (lf 5839151123)) (node (lf 208914994790492) (lf 1044925283570057238) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 819742003734659206) (lf 112159246434380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1116987273641361452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 127552744161288) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 127555698196516) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732817) (lf 868392) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545760) (lf 1026926274868150324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808365639) (lf 972874282441244680) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490121) (lf 909834889216999492) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 1105931) (lf 188423) (lf 188423)) (node (lf 1333091880732508168) (lf 1008892084880736284) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5167996997) (lf 8412634137495366893632) (lf 5167996997) (lf 5167996997)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 918828887084204039) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 1008900880973791272) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 1035951066443415638) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7305649328194964455450) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 136348502523990) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819259547) (lf 9150449846254446313516) (lf 12819259547) (lf 12819259547)) (node (lf 123160269275294) (lf 747680004065902600) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 882806693175001126) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880453079196) (lf 704564) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161584323) (lf 112157300195380) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 972885277557686280) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342681) (lf 1071978769453793374) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 1071984269159415896) (lf 286727)) (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 8043645207327418089526) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 828743704692031500) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 589835) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786243596) (lf 8264961085922410414108) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 647243) (lf 1116998268758081600) (lf 647243) (lf 647243)) (node (lf 974935) (lf 6125039689778361270292) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 136347495333899) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 136347495497768) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189267) (lf 1035951066711900256) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244301) (lf 828753601639006240) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228692) (lf 1117018060974129252) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732417495893667069982) (lf 1116987273641639980) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 972865486348091400) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 972878685991010346) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 13691076684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 9150503894947532996662) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 7453178237092054122508) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 16643981323) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 918820091662532636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978770998051014) (lf 1117012562409111624) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775456441) (lf 1071957876316946452) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 1026926274868150279) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 123152416636968) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489244874) (lf 1071978764957499486) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 1044926384021225508) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 136349911810076) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 918834384642424884) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604257418382180388) (lf 972868784883023880) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3547567) (lf 7969885249331675054128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 9150611981338590085174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 7305658327697637818380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 112155286634503) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1008892085552283676) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 8486511192379956658252) (lf 1728659) (lf 1728659)) (node (lf 17181802684) (lf 7305703369191469744150) (lf 17181802684) (lf 17181802684))) (node (node (lf 10404368998033204142090) (lf 981896878281670732) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653869361651826838) (lf 8043600165833586163756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001951) (lf 738671705165299720) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244321) (lf 7969885242734605287460) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225564) (lf 11543314476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 5771952180) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 107764488110088) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260747) (lf 1071964475802632260) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1368199) (lf 9060401163) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1116978477548240924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688525) (lf 981890277923536960) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023651) (lf 7453340366678639755276) (lf 2023651) (lf 2023651))) (node (node (lf 270353) (lf 1026915279751708683) (lf 270353) (lf 270353)) (node (lf 3288670225) (lf 105557411659816) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 1117018059967332438) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 7231889373497756303386) (lf 3260675) (lf 3260675))) (node (node (lf 51129505521685) (lf 1026940568519524359) (lf 51129505521685) (lf 51129505521685)) (node (lf 104466222563482) (lf 1026915279751938092) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332690051105) (lf 891795194289242120) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 15435874356) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 125351037157428) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 999907975236206600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 1044943977952362558) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 13690830920) (lf 55528357437477) (lf 55528357437477)) (node (lf 47833655337027) (lf 918834384642572342) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355929156955920744490) (lf 7453151215494289850380) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000834017446539126980612) (lf 13690830859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7527136358968959959068) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1026932871938015304) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 6493992585651732906004) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 918834384642424843) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 1035940071326973992) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 51133398212635) (lf 1117019159479009382) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 1044931881311010848) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 10469310492) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 981879283881033772) (lf 12819292335) (lf 12819292335)) (node (lf 7181459523) (lf 765702099425329160) (lf 7181459523) (lf 7181459523)) (node (lf 3162431) (lf 7453376411968333201450) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 15301640278) (lf 56627600613411) (lf 56627600613411)) (node (lf 5973286983) (lf 100062672371766) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 6051252709085342334988) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 85766739034123) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 8486421093999130017820) (lf 1433647) (lf 1433647)) (node (lf 630857) (lf 136347495776328) (lf 630857) (lf 630857)) (node (lf 141303956054201) (lf 7969885233938512265236) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10256777031044682629126) (lf 112155286896647) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 864785690750517292) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 738667307118723080) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7305703376888051138596) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 12885426216) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 1026920777309929524) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474179749) (lf 101166478606344) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 1044953872617635888) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 15435907174) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 981890277923422272) (lf 120410416455883) (lf 120410416455883)) (node (lf 892977) (lf 7453250294686092181516) (lf 892977) (lf 892977))) (node (node (lf 1695903) (lf 7113867275) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1116978477548781596) (lf 12819226795) (lf 12819226795)) (node (lf 14564352149) (lf 1035940071595622476) (lf 14564352149) (lf 14564352149)) (node (lf 210014640521278) (lf 7453376400973216923670) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10537361555) (lf 1026932871938015239) (lf 10537361555) (lf 10537361555)) (node (lf 136352328261814) (lf 9150404810258172526636) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376054863) (lf 855765297221763080) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 1044957170347261988) (lf 3227941) (lf 3227941))) (node (node (lf 106113677910173) (lf 125355869110316) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644342851) (lf 126450682888244) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643271) (lf 122058139484168) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211601) (lf 127556637884486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 10470121500) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 8264916049926136627228) (lf 11611234467) (lf 11611234467)) (node (lf 6241755149) (lf 1116998268757917760) (lf 6241755149) (lf 6241755149)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1116987273641295883) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 123151745187880) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 8412724223781565628506) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 7305703371390492999706) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 119853881704455) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581245) (lf 918828887755554860) (lf 1581245) (lf 1581245)) (node (lf 6510321697) (lf 720660604922314760) (lf 6510321697) (lf 6510321697)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 12214403126) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 1026940568519524404) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 999917870841004040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3318163) (lf 1044943978355015748) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 15301640264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1026920777310076982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742797) (lf 8781316788803793485836) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 14630838362) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 125351037157448) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 105557948628999) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 123151745466408) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765570287955625001034) (lf 111058526748680) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 7305766425083811184672) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 10469572636) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1008900881645305900) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 891802890870751240) (lf 15369789603) (lf 15369789603)) (node (lf 3326271) (lf 891813893100847152) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 123159932829786) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 8486484158687564480566) (lf 4899512329) (lf 4899512329)) (node (lf 7449927727) (lf 7453205258689818394636) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 1026906483658555399) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1008892084881113116) (lf 7449485359) (lf 7449485359)) (node (lf 12396644405983100600336) (lf 112157300277324) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 1153058410315055288) (lf 6125057705276382412822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 819742003734659206) (lf 119852807815179) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 1008900880973856812) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 882782497342062600) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 891813892295540772) (lf 3293467) (lf 3293467))) (node (node (lf 14966841503) (lf 14630469672) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 918839882200645684) (lf 141300197695649) (lf 141300197695649)) (node (lf 1044961022799544484) (lf 101166881308680) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 891817192172601406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 85765396955164) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 1116998268757803072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958547) (lf 7305703363693911605260) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 136348770959400) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 94562832187432) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 1035947767908483158) (lf 14497235092) (lf 14497235092)) (node (lf 17249018049) (lf 6125039693076896153626) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 123154362794070) (lf 14698111123) (lf 14698111123)) (node (lf 16644571321) (lf 8043645201829859950636) (lf 16644571321) (lf 16644571321)) (node (lf 123160269373646) (lf 972858889278226440) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 12214255668) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570650179) (lf 981896874993221684) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777063) (lf 972881979022753800) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 127556906319946) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 11543830572) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 918820090991247388) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 981890278997311552) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 8781650055176219508748) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 112159246352436) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 918839882200645672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 8486529214475047567450) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 1044942876024799258) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638235) (lf 1117012563415990362) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559197) (lf 8486421102795223040044) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179297) (lf 127553683800072) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178801) (lf 8191246172719034187814) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 1035951066443415604) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136355080093924) (lf 130857453862920) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375461) (lf 8191327255104513048646) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 1071984267951456326) (lf 155653)) (node (lf 15235080355) (lf 12885606464) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 126450951569460) (lf 15369543875) (lf 15369543875)) (node (lf 16644907236) (lf 6124985642184786214924) (lf 16644907236) (lf 16644907236))) (node (node (lf 1269899) (lf 12885426187) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292772) (lf 819740898920677404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062962225558880396) (lf 9150593972437638709312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 7305604288900155785236) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 123154631229492) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 112155286896680) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 8486529217773582450784) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 8191093047033168429088) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638221) (lf 123152416636939) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 1026915279752052780) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909216) (lf 882793492458504200) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391797) (lf 828759099868315690) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 125355869642914) (lf 119860458373196) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 8265060179407863906358) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 6272586616372495335436) (lf 7315693645) (lf 7315693645))) (node (node (lf 7526974222789667537028) (lf 15436144742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1008892084880998428) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1026940568519524424) (lf 14966972615) (lf 14966972615)) (node (lf 141303956300009) (lf 882806691967041556) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1243022085866012676) (lf 105558888153099) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11437512784544503578662) (lf 1117012562409111592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 101166210785318) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 828753601907441700) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 125354795368476) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 9150620983040286703660) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382426148) (lf 101166210138120) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473729) (lf 7305766433879904206896) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 125359358771296) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979623499) (lf 1008906379203444790) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902830) (lf 8191093036038052151308) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302667) (lf 94560953106443) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 981870487788011548) (lf 7449468967) (lf 7449468967)) (node (lf 12470404365078690807826) (lf 981896876067078220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105581) (lf 6494001593950499291158) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 112155958018059) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 819749695013699628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 675621309442588680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 1071957877390688292) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293661) (lf 16643981352) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 105560230330420) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 999895880608120840) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 972885284000301124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 9060024331) (lf 319495) (lf 319495)) (node (lf 1333091880732491784) (lf 1026906483658653724) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6241755211) (lf 8486421113790339317824) (lf 6241755211) (lf 6241755211)) (node (lf 811059) (lf 999900281742016524) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 918828887084204043) (lf 3288473609) (lf 3288473609)) (node (lf 3288703017) (lf 1026915279751708712) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 123152416637014) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7969732114849716273178) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 1008926169741606919) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819194011) (lf 918828887084433452) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 792716001010696200) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522857) (lf 891813892429758502) (lf 3522857) (lf 3522857))) (node (node (lf 8265006124671624773776) (lf 14630469684) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 1117004865827602484) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 999906875724562440) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 130857454469230) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 1071984269562069086) (lf 155659)) (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 8265006136212335362102) (lf 15369543813) (lf 15369543813)) (node (lf 13355938164705535475786) (lf 7010429357724455305228) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42334217805837) (lf 1138760) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 8412535038512355262492) (lf 97318390292645) (lf 97318390292645)) (node (lf 647239) (lf 112155958018120) (lf 647239) (lf 647239)) (node (lf 974903) (lf 7305631310497920057364) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 100060390408199) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 981896874993221672) (lf 1466531) (lf 1466531)) (node (lf 52233044189259) (lf 9150621011627589025888) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293453) (lf 7305658338692754096160) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 1117018059967332363) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575607) (lf 8265123224305089069100) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 999887084514967560) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 127555698245674) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 136353133035596) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528773) (lf 981884780365398070) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 7969687071156861091852) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 85764591550475) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 8043699236229295472668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231113) (lf 123152416637000) (lf 5302231113) (lf 5302231113)) (node (lf 136905775325369) (lf 7305766418486741418004) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 1026926274868150283) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1035953265466703912) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489244826) (lf 666609712007053320) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 828755800930730020) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 11543085096) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744817) (lf 100061329932340) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474425541) (lf 999890383049900040) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457347) (lf 8191246178216592326704) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 126459138850916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 1116992771199942710) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1044926382410612748) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 112155286634507) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1008918473831350348) (lf 14698569923) (lf 14698569923)) (node (lf 7449862207) (lf 891813891356016662) (lf 7449862207) (lf 7449862207))) (node (node (lf 10404368998033136959498) (lf 1008918475777507404) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 747678904554258440) (lf 6510338127) (lf 6510338127)) (node (lf 3277089) (lf 1044943976207532068) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919820304) (lf 11543429164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 119852807815220) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 108863999754248) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 909835988728627270) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 123154362793995) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616842) (lf 774704901304713244) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6241755205) (lf 1008911876090413120) (lf 6241755205) (lf 6241755205)) (node (lf 2023635) (lf 7305793435686459179020) (lf 2023635) (lf 2023635))) (node (node (lf 401425) (lf 94565113888779) (lf 401425) (lf 401425)) (node (lf 4362477585) (lf 4832264232) (lf 4362477585) (lf 4362477585)) (node (lf 52232641372183) (lf 126450951569494) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7305676349792728727578) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 1026940570868416602) (lf 51129505521677) (lf 51129505521677)) (node (lf 104466222497946) (lf 1035922479140896812) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510338137) (lf 972859988789870600) (lf 6510338137) (lf 6510338137)) (node (lf 3260715) (lf 127555698212902) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 868404) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 7114244148) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 127556636950536) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490139) (lf 1044957172092092478) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 704584) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834058006599) (lf 100061330079798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 7969660049559096819724) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 1106006) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125925) (lf 864776896133988380) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 112157300195400) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 7305649324896429572116) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 112157300195368) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905995) (lf 76973665779720) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 891813892027105312) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 94568469331996) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 9150566939844758159404) (lf 12819292319) (lf 12819292319)) (node (lf 7181459491) (lf 792723697592205320) (lf 7181459491) (lf 7181459491)) (node (lf 3244351) (lf 8781559999676346351658) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 15435874390) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528713) (lf 1116992771199778870) (lf 4899528713) (lf 4899528713)) (node (lf 7449960551) (lf 6125039685380314759180) (lf 7449960551) (lf 7449960551))) (node (node (lf 385055) (lf 918820090991050763) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 918820093004709916) (lf 3288719403) (lf 3288719403)) (node (lf 794701) (lf 981896874993303628) (lf 794701) (lf 794701)) (node (lf 136904835801273) (lf 1044943975133790228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044239291965446) (lf 5771952135) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 94562832252972) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 747674506507681800) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 7969786163542802956324) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 589864) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 100062672109620) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497435301) (lf 882798990016725000) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342661) (lf 1044957171152568368) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 136354877866086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 1026926274868215872) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317522370608) (lf 7969759128750899150860) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1695919) (lf 9329000488) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 94561490010152) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 1117004865827848268) (lf 14161584277) (lf 14161584277)) (node (lf 210014103650366) (lf 7969885235038023893014) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 120407060603027) (lf 112157300195339) (lf 120407060603027) (lf 120407060603027)) (node (lf 136352328261814) (lf 864785691287486508) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 882786895388639240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309861) (lf 1071984265669754916) (lf 3309861) (lf 3309861))) (node (node (lf 123705863954589) (lf 126455380754476) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 7114129460) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 15570763784) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244369) (lf 1071965575314260038) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 1105960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 8412490002516081475612) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 8265123235300205346880) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 96767761850508) (lf 105557411659787) (lf 96767761850508) (lf 96767761850508)) (node (lf 864788446912544912) (lf 100060390408232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 8486511200076538052698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 882806692369694746) (lf 3482023) (lf 3482023))) (node (node (lf 10478164980977407000588) (lf 119855827992666) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548461) (lf 8043699245025388494892) (lf 1548461) (lf 1548461)) (node (lf 6510288929) (lf 101165404733448) (lf 6510288929) (lf 6510288929)) (node (lf 3440941) (lf 7969876236634862157862) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 12214517814) (lf 6644097059) (lf 6644097059)) (node (lf 42336097181763) (lf 119853881704500) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266164902) (lf 127557845057544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 1044946177378304068) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 15435874376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 100062672257078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 6272568601973985820684) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 14630469643) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 9150449837458353291292) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 126450683002952) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 7305658332095684329492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 105557948629003) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 1008926169741606952) (lf 1499191) (lf 1499191)) (node (lf 12765570287955625000986) (lf 15570214920) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178773) (lf 7305793446681575456800) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 9150593961442522431532) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 972867685371379720) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 909828291610361904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 125358956118106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 981884781439172662) (lf 48933166948361) (lf 48933166948361)) (node (lf 909391) (lf 7969714092754625363980) (lf 909391) (lf 909391))) (node (node (lf 1187975) (lf 1026906483658555403) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1026906483659030556) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1117004865827684428) (lf 1728595) (lf 1728595)) (node (lf 1121531562716496056) (lf 6493992586751244533782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 86871553228934) (lf 9060565064) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015642742935) (lf 1026915279751774252) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 891789696731021320) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 909828290805055524) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 15033172008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 105558888153140) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062975421309026468) (lf 882802288551657480) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260743) (lf 972881985465417790) (lf 3260743) (lf 3260743)))) (node (node (node (lf 882795696851353733) (lf 3473791) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26940786647049) (lf 85766739132444) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 918839882871832640) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 94561490010119) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 918828887084204072) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 119853881704534) (lf 118761350267028) (lf 118761350267028)) (node (lf 17248821441) (lf 7305631313796454940698) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 123151745466379) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819341483) (lf 8265006130714777223212) (lf 12819341483) (lf 12819341483)) (node (lf 1008928926708908190) (lf 999880487445102600) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 7969786164642314584102) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 12885426228) (lf 123708011454609) (lf 123708011454609)) (node (lf 97322144410151951708749891) (lf 1008918473160097844) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288199) (lf 127556100014088) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490135) (lf 999917876880851032) (lf 3490135) (lf 3490135)))) (node (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 85767678754844) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 9150566950839874437184) (lf 130305886822541) (lf 130305886822541)) (node (lf 958517) (lf 828744804740546580) (lf 958517) (lf 958517))) (node (node (lf 3422724115) (lf 112155286732811) (lf 3422724115) (lf 3422724115)) (node (lf 105564995960976) (lf 981890277923356712) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426882121) (lf 1026940568922259546) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7453376403172240179226) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1117012562409111563) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 918828889097732140) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490593) (lf 738678302235164680) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211569) (lf 1044943976341749798) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 12214681654) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 123152416636980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080093924) (lf 5534689831825006821388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391845) (lf 1044953874094030918) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 1044957172897398858) (lf 286725)) (node (lf 12013887651) (lf 119859653066816) (lf 12013887651) (lf 12013887651)) (node (lf 15369609413) (lf 1117019159478976564) (lf 15369609413) (lf 15369609413)) (node (lf 61030076801099) (lf 6272559594774731063308) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1400971) (lf 589831) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292748) (lf 7527091322972686172188) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 129756131000460) (lf 1026926275271098432) (lf 129756131000460) (lf 129756131000460)) (node (lf 8121147447) (lf 7969687075554907602964) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 125351036878859) (lf 10134659219) (lf 10134659219)) (node (lf 1499315) (lf 5771952168) (lf 1499315) (lf 1499315)) (node (lf 16644833497) (lf 1026943867457142880) (lf 16644833497) (lf 16644833497)) (node (lf 3178765) (lf 1044925284241145888) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 1117015860944044043) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 1035922479141011500) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668512) (lf 891800691847462920) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424565) (lf 7305703380186586021930) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 123158993305676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457193447558) (lf 8412634131997808754742) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693613) (lf 7010456379322219577356) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1035913683047874588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1035947767908483144) (lf 16040714439) (lf 16040714439)) (node (lf 141303956299961) (lf 891813891221798932) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10537312403) (lf 981890277923356679) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 1026943867054456872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 101166881873968) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7305658340891777351716) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 1116987273641803820) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604253569890156580) (lf 882796790993436680) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506497) (lf 7305793455477668479024) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829174300739) (lf 9150593966940080570422) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407076245678) (lf 1044925282898968588) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 3489988619) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 9150566931048665137180) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 9150566957436944203852) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 828753600967917590) (lf 2105533) (lf 2105533))) (node (node (lf 10404098780955983101962) (lf 981896874993221639) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 693635708220506120) (lf 6510338139) (lf 6510338139)) (node (lf 3178785) (lf 7305766427282834440228) (lf 3178785) (lf 3178785))) (node (node (lf 10625612834976808796176) (lf 11543150636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933327044768) (lf 1116998268757737524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808136231) (lf 127555160375304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 999906881764573252) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 100064618266635) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035913683047612444) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 918839884214009920) (lf 5167996941) (lf 5167996941)) (node (lf 679987) (lf 127555697999884) (lf 679987) (lf 679987))) (node (node (lf 139273) (lf 94567060389932) (lf 139273) (lf 139273)) (node (lf 4362477613) (lf 94565113888808) (lf 4362477613) (lf 4362477613)) (node (lf 48934106488855) (lf 1117015860944044118) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069837) (lf 1008926169741606923) (lf 51129237069837) (lf 51129237069837)) (node (lf 12013887643) (lf 94563771940908) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 101165136265224) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 909828290939273254) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 15033172020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 119852807929908) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 127556502716424) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 7305793463174249873470) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 12885770304) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 864791191127326774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13355938164705535475754) (lf 7231790286609372577804) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 80999653353768227677749252) (lf 13690830855) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 819740901202378780) (lf 97318390292621) (lf 97318390292621)) (node (lf 778319) (lf 981896874993221704) (lf 778319) (lf 778319)) (node (lf 7986798679) (lf 7969714097152671875092) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 100064618414134) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 1008918473160097832) (lf 1466515) (lf 1466515)) (node (lf 52233044189211) (lf 1117015860944126048) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 7305676353091263610912) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 136348502524010) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 8412697176895033917484) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 127554086502408) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 8781505956480817807402) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 14630469718) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1008906378532274230) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 8191048000041778364428) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 774704900767711243) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 647241) (lf 125351439925320) (lf 647241) (lf 647241)) (node (lf 141303956185305) (lf 7305793440084505690132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47830836371475) (lf 105560230330379) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091735) (lf 136347495776296) (lf 105015777091735) (lf 105015777091735)) (node (lf 122060489179290) (lf 693631310173929480) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 7305676355290286866468) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 426024) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744801) (lf 981884780365135924) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307766132933) (lf 127554489204744) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 1044943977012838448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 15301689444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 918839882200711232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909421) (lf 828755799320117260) (lf 909421) (lf 909421))) (node (node (lf 1695879) (lf 119852807553035) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1026906484061798428) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652382) (lf 972878684648833046) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87421711769747) (lf 1008918473160097803) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184567) (lf 8412535047308448284716) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087639) (lf 792714901499052040) (lf 6376087639) (lf 6376087639)) (node (lf 3326241) (lf 8781541981979301953572) (lf 3326241) (lf 3326241))) (node (node (lf 10625756967207516225552) (lf 119858310889516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 123151745351732) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012120989734) (lf 111063023042568) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490125) (lf 972886383511928902) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40134926016521) (lf 136348502523915) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736874783047434250) (lf 7527046286976412385308) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315497029) (lf 1026926274868330560) (lf 7315497029) (lf 7315497029)) (node (lf 2023603) (lf 7969885229540465754124) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 94567328989228) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 112155286732840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65427317907479) (lf 1117019159478976598) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326211) (lf 7453250302382673575962) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 1026940568519524363) (lf 51129237020685) (lf 51129237020685)) (node (lf 103366039781530) (lf 94565114118188) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332690018337) (lf 999881586956746760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 16643981364) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 136347495612468) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 972888576092618760) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277149) (lf 7969885260326791331908) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548899) (lf 3539307) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 14630469704) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 981884780365283382) (lf 56630687899719) (lf 56630687899719)) (node (lf 893035) (lf 8191020978444014092300) (lf 893035) (lf 893035))) (node (node (lf 112710479126669) (lf 1138774) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059277) (lf 8043645193033766928412) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 119852807929928) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1044925283435839508) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 100062672109579) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 1117004865827602472) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 81371712356360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 999900283084193824) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 10469408796) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 8412724198492798189612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 101166075904008) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 1044957170749915178) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 868438) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 8265123229802647207990) (lf 48933166964745) (lf 48933166964745)) (node (lf 909419) (lf 6272613637970259607564) (lf 909419) (lf 909419))) (node (node (lf 647215) (lf 85767678558219) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 794697) (lf 1008918473160179788) (lf 794697) (lf 794697)) (node (lf 1153058410315186392) (lf 7305604289999667413014) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 84023517546408279781031942) (lf 5771952139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 918828887084269612) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869901) (lf 792710503452475400) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1044931881579446308) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 13690830888) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1116992771199516724) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040516) (lf 891806189405683720) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162439) (lf 8781650074967428808752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 16643981418) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1035933474257174592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 8191120057635816423436) (lf 974965) (lf 974965))) (node (node (lf 7600842271574581133446) (lf 136348502523944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 819749693805658152) (lf 12819226791) (lf 12819226791)) (node (lf 14564237461) (lf 1008926169741606998) (lf 14564237461) (lf 14564237461)) (node (lf 1720439936224313406) (lf 1044943975268007958) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14698127515) (lf 1117004865827602443) (lf 14698127515) (lf 14698127515)) (node (lf 16644513974) (lf 7527136367765052981292) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195727) (lf 891794094777597960) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 828755801064947750) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 11543593004) (lf 106113677893777) (lf 106113677893777)) (node (lf 5570617411) (lf 136347495497780) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 130854232637448) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 972888582535184458) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152083120300038) (lf 327691) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 783720904639398026) (lf 774704904928591900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 8412697187890150195264) (lf 130305886871749) (lf 130305886871749)) (node (lf 135255098540210) (lf 8781559983183671934988) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1204243) (lf 9060286516) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 981884780365135912) (lf 105564995961004) (lf 105564995961004)) (node (lf 1777753) (lf 1008926170412744794) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 891813891624452122) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 119853881704459) (lf 88521223397525) (lf 88521223397525)) (node (lf 1548445) (lf 8265060173910305767468) (lf 1548445) (lf 1548445)) (node (lf 12986944728738600517664) (lf 891797393312530440) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 7453376409769309945894) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 119858981978166) (lf 3422904355) (lf 3422904355)) (node (lf 55530505150531) (lf 1117012562409111604) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1071975465952673800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 1044953873959813188) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 868424) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1116992771199664182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893029) (lf 7305586270103599759372) (lf 893029) (lf 893029))) (node (node (lf 112711552835717) (lf 15033491552) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 918820090991411228) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 7114244168) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161204) (lf 1044926382947483668) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004465157) (lf 918839882200645639) (lf 29139004465157) (lf 29139004465157)) (node (lf 30239992635415) (lf 1026940568519524392) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287955624935450) (lf 666609718516678668) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195157) (lf 7969885240535582031904) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 10469687324) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 1026915280154820652) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 999889283538255880) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 972878686393663536) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 126458467762266) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286921) (lf 9150566945342316298294) (lf 5973286921) (lf 5973286921)) (node (lf 909359) (lf 828752500785184780) (lf 909359) (lf 909359))) (node (node (lf 1302673) (lf 85769020735499) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 85769021210652) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 1153058409375531192) (lf 7305649325995941199894) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100065692762246) (lf 7114129419) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802505322647) (lf 1035922479140732972) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241755165) (lf 909804095508938760) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 972878685588357156) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 15301640232) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 981890277923356724) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062977070777794724) (lf 891809487940616200) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3293511) (lf 999903583229689918) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 918820090991149084) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982089117834) (lf 8043699256020504772672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 8781442889593360089100) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 94561490010123) (lf 3288473613) (lf 3288473613)) (node (lf 3288719401) (lf 94563771711528) (lf 3288719401) (lf 3288719401)) (node (lf 14094467220) (lf 1117012562409111638) (lf 14094467220) (lf 14094467220)) (node (lf 141303889002688) (lf 7969714100451206758426) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1286173) (lf 125351037157387) (lf 1286173) (lf 1286173)) (node (lf 12819341467) (lf 8412580083304722071596) (lf 12819341467) (lf 12819341467)) (node (lf 123160269373598) (lf 127553281097736) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309863) (lf 1044931881713664038) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 589876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 1026932871938015284) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 891820483057057800) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178841) (lf 127557845844056) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 1105972) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 981870486713958428) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131049668) (lf 8412724209487914467392) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 119852807651339) (lf 5570207763) (lf 5570207763)) (node (lf 105564995944592) (lf 1008911876090232872) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769417) (lf 9150612001129799385178) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 6125057710773940551712) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 1117012563684425818) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 747685501624123400) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260721) (lf 8191327237512327004198) (lf 3260721) (lf 3260721))) (node (node (lf 15235063971) (lf 136351656640566) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 1117015860944044084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638249700) (lf 5682263784414951669772) (lf 15638249700) (lf 15638249700)) (node (lf 3424613) (lf 8781623065464292442182) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p36657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116e044845aa31703cc0f050e9817243a4099445f8112117a8c4c06b0596035a8c3c43b0975455e16c9156a2fb067c03e917ca30b030c06a82f8a3070b64324480f901e212c8c0c8590d9d1d7e190875ea2ff12a42b2517d82020c84881517b807a024a8bcc0c305f945d6245806107aa45d28bbc06122eb10d420e47158e2a02e28b9c6f1011d45c62518648a2df0b5432447158e2a1bfc03a471b8e3602e28b6c061026545ae06882f8889f182422751698dfe1f52374c0610dd1459e38880b8a2cb08b411e51638d6a0d52414c84b105219a28b0c0570255457e0308259008201c28aec0d301a219228adc0e304b60adc3af51598b8219328abc5e90c9945561cc82fca1a3034c06885db0c991d7e03090ef0fe61d7c11d8013000e4342877c0610e061cbc87750e7a1ce09023cbc8190f2d1d7605c875d039d454e13c82f4a1ab006405c90d50dc91dbe3f9876ea2a3041c8a7413f80d204fa8a7c069037204f28a4c069020e45223d9c8330f6545360fd82aca29701a48a4c1ab02791f063ce87c0a28f0e9c17e46f18de202e28a2c0530526450e0fd82228e271c4c05c5049817212ec8248710a1bb07e486e51418dfe1c2a89fc535097e151428e50b980d642e2134c07f04d144f688d913b84be1d8c41e511b8cf2446a89cc2e3074544de03080e3032e071c09891358e561d2a899c0f305f944c63eb879d0e1d44be3b787f30e1944b6078829b05e944ae16582fca1ef020c078829b21ed44a641c87a2a24f0b2c12651258d3e448e361883710962122890c4070b79447e3c4876390461d8a88ec069020e04fa85cc2cb2171446e340869ea23317e42f7511790b21f9e42587e6a22b17e42dc51138c6617ba888c2e9073920e641d88388e331c6405c510f8d16152436950bd81de42f242ac85710aa427a886c4a90c91442e2548560a2130b6c324413b80d206dc09d476790861d9a883c1f10b8e090a3adc8330eb544163a586ff90661bfa0a0c069028143fe032825b21fd440e03180b921d204da880c67d062a427434f50ff807e01c2384c8450e1140de33486c3206e209a87ec6f90da543ee33c86f9213d43e680d87faa1ef014c05150f3908a1da2873d0e70eb5438e0ed83c88eaf019487946f18e22210c38346ed8f8202e4378871a8dc71d5c3af86e30dda1bec3df90e28f771c5405c46e981721c4438a86e30dd21bec3dd90e3a1c601d287ac8330f7543ce0f8823ca1e306040ef50ef80e2001409850ed811e0bbc384877d908a1df2875d0e90171439687280b88e5720cc39550e98e56439e4198714a1cb1c5c83181308f031bb43c050e38012107285ec083030242f2393c8430e4d4386031804101c6437e03890bf817242fc37d50dd85ae01ac196824c8e73206439c50cda19a1d5a86dc19d0261436642187568e6b211439a50d7894215923dbc8430f6d43564228712a1a71d1c0e4475da17e1d1a396c72d10321d72868c13100e2433e39390cd90861bea865c8450e3d41460449050a1931bb43af50c790b24316425880e82770cbc09d50c381e20be2116c75f01721bb438c4225844a008411650c183e208ea3bdc2ef01721dec85fc8430e2142f602880a2a17701ac16b90b983f2093285bc06b05ae07e412748218caa1bd637a8820a16b150c2c350b38d021b44858d01d0d3942be03683df084d42b60118037044542ae36886f990aa1be4423c8470d8542a64e690a789fa272a80fc4a50ac91e46340901e8def1bdc3c850a58406081433b43138236083418950a3812e121a850c6830d39427e34086d2a13b20dc3c2c84b0f091bce41c86f30f460e7284dc68f082e13ca84cc4c709b5425e34b86db069e1aea84ad0550071424e34686d28f1b215c3c6509181aa158a847c85510ae1e0a82bc3170f0f1b0c82b87869fff13e420b8ffe905720ac33447e590ae1f92846c1db0b111f6e42b87daa1170dac1b6830d04ed422641d8786a10f025c0ec818ca10b0b4413b50838c56101c23f50818a0a1b6435b507f90aa215c40d507d8d1a0e04192507b83fa07ec1b7507986d60dbc04381fb05a609da83bc4a50d7941d6085812aa08b0f9c82250738112127c1f3845e8d7f1b6435f5071825600cc114506f8db21812836c37506dd41ae05f80c30ab91e4e4218792a0d30de436550678186034c0f05065886637b2211c06d0845418e40c872c884b1094830c5d30bba19da82fc0c9019e00e282ec61f20b719ec2d590598d861ffc82bc83b109941560fe81ff0ced414e036849f08454146250845ea09f12a406b46bd835e15720f4c6950d79078e0f480bf03c5413606881e4a09703cc1db82fca093210c3e85047859e192a822c089093e115a821c6dd0d95157e03683df0849156e2af80d30ab54106361839d1092212c3d0503f8c5e40f61be86caa0770dec36550398a6e111430d851b0d861f9481bc857108d40d630d84450c2140ce33c869f0b4a40c641b87fd90961ff2817c5370c5240b6142902b8d861ddc411884ea05318bc36550278cea19b40d881b3068d409629b84450a41408e29a851ca04319e434085f70c66407e34f86d1203b20d480dc85710a9406608b815c8d4319e434386a0a02f13242658038a02b08041688254a02714d42a284bf0a3540468088c1509fe30ba808c4fb09fa3062807c2e70c460a1234ec6790d39) (ReplayFast.packedGroup 6 0xb3417c524383460c840985241857a07c487f86fb0ece09ba91bc0e1009211c404950f181e648dc878523f8afe1b2a91ec5090ab9179e01a810b021a10ac2f1c5e30bce19da91dc5090ac948e62638530a46f42f415083bc87d70fac1f48676a19b433411e43bd877a0ed436552358eb608ea919c1ed22be433411d521581e64852918c6fb245f123c3e2522d80d206dc06b522b8b661812914c819244f00cc095522587621b2a911c31d0281488601e843b08e201cc8a08090a4230e5c1bb9210a43f0b3c17c51a180d2468290ec0d103bd486e1669132a4330b043dd52178a12053290ac3ab05f9484e0cf8146a4230c1c1b7520f874e0b3417e504f8376413a838c1ef04d641c410d520d879a106a905c035084548260e48091240f1c243a452058952476a901c4a508550f761ee87aca09f0b6c8275201894a10a28ffd169097547f688281c8a3f70f7c8fcc4a50845459e01e80db22cd47de2388090a3eb103c01b8228a3e70c543c287a1073947c62ec842aa3df16cc8f6c6b50c0947ae2988564a3d31fb428d51e7854a0a8c36551e58b82180a8f1c3df0845478601b840ea26b1f1438d86fb0f8201d4004841a8adf15bc27281c9226a04ca8efc4ed026d434e3e290d2a3bb41ec11151db85b6192a3eec7dd03911c8e39186eaa3b300a411151d7a0aa08aa8eac15f0245474e3778782a37f0f3420e51a98f521b0a155c1ad03bd0a9e15586c9054d461e30f87f8a2fb1f4425d517b838e1f768ad874a8fb31f743ec5177836e05028b6c5b30449459e047912f04d54596385915b8e42048a883c6c30f520e7a1f2c3e507c619da876c053054a11f405350e783421f1286dc071219e436a870c2db072d41c63a9876aa0cb14dc3fc4851856e095c06f80470502214242bc10702790d2e0288181237d0d0e1a1866f0695214e3b68797071502e607680b890a301ec87646f180f61bc2427c06522c9213603290e6884b01b421246ed89261bb2371c0670dc5212e0cb90e09093039c8c3444f8102113a422c2c322f9210e03391069077015c8384833832e46a2418c19722d920b60cb915a905712348bb482380f645ea40cc0570445204e21f906480eb018403a407180c201c2039c06100e501de03080768b4f19ec2d345a98cf616a20a3c07d028d08ee032823a812701ec049426b80fe09aa0a4c07d0291053603e814c883b019c20e408f80f6023a225c0810895106e033841a8843019c210441f80ce107a0a5c07d029508fe032823e84870194121423d80ca08f2120c065048104de03181368267018c099413580c604d2098c063026111260408448889b0204226409180f6024218cc67d06310c5e33e8316863719f418d43158cfa0c52137c07f04dd1a7e33c869e8d4719e4351426d80fe09b22d5c67b0b55168e33d85a28b4b19ec2d2480d907620aa404c83b10111e3e41d878e8ec320ec3b047ff90761ffa3fcc84b10591dce42587728e7f212c39f46e790661b9a3a9c8330ea51c8641987208f8b210c8b346e190861b823d5c8430f891ea63d587a88f171eac3c547798f561de23b2c7ab0ec91d163d587448fef1fe43fb47ed8ff21fb23eec7f90fb91f3e3fc87ce8f871fe43e147438ff21d0a1eec82307b9202e4118812900b208c405480190462002377c8570ddd1fce42b880c8fc7215c402479d8f3a1f8a3ebc79d0fad1ed63ce87b48eab1fcc3aa454190321502262c81909891fc640c87f08fc320643f0474d90321d32372c8450dc91ec642287b08ea321143a846c390a61b0a417c8510d8520b642486c2904f213c36147ef909a1b0a334c8310cd11f6641786688f5b20b433446ef904e19a22a0c7ef0a8113163ec84c487bb1eb41ee40198dde0062375c6eb00311b9e37380188dcb1b9400c46e18dc200628e8c19f057e0e2a860c0652181436e080806321b547260ca91c8a24f01ac8935085810e42128e7c05720e9115e04484568157020c05540a78106029a126c06b04991166044845888bb022422e425580d60952128c06b04a1093e035824e84a701ac1294277810e09da0a1c0690285029604180a48147020c05140a9810602a209ec06902794066042901882bb02140ae442780da109a214c06d085147361f39052a02b01ac80a471f8dfa211438f8122a39718ac36551c980fa03ec0b08146a38f0a248e2c7890eef208c3bb50ff81ca43fa8e1c3bb0d9618ac11351bf81de020c05280a303be46fc3178379055147060d58140a37f03bc04180a5014607840ef862f0546410a3bec2b901d20e6c17747698efa1da28dec6dd23770de481451b98182192a8dbc62f08fd1c462d9840e817302e42b8871110861d1c17381cea36b014409551b3835e15ec0f051b18af6078a215c06d085546be35a8506a35b15ec3ccc1af0ac50f1e3f98798877f0f1c36383bea35715245c047cd8f3a1f32399c8430e6546a607c8130a34f0abc8d2c0f105f9468e10a9032a34306ac06b519f83f208a28cec0bf22af030c2b2464d894e455a28cc2d50c99144e28c8513206d02e6076848f01711c5e38b80b8a33712fc81c46f18de2024a8ccc2cf05f91c8e40c8722a32f01fc88151958a92336a8c9c7b70df51bb603080810dda45d28c8c7ab0f520e8a227c3d5089d463e2a48cdca1cf439c05c50c1857a43023e3c8450f8d463604382c901ad)) (q (ReplayFast.packedGroup 6 0x2222a0fc06d283e10d421d8eaea83f01b46ab842d1aa9507621a843b1f814dd634b834f26e9506e21a8df8a83301b46f984351ff5505e25b889ea3e70c0c8f9541585d20e8a75dc4e71d7549361e6924ca82701b40358da928233c9c12e8f5aa81f01b4035940d886610fc6d451d3a3a60c52a05c25704b2370aa04d3690629501e1e683faa80b0dfc1a654038dfa1ec41fd4d6f80da01a46f98d6f09ce37aaa00c2430e5a04da9ffc0cb017a079c1bd81e0a7fb18e436753fb87324fb29fcc38121264fde1ce87a910c14fd612b8dc6a7e718b493552d386fa4b4a9f8c15703154fbe3c28316a7db033405e82fc914b2294444841711294fae12d82591e614fa612d8874a7cf165c2f953e580da37349f1c2591e754f8600d802904514f7e38087bd086a106c9eec00900e5494e0cc9252a7b70adc42753d98dc608f29ebc6710cea082a9eac30727a70dd41b553d1836204f2217c3cd085e106a9e7c1ed279b0b1411e53cb804600ac0188037202e13729e4c48b08c611241fd93c78f661f229e2c4a708554f0e2f0932ea783034c06181e6a77f0b4414882f8a373030c8dc53bd88f24eee1f08456a773429412653b781464ed61bb86caa767145c0a6512f856a44ba9d8c19d020204da9d7c063034a1c629d6c3ef0ced4eae2949044a7530af412153a7881a015c2de53a589460fbc22c53a3904e202c30653a190161faa9cfc7f30f054e7609e834ca5ab0dcc96a539b80d6093c01780d6a73320dc9cbc7fd0b454e36312938ca72b1b7483453938d2e17fc35b53918cca0c629c7c58f0b454e361fc85a2a7174e2c40085a50cba199434f909d06314e2e3c4883d0632198434f5389835a4bd29c3c6170a8e4e1c331865f101f203c30653878a8e185c96e9382a70b1b1424352b38c3e18dc2c792b30c194e0e29a85470a354e0631a85910c194dfe1be862f01420ab29bec381073d3f2e7e58dd708623f529bdcf571ece18247b753798ffe207a9bbc69526eb1b6c35c50cda19a01d29b9c5050d754dc610985aaa6df0224042852e8fef00bc12645778fee15da9b6c8370d3d4dae18b878b10821a729a6c083010e0ab4153862d26994da64008788a6cf0c0c18b5365810602140c7535f86f6020c042935ea6c73a240b18e02a56f4adc36153618d0e449633c9124a6bf076c0c6535d8b1e16929adc11b031d4d66044808524714d5e041808503194d5600e802f044517462e88676904320844135353904e20042d153519016183a9a7c2ad018e02ec17e534d803a00bc114533fa4da183a477c6170c4623ba193c687064d1bde3c5933e864f0c9c34e86f710814d2e01e80732282208a9a4c6371fc54d1e406885aa68b031c05d82f8a6871bd441353418cf2498a99fc8410d3d38f60b28e3ca67b0b44100824ea677433c098533985964cba99bc055014d4cd632e866309e54cce363830d0feb19dc104836e8a8b404c27d85450fce1fd42bb533180fe0ad438c532f83f2093a996c06503da1b82995c10121d14ca616181a70f754c9e078828f014d4c9634486d0a64703cc0d680d6a64311dc365531f81e64c760d780d6a63710ec7e24ea588763a9298cc4a708514c5e16482f8a62b0edc1d48fa4883304040ce80630e261eec88186e50eb6106412153138c3e4b4242ac85510694c462c79032a61f16ac986d0310d3d4c2e2c785a8a6134bd406b808506dd4c1e1739040a60b499430753038caa4c0637a883ca497492c20d5117a22e147297fc6d925fb0d4435d52fb807a119c048512f84fa023c8978268a5f3067408081468fef1fdc41752f7809a048a97ac08705a6035a979c0f9020237fa978c6e50df943a603190e8a5df016c976c5b304514bae02d8038a5d31674973c6990ced1da615a82ef0ed209a2972c1b1021e050a95cc49f257143ae0cb90eb02694b8e30792e186fe4b7e1338368a5bb1fb442f87eb101618dc30692db8cba1b3a96cc36324214b5e15082ff81e2029a17bc2ff01820bda96ac38d060e0da2969c0a103214b462c685a4a59f1f8c3fd52cd8db61b2a965c6370da14b261bf910ea58f187c42352c58ce216da961c2d3072d4b062ab8458a57f131c26c52bd8a0a426295dc4a90c954ae61f3842aa56f1d140ba52b58c5a1b2a959c5a325631ffc40852af8cfa209a956c8170ef2403a955c3030f160c52954c83722354a9e30c9266a54b153c29152918c2e4a42951c4c709bd4a8688d88390cf24a7e31087eea53b131c94dc40709bd184642387f30c214a6636e8580a52f0c0c1c08326a52b209c4058612a5271fcc3b852918c6e1842947c1db07854a361bf836aa5170fcc26c528982ae14b2943c59b00714a162a3851ea50704a426f52818b36166401c41738a7a05ca93fc4c70a5549f60ab927b898e14b293cc08100fe185c3085277a2520e7a93ac1d903aa035a939c2e7050d49c61ba86caa4df1de4144526d9016209a935c3730d9549a60fd8276a4cf020403f925ea4cb20e44085263a2461a720b9c07d00f607140b95261a27e1fa441c869ca4bf163c309525d80ca1efc87a90c90f76003c11e525b810603bc06b5259803e088a92bc0550149495602b8228a32710748c98074a4a70ae41cd838aa4a30ae41cd924f8e320f1c1c5524d808610c420e924ba32601ca924c62f0909149e2939018a48f030c0608648a48b) (q (ReplayFast.packedGroup 6 0x40c036806909ae3a9ca358e7c90d3040c2a1806b00d200a443491471d66354c7d5849928ce45cc6e18d6d1b5603b415b842d09da378c4359255275e367486481ed04ae08ec18e83211bb6256ca2d858092b7032c05e943d12b545ce7d584e311293eae03680691bd251b46b54d53886a10fc03689631a2e150c03480291f563b5421d80e7091e096c15b81a51fde49544c5804122e6354c78f857110da212a8b9c0cb017a01b402f85810b061b740ef815f030239bc03d828122e5427634f909d062d516e06680cb0dba0e5a980c0e504b60adc3e290e90df600140384ecfa602446a759c06d1d9e10d421f8eb29d9f01b4a2d8d5690d3040c036806910d23b3c6e68d6728be3742767c06d00d23b3c7e78ecd28db139444a4ecf80d210dc767946b89da22528a3c06d228e51a621a843f1f9d519e21a84331be921a6081886907724fb2434c54310d21614a0b495b80d2362c6b6857109da256a434c0cb017a0edc2c081e6820721a421a810291af07c4427487fa6d216aa081c103282e21fc43488d7087e01b44b180cd0056006c0148fcf08763fbc92a85891e964bc436585af2096103c7d5862f08fa51047375465857a1d5a919c2592465518ea2e80e500da01ac7938e4b00820a04411914100e1517616e825b2825235e36e88d7086a01b49f6944f887e3eaa46bc4351a2e0adc12d886f01ca235c6b7c1a30ebd235e36c941f11ad21be0368069087e3b52434c87f282e040c0368069005235bc8a3886f1bd2345c6b58ded0872377c92a8d9b03da513c36e86d90afa4fb46c38dbf01d6095ca2e84af10d1517603693ed1b7e346446b86510f21513e036802924aa366c066802b0036162497886cb0b5e412c2078dbf08fa18bca208d3c90df451c6b780cd0056006c01484331bea10b42468de324aa3674437858925e21b2c2d7904b081e370c23e862f1a825106140887a90df01ac6d581ed00d235b406680cb00be1b7436c857d27da362c6e1819701d60adc12b88691bb60e5c18e823b0eb61eec4378651216521a615b819700be0c841cd823b10d208b2a0fc85522354bc6013801b030604aa8a3c06d1b9a10cc6e84de184ae4f6a6c9c4d9098e1592491c27d0502364a473c92305ce239a6b7cd6f112921fe43f8103228e378421684d71bc93786081941710fe451c2bd8579085a4bc46f084d71b954bc603584d71b4d37866f092f109ae009c00d8de70d961ad4a2752f1817a006c26b8de70d6a1814315862d0b62029c6cc80471a75378603492f109ae379c6b48d85032e03ac35a8db5891a017ca0f8db500fe0af43e287070c0a033c05e802b003618ac31685b1014e11646cc8d3b1bc209fc2338092a83f033401482770c5a1812978c6cb004e006c978540f819a02f417c533582ae0c1c1b5514789ee21fc03680691ad601ac6d48dcd282e37ac2bd8d87032e03ac6f68d598d6a017c43188a9112a1a1488d883520361f6c36986cf09e60b0c19084910986439243fd4171ab210c428284f710fd356608194171ab215e427b80270036141444a91470d964bc61bb812aa28f22a430a8685086a1a7441b88350ffa1f6c99a85a3114618ac6aec4b31121356e21a8f1c9ab301b421a84d71fe1354e06580bd00da07840f3815f03020e644288e6e9a93198418b4d47906e1e149b34d1780da01aca078f78931710fc7a54963887e3ff2081c10300da355c21f843b01ce507c2e4806d1aae3acc75a8ea70d6a01ac74e88a910c6017c203889511461a1434e8837106a1ff43ed933509e6169c26084c3008207b4978915e8b9301b46ab8eb5283e01ac74e802b0036103c2d994411d29040e21a81028b8b42642b243d989a214aa081cd5d096e50840358d4d00d235146a880cf00be51746a4819728be356ca0f8d5f091a10b407586b50206105c27584f107b217141eb807b010201f46968d591a8e14a49de45c580d6353406680bd05860adc6a991471a9d0f5e0cb87170e321d3486483d687b3356c6a886b500d6353468b81ed03ea04146a587fb106a16cc2d3869d13150f5e0cb8243063a0d641cc81ce820b07d40f986ee820701ac6a680691a8a345c02f886b12c60f5c1ec82c306421eec88190f5002a040c08284210b921714a3043d99a2e1e421ebc5c7058a1eec87a8421002a0f641eb910306460c7ca30c69d0dde20d2a2fc4e7112951762bd945b8866356aa2cc7bd21ea418c3dd800d0265515e2c786190b494fd62cb85b8907f4fd46d747c38f8620faa2ac6050c06165c2de5453819a02f4302862d05f1514615b805f0e264f6c37285c90b8a040c08286ef106a1a74454544f82560dec1ad544d85861d7a92ac5b324a917d63c2831a8be317d433585f0a897032c05e81e6a7c316cc9f0542b82d250aa76ed44b1dba059471c544b82d2058471454498e4e04c243fc8a9112a1a143518837106a1e143ed887f062e199c27954478b5e1b2aa22c8650f89510e34086cea883096443a543f8c5e0284243543d8752079aa1dc3d508914cae0ce932aa873032c01393b502b950de41b94358f0a0c52a19d4311a9234b40b18d46a86350c469881651ae550c60b481611a5d50be3fe942d842e189c2d5542ba2ca0242a14d41d1b99464e00b80072325509e0348d70a7e30ddc9f85425808601cc1fe87b10df94dc63139370a84710ec7685421a82e) (ReplayFast.packedGroup 6 0x1bec37e86b521b2432c091801301fa08ec19388a88647040c05c80e3007e01b40358069096e07243a586ff0e420f6487f83231d910f6603680691d960c8e07c812282ff0a8c0bf810301c602e401f806d0236033405e806b00d20f6425b83231eca3b34a0b941d032e3a840c893e521da410c89643238172040c151843f064603e49fd83dc864701b40348ed506463b5a1eec0e3007e065c8bd43d9854621c2191c6b51cfd0a8e05c816902be040c071806d017a01ac034805f003610ec21f82a306463b347648e1f1da23b5476b80a501461ad423c82791cfe3b4c7658e6d0102122c87f825b0df61c0c3e2878103820bba191c15f0172040c21d82a302d205fc03680bd00d6006c1918d171eca392c7b98f7d0d6a02940518e7f08f211f47ad8f770102122c1ec8d1906ca37647938f710572212a1ecc6b51cfe48ac1544323832e02e407c815f020610ec151843f02d2038c01f806d00be0f646908e611ce239bc35a8e7f1cb639b487f825b105a1d7c37d86fd06460c7c734872706ca20c4728807f248213bc3e284c1088e164c1ee43d98196009c0ae817f020601b405c80bd00360294051862f10da256c8a39417283a1b2c2bc847907b121b674e8e6d017a006c05280a30c5e032c013815d032e10ec071806d08f214a47d38ff10d96096c4168571091e1d7c18e8db51fce516c4364e9d9cda065c071806d1d3a12bc6da4e9d80fe02047c98fa906ca096c3af8fe89cdb01b415b82c3057a3e941b28f869b6b02f400d80a304f2065c07c80e3007e01b402f87c50e26439437d90f300e243fc6ec82311a3209a47c342a382c2057c071806d017a01ac034805f00363b747748ef71d6e3be4052819708f211f477e895b0102122c77990ff056e42fa0bfc1030172038c03680bd00d601a400d86c90d8e505c2c385891cda36d40af8161087605fc76e8ee91df202940518479052e0a8c77e8ef712b63bb4771808109163adc6ec82bd109536d608180b9282e1b1c2c4858710e239b42b380e3007e01b4034817f1ab201c4380874d0392065c0ca8eb69ab30dec1be80cd017a36d20bfc4f70a8601b4035806902fe392c70f8e611ce2065c6ac4e6d817205a41bb88709b6b0bd46bb8dd882ff02f400d817f1b693766a2e806d282636de12c8f329aef006c8ec41038206225269ec2b70e2d13a60b484e89a3302f400d8293014513be03f81f10dc913a606e8090820702e403680691ad6040c6f484e51bd6046c06780cb0b89040e27b806d282e01a46b58d3d0af637ac0d284ef09d2123c282810311510f4e36583b306b5040e431810300da02e40348d6b01f201ac6d48d191b9a033402f804d0d3a412c41a8dbf020a0adc07687bb21ca1b9c18f83d30ddd34f627b806d282e02e408d850511521a1469e85791bd6153c081889b07e64a8a69ec0b900da505c2b38d8701d634f4365861511521a140368d190172040c34e8d77106e05ac3fc4d778172013403680eb00d235ac0cb94170ace03e43ee4d3d80da01a46b5819701f201ac6d48d3d03921d2c3a4872b0e6a490c6ec835f239235da69ec06d02d234f405e801b02be36d61ba80a29b0b05a49044d578cda136a69dc04501ba50aa3e1c5b7088319c426f41038d3a1f0c22040b99cda02e40369173017239b40818d3a9aab36142168d869a7701b46f68869885a379a081c869235e39b405c886902060334065806d00d2017c0148eaf1d3a479469d8ddf1b0e35ac6ab8ead034a0d2c2478d3d00920384238904b1b7e0adc378827904fa09dc6db4d3b819601a42168d551ad236140d28ead069614146f38d3b01c236d40238d990b6218121a5d0f1217a0a641a551e59cda02e403691729d3b39b405c806d1d3a45ce6e68fc1885a372a7c8c3651ae93a7673680b910d2040c0368f911aae37b435a81bf0a86161c3628e9d28a93ac615b8eb09f23040c05c8e6d28d63d26034842d1ad13ac615e8db09d5f39b405c806d00d636a42168da69cdb10ec7364eada5e248fa750d1fd00e13a7635a802906b620649ca85069d2b0a040494e6d886a02e4434810300da01a47e08eaf1da20694073848f1fe61ad474a8e9d1e3a4bc42bf86cb1d4201b40358f7328a63e9c12d82b71cda479411e4ea180da01ac7b9802903e207b47c88f49052a2062736c06d00d63dcc15b805f0eb643243dd933100f63e44736829921793a760368fc11fe61ad427b8543037e22a42c386dd27da220c7d38651073642ca74ac06d235e3fca6a2c5970b6d172641e86a2817302e421a88690b92135c05c810300d2351427684b31285172643484d70b9139fea29895ba7da0ee61dc92248b93101c05c843512b6357c8f688688173256c434810322e612dc0368d571d6a4ef435a80691cfe069424780e700d63a7402f80b91d621eec3ad86050b663a5412c81ed109608ec746831d06420d541d48eac817301b4a338e8d0b9201b42a184610172384423c927e817301b40348e7f1aae4ef40d2848f01ce017c03d803d0e2e1bc43a680b9039e4fec750546780da3ad435a8543019602f428384d10afe14ac29685c9264250f61d9817b03bd4ef6035806d1d3a0adc1618ea11d5a49561d393ec9d63033c036807b010238449de8eb0a2e7135c4344fab8c72172a759c63907024c92753c0cb004e39f61bb815c9aa71e2c18d495b90d2)))) (q (q (ReplayFast.packedGroup 6 0x23c11a8435026e05ec1dd84070ca64ffc6c786b50831194e36586b3064e106621a86051b1d0eee09b870c864f0eeca25417b819e00ac23b8458826f02e4047823505460384022843501f2033c015850502f6363c2bd941b09da04dc22c417b854602e404782350a0a13440708045086a03e406580bd02f64f842bf857b031211dc99081370766105427681df1b8a367c1be9440831300ac06780cb017a006c20784570b5e14b4a1e86ca82f70a8c05c808f046a141401580cf011610d400d8327081e115c2d785b31afa062436386dd0af239fc0bd8d8c8313023c21a806b1afe07b407080b9008a022c03d848d046a046c2c384150a8614a46c09431031235cc15b88c110a210641c0941e864f10d40458477080e41bc2c383270a5250e220ac3b906b505ee1588d8109da239a09bc461019602f42bf857b26420ecc0ef815f02f602441aa870b063a1cac9d88137034a35e21face7f1b450c7e0758197091a03e402f871907ea105487290c90f8e073c0e4831f0ca61944174816102d64f6c3ab81f50e42346c81b47218892112c28e93a10c1d1c460758197091a105487281cf06420e72386c4b3096e25322e2c52902b913ce36386c9017a006c1ba93b68983065c07490e887eb1ca41fa8712895b13bc389444784d21dbc99844158e961d1c39587c507eb1054099435f82d2058471642a3811e10d4151945f011d0c9e08d9431031221c2151c08f0546105444a42a381720a8c6c5806b1b5608d4193831d0642376c25b889f28b61622193c863032e03e402f832701d64392193c06b1b560adc1618dc324aa376a151c235011e02e4216848d1bc60fd4151835f064e03e402f813121ca1ca403d80810006432c6a08def08f212b21afc0cd01da0d7a193c0b90236033c06581a50b8a5062151c08f046a02e407c848d064e01ac6d580cb063a0c846ed90e10546111c6e142a3854608d2223c6511bed0fd60358dab019a0adc1afd04b1b850c9e0358dab00be0edc1d48dc31bb60adc07683210346218c8724235864601a46b3808f28d608d419191471ba615eca1042358646023c24680b900d2359c07c806b1b4a0334065805f1b06218c0cb80eb096e0c9c39592431066372418e82350e2e1d340e78399072d08d60358da5046a21d2193c0691ace065c0358da500be1d2c3dd81c905860af40b08dc91f2236ca191c435011d0bd61d7926a820706942768132811f01b408182f5283a01b417a8fd300da0bd4081806b1eca006c01480e7011e1bec8af92ed1e75023e17a8103017201a40368ecd01f2023c19380e7284215ec7e881a5091e0fd42bf80bd00361ccc2238f9b07560c8c365835f06ee0dd477b80a325f20594730444780da01ac7b2805f04b60adca2243f580d201b4766806b1eca017c1a18fbb05860c8443390e4864f040c036946905eb023c081806d05460c9ca27832705ea02e4081803f00da21bc07c83f5088e345c12d82b721fe1bec37e90d921964f844c581ed047a170425684070bfd12b605e801b23aa0292223c06d12c50fd6036896301ca00fc0368d1704b643fc37d86fd0e4e1c243a893e113160fd421f8e6e87eb07b4015801b07ea0a04230821b0b42103a1fac06d0122024c0b28e9504fa0fd477183651e5d0f6606580bd0036077c0f080a3014a11f49ca4327820602e404782a300da0bd419393e11bb21ad401f806901ce01c437d8727088e4fa476580f924864c547d2944b07b215ec18e8fad034a04c2223c06d064e4f8435a82a3007e01ac0348ec91eb603e4034806d00d63b24073886300be376403886fb0e4e111c7b882b903461f14256848b1122518c23c8f76888f01a4036806b1d920ea41ec944b063a15ec09881a51ef50fd603680691d7e3d1c07c924287b30ea41aa432785460c9c43183d90752512c2bd806d00d6017c7be8faf20020adc07390ff034a48c21ecc32700da01ac7be8faf1fd60adc073825b1add0c9e03680691dad0bd6081806d064e040c03682f50d6a141c081806d0172023c17a86b507b222a433c84f7007e032c05e857f07ea1b2c1d981df030a35641be817b01ce121c43d83550d46224418e88370c52436c3fc84731c510fd6081806d0172023c17a86b5115213dc08d861507ea076c438867909be131c44a889b0d0a14e493143f5811e040c03680b905ea1ad41ec88a901f213dc01f811b019602f40ef815f0d4620d43ed812309be1c7425e88950e4e1a1427981a502620c748b143dd85ce0e8a1ecc06d00d2508a193c43b1fe50c8e06680bd0056006c17d862f0c5a103a17ac43f08763fba151c3b727d9061606580bd2896077c2bf817f830a1b2a047c103017201b40bf8f1505463c44047940f0542256a047c06d00d23ae407c806b1e1a00fc71c80db05ea0c8c385808f04f235dc781871f22bd0c8e17a806d00d23ae407c803f22b50bd60368e3901b601a475c80f900d63c3401f80cd017a3b741938f1b03460b0c19092430ebe1cbc12c83c71e060e2c1cc82f504f20a341918f0e864f033405e806d074e0d947879153064701ac0368f0d03e20af406d807b00be00ac00d82690ed61dbc37f86e70e1a457c4118f0308c20fd479087111e390a8e081817f00da01ac9f48f0c82ff02e4081803f00da01ac03482a302fe0c8c05a819703323b347648ecb087e43fc12d8ed51dae) (ReplayFast.packedGroup 6 0x202c42e86d09b6b49dc3504db1881636be11085bc9b5b3a8c75586cd1d51368e41c911a9b3f422418b4d918c724c926c6c20d063536263fc92a89b0b018c8754d7995a62b4455f85490c72017a6bbc01b11ed35ce34091249adf4a4430b926c9adb0b2417e4d67a4ca4a426a0c67b1a8135760e281709a8318646a04d598cce0c5a6a0c58f252934e689186a29a6f13ec9314d358c3e185c600456f833615ba699c6891f5534c607393de9a5f0f3c9e44d2181be44ba68ec61f2715346e03293288bcf129c2f346ed81ce1bb2431c61f10c534660238e949a2f18dc9c34d1583424eca658c61725b9262e07091f692c70b34991495b897e4a924a6c5352509250e070922092470afc134444f8926113a421c2c110851e4633c87908eaf080c3ab44ad80b612b21ecc48b07b10c8e1658322863f06d418f4909836a17120c4c0f1031113a602284e8920f0b3c82548fd8c324c2a47cc10f27a1239e30b938091bf0e0484948bd83764382411c0db1045149e0da852690db01ec03f88bf115e21b445e48c788b6116426388c587c2137a460c5c70e1922a633185208a5f055c29748a582ae14b433a836e914703040618277006e116244fc4a905aa035a44dc11b09bd21ae4358832912b0b741e24891842e0a2243ac89111d921ae43a886b096624fa448c62d1311220e0ed858690eb020403f8875252121ee0fc824c90eb185433e926c90d719f430a808100fe21ac315895524da4a42438d02b050d21ae435867d0c2a2624936886f810201fc948486da4ce085c937881690d71854436886b0c5e2554933858f10221ffc43188cc90db185403f807b042e0a243bc867d0d8521ae30a88ed24ce163c40887ff10c62312434c3070689218e10a85a4906723e441984b311f920ce431883290cf136433686ba90c718bc46f82e5118d214634586ce9067242431b883311be1854040807b00fe0a1c3b887f3252120ce30a862d120e242493390c5103a1952416c2130c4e4b42409c2cb04a51d7e019801f04511d5e19582508eab187c2d147518ce617ca397c0e50e191c8686780728e23128c28c470da3264f62329c1f1275119167ed8fe50c123e32321c6170c42187c668435f86be38f476f44f38d32109a278c6390c6e32c2277c36f051a41e2275c4eb102637d2275c43512c513069bc8654895b0a342d9822783f6089a20cc0e109221bc2209c67707ca0fd62cf803880bf1a0402f43d9879e118c22443d7872e0dcc1b743d38bb24f121ddc20121090c9ea08825b1b6d0c8e2ed8252863f128429485608277043c09d42a38c86035432242358c721b4442d878f10120c9433285cc84370b2c1274189851e061602a80a2826f1a0c2c693990d3d04163129032811f171c9e6401b820a006c047843500d210cc6b6410580360c8c0349427011e041409b93e11ac104de034801b064608d4a1386b51cfe35940358d6304ae21d2082c4351e91006e0478435003502e60bc80a48037006c1518235011e02e445486b510d102e600d82a309ee023c05c811b00da01ac44a88a509da13c426f869d0cda19c441a85f7203618cc367405fa1621b3a00dcd5d0172006c25b886301d6065c0478435046a03340358461026e04146a18daf08f211f46f883d5030a371c02f83b9009644b46d04185891a10d407c82b70982105c27684f109d60c7a02fc08f07aa10d468e806b1b5e02e40cb80eb096e04dc6a18863091a03e411a80cd00be371c1dc912d110636840f6932d00321bac3a387cd20c60724225924302d6185c8204137808a3612082c4070172006c15182350d6a22a433c84b7113e218c0758197011e123421a83f309ee03e402f88a3112a105c20984ed09e213ac34e8837106a21043fe87a9026e0414025818503124cb4388874705860e740e7418980d60fd20c2c19700d605ec69a8dad08fa15e427986ca82f707b46f0410580d6017c6c88e7f020a365415b83d6826f083430f85aa8037023c2468435054608d409b817b003646bc6c7401b817a00ac00d944b27fe0c9c0c2840f0d9616bc31680a71a8506161d483b700d6006c01486cb08fa11dc315862f1a6a350c69b8d391a7e470c35a85fb01da0adc0d18321010234cc2e08257109905ee09b808f086a0a8c11a80b902f615fc0c4821b1a860f6423e81db0309086e35a821b0b5e181210dc0cb017a1b2c1d9837703bd0626151857b0afe023c21a80b90056006c20785050436350c9f08189009634ca10dc0bd00360f6405381db0c5a06120c4c2a30056006c268840f046a023c246843509ee01ac9f085af03121b2c295841507663a9c0c28d2f1a7e34d468a8d331a6e01f40ce83d503da095c076945082f7123421a80bd00d600ac00d8d7f1b1e34c435a8e7f1b0203b415b817b081e029c05285a10b5e16cc13c837d1afa1b2c02581ed04ae15e410d8d8d0eaa13b443593ae82f710d469884791b1e1ad41dd4137811e10d415180b901f208d40228137282e14140bd8d8f1b12119c44883bba10618120bdc5050056006c2bf857b02f6103c1dd85af07a50eee21a8df12836119c276894282f715ec070808b00f6123421a80cd00d6017c01484830c5e09dc0bd8daf1be236e4a0d83d5057a13bc0d2871282f701ec066806b00be4f84825817b1b4637146e08db11d6206941ea84ac82f7248c43d41378546)) (q (ReplayFast.packedGroup 6 0x3764a3a91210ce2165c6a48d0b0a721a0ca1b8acaa8eb014ca17c6df276d48fe71686a29dfb14ec29a8cc48a8b4b2491f92c91dfa189c5b08b9314ee15145c44efda5923bf467e52c98a7a14d45624db58d02132422f80d3099619d4336853518f633746da869d187a20d4a3a901b25914f7e8878cdc9abb50bc41b45778a7a19f44178743141e35749ef853d0cfa07142bb8549146d4ff66668acb27fa2e6aa43cd11174e344c62682170c4e46bc9b492d09abb14f46ae548589f613fc64f5483959e189c53b5451959e29dca288ad2a84f085ca134f038a8e3c0aa40c53b0a6a3302a3fc217042a2b8aa3ec549270d51eea3d85370a6a333aa3dccf90a76331aa3cc357078551de61f838118f951d61bb836928e70eec9ce547188f21382a37c6990b3e19da684ccff0a6a3422a36c217042a2ba2a35c54f0a8e339a566d46b19f214e4566546b8a6a14f4563546997ba14dc5f8546787760da2a1cc6710cda50e2a31c09d28c31024243545f81123be401c83e1090e05f426f545d86de0dac1698276a8b72fcc29a8bf89503516c540853917e1516e29a853d14fd367e33c8d9ea8a7310429a8c38a8a31a0410b8f72a89f512c630853718e9512e29a853b18bd511610b8ae0a883199c44d543d8a6a298254cca970a6a2a627b8c6c109b2137c27b811b0d3a3dc441b5439849217da9f7c69d09be20dc08d93eea86f0ddc26c84df09ee046c0be869d06de20dc18093eea8630514a15c37f06d9352633c87ef2112136426f84f70236352483753fd8a7e4ff2a13c7ef113742243ff8319113616a2a11c4c709b242641f0941980b2103a6cfd06f0fde19846cf54178cd619fc890869d041a38b2a09c59124cd50461088b26a483490447e540f84262bca53ac6190c3a29d29fec82f011a1d0c3e793fca7ff02349fec47502ea226e1f9889aa7f70c1c1c98368a7bf13dc9ef53e9a70234329f2d3df26cd4f86074817a9b6b0e043508db5106a15ac80d9092a7a34f4429d853d15614f7e08d9098a7b314fc53153d1999214fc56453cd8d32104a9bec1c526f94f269e48bdd0a7e2a029e4c53b0a7a29ea9decbdf0a7e2a0a9d9c4c72763016c02b84dea75b151c3f4885b129a4a3684f81452519456e33e915aa7530e0482053a38c824e048639324a743153c9c3539f860e1a5c33b4dd99bb209da379c6f30d3d4e661838370a7170e048f9530d8c324c349c75387a702431c98d53798d061a14676536d8c4e1fe2998c21716a14cb610a91f295b3085c10a8ad8a0b341649c74dd98b363762955c78b25554ca63ff87a2a6471874417531b8c821a24367531586024b82985c30328c14bc62a78ce0a5bb084c81952ab8cc20c52954c30106d14a9606a9295806e09da945c14506d94a1e07780a2a50b4e7c18a528384ce4b5293bc30725aa0e3434b834f07760d12937c5490d9d499e20b84fd24ce1a72936c7e31069499e41e88050b95497e2c6868320653dc63c290c51ee20c5a6f0c5910c82378292ac5bf0b72102c9435241a6d20c6a91fc68120dd48c69fb8eb0a44b0c1c910c6990691482610b8fa99f521a828fec217060650dc34e51f7877621a274ace9506d147b67508bc4a3cb4b8436851d9838a279a8eac67d1b11470e10b91af86060c52452c377114945ee1f693ac9aa7085c6a986c2a2e7209c4059380a2c70dcc96651238c32448a8afc61d0c362cda8add2ab0d85451e10b80cea25f0dcc183838d06d544b689686270c4a2df2896cb9f0c523342891c61d0c362de287fc1c5220d43c61c09106a1d74da418c50b1841a0c52842c4cf02b614b2837c67d24c5400e18392e89fd30f9c24f84589fcf50dc88d4fcb81aa0e5a71ccc071c722f5a7ddc303097e40da7d7c68b21f93eb62c786191f5741642d24fa9860650da7d2c58f0c324e8a7c9c3ed022e417c22f4f9189fa286a7c3c4fd0d393df634a85f69ef707145224f7799ee13ec66e4f739c5a1a727b8c6650c253d6e044901709b2136c1f08f49824e00e27a3cea71a013cbe6818cf119663b2c6894f278d16153c87e4efd9dfa2b3a78eca451e3713fc50d4f1181a60e5a787c1c513513c3631b854f00bd3c0e2a48cd89dfb321c2a28ce89df310249414ef386f24b32774c4f725153b8e26f8edf821204aa4a0c01b128136d61c08db4927b006c49e4ed5a8aa16fa69bc6851a6d3b4e67e8ecd8c3e34e2765c6391ca13b2608d83169d7f218c57e40cf86060c62015c02b019d3ae636c86ca9d6f186492f4e7f9cfe2ffa758c68d07021b42067c0cf08bd3abe1f7845e9d5b1644341882926d922a620b85492005196e45486590cb6184c9d085209153211c94a87e511513aae7368ea99b46216a753c63921653a961a38ea38362043c0ae4ea187022ed274ed4370d453a561bf86d09cff345c5fb4e718bf2165c72d4e6f8b1a187c9a94d458bf235126c1c6b51b0539462a78e509cc317e47304e6d8d124ff2730d3751cc139a62c788629cc309342f84e5b8d2a17b2644c6391911394620b90029c9718e47e54d519d4a354271ed089063538e63208fca9c5b17d441b4e298a9e4fe270fd31b1ba115160e285449bef008c1144def81a2079a42ac8550d39378620b85ca9bb718dc02f4dd983f616f26e4c4230bed371631b90b29b87016c2434d479a8e1a826e0d10f17d936e694886371b6f) (q (ReplayFast.packedGroup 6 0x99c0458286990331d4a278c6d0c56101c2a78d45270e32028a3c36d028a0e0461b895b185d310e61b8537184a18ac2038d45185e4e84621505b8c56101c6a24e3d9c7a1dd27ffc7a10f3e43147bbd01b1e9f18dc306865d0da13b8e17383770eea1e8c807828b04ce022c1b4819106fe06fc1d04e5f8056110c36f86cb0c5651ec22d845d289e1a0406a80c3094600dc01183ed07c218dc17380a705f63d6c26f8f711cbe13dc08d827f1ee53b4e33e87ef104e42243bb83190512022c9ad4d53842246ba680c68720dd33b63fc87a107452b4e3118ba693070dac1b4815102a651ca454c6710cea0fb483c845d0c5616f22bbc039061a104a228c45124fa131c2968145130622a45cf8a4919da34043188ad3096a15dc66a4d0187e62e7c23b8d010a7a354c2bbd1630aed354e5cf8ba71a22085c82d4ced88a2131c26f811b149222a45cf89830a5a05146768d530aee49dc4eb853d0cfa1fbc8448a4f228e27f26a9c53d173e19f45d38d531a213b2e96a838d23ed33b6228927d135122a64c1845124fa131c2968ced1152101c6bcc4b51abb12dc64a48a988a249f4263852d130633b40a2867d088622a46bc8d59105e1d0c3e78ad314564ffc4eb4ad3896a2ad2454c62b08a2131c93e852d130633b45698623174e35145b782a317464ae45c4863911512b4e2638d5d0c56137c08d81450cfa1fbc41788090e862b4c0ba808b090d2b4e31584df15a63b8c6a28aa9274e2b4455f858b082e34ca6aec53d1a0312dc5544ced828a131c33e84431736343c676862b080e32b47718d452766342c15192b919ca18e420b8f4f04222caa4c1c45124fa131c4c194371a020fcc5cf8d5d0a7a19f4a428d389abb29dc5678d5d155134065cf84df09b2340427b811b0d365142728c2171b471a04a45498388a249f4263852d028a421433e8443130633b46ac8d791a7212d427f8c949af314f429d8ab499db35649fe4983811211544c18ced0c46523a676c4c7080e136427b84df023633b4680c53d1a9133b6203862b0d3635e42cb93329307131c20384d909ee137c08d862b130633b401c8051090d33b6203862b0b364cca2a2c4b5198911462288545149229045cf867d088614d4a1784bf096e327a2a2c545080e2b2e1f0845c8a8b41cc22185451596116c2518efd0cfa33b46818d591ce23402676c67d19da3566310862316f933b6423901b0fca404c6ac8e7119da151c7364d59896a3352565c545159618ac33e8d591a062e4c6a286231a03340442386890c72406c8c786ce9ab32b2c31590731b46137c08d8e510c463562728cba71a8a0a8c5d18b6f1d962e226acc67d108e1f943f79089088635649c14da38c5600ac8398089088612f433686710cea13242de85b708be035406184a31bb2121c02980a3202e4edc1bb81f920f60da42fb814502fa0dfc29084e10fda1abc42f8d911a252b2e31590730a6a4b246818377276a351468082a30c722b2c6a28d010ce216dc66e86af1ffe32a22a2c67d088633dc5cd8d0f0c461514666853719ca12fc417854f23d115163158d451a1633dc83982a30c721512565c4d9291a1abc2db45459a8a342c6728e511959114633e8acb08a22e7c2a283f31b4614d4a4787ef0ffe1a049a0942d1b6b13fc6574da3972633f46548d5d89fe35743514545959611442a24b9f8c46187c5cf45459b6a151426c84f70cfa47546a445458a8a36d41b9867d088619d47698da327593b4e7bb8ed2a85f20bc3f693829b6b1b0429a8b9319fa085c66e8685291515162a283f31b6a14d4a4294929b6b2e4ca448cfc8a8b1514321845d1dfa0fb46a445458cfa151426f84d9023613dc6da85351b3e47567668623173d36d65c98cfd042e34722a2c4430992117c06185450c2a475429a92c91eee36d22a2c487285e027402884e109ee1512a17c69b285d524e33e8ecd173e33a431194918d0a41baa3acc7b172633f461e91f385ce3d1e10b91f288a32b2c2288f4728e9523e25b8b6e9e8f18ac20383731e8e137c26c811b09ee4ccca46c40709be18ac01586730b360fbca2e845f0212034ca2f815c9e8f18ac2038373005641cc0448443097a19b43388675099216f422f907901aa034c251814520323764243946302fa0da480b84e106fe07e427b85f70d4620dc7a387e70a6a1482228cacb08a251d622e8efd07da0fbc1f0941789be136408d84f7266618546cf5333a66616f2228c62b080e114422f83ed07de137c26c85bd023613dc999c20d247d1146203862b090e1144061802b011251d426f84d90236014427b9417276e028c093817d266600e2a3ac4070c56121c061869b0ce251d42de4acb959650daa45d11b206620dc3329434a86f2e6c68382170c46347408d948907e650daa44c2170c464c3ca168661281150de27084f719ca3a74342866520652b2e5cd862319ee19f4565943708b6117466680d5006e0fb41f0853704ee1fbc96a9089188a0c0c343831724c6046c27b84dca86f18aca1b845f006e008c1f78223224150de3158681080e03540618dd9090e4b546228fe70ce2137ca1b90a380a2028a7f3c3030c5644841068fe695972e6c3118cf71596117466683ed07c214dc6a44acb880e18ac5cd862319ee1a6c243948908be0fb41f78d490b7a14e4a3a90a315955226203862b0d362e6c31180d50186) (ReplayFast.packedGroup 6 0x216c3fc88390a761a7427d8cb49fcf15245174d498a8e14d433e83770d86211c87d878b0fca0dfc29a8d49232a19d488090229bb311448414975813a020c31589751bb2320c7f38c3ca3bb0ddc2a386810d3e20dc41a87850fce406c369837f232a408c0a2836b0cea19cca0b5195897a199c8ee51478a9231aa880c14506d53dc618186871ee1146e28d8a3aa16319b426886b6a0072e341738cd70d1647a41bf8fffa7ee1b427a4c38d060e4e72641c6710b3616647a484de8a373ffc2038c830a36185c33e83770c6e400c31b84070a6e51ec5bb8cb71eee153c345944f0d9e49dc42c91010f0a0c0c587903584220c527bbccb70a9e3dda7ffcc830a36114484186170cfa0ddc31b8fff2007209c423880b20361f948018cb710a3153c42850038c6e111481a8f4f0c1a099c1bf866306da05148124fff8c6e19f429b947b196e153c34584bf0d9e216442d87851eee513c93b8c25060620342c58591199617e485885ba9eef32dc34586cf10c21ea45bb82e7073a4fe41bf91e918493766041912f25aa05f46ec84df04ea405a72fc4e109be1abc962451b8c2e146c20383770c2e19f472f86370cfa2ddc6c4911b0f22398441b861106fe09ec3c2826725520c52671c4450a6e35bc413884704ce202c80d8ce306d13d6e25e84d89d2b20e434f451b88a2146c841867d1b121a041bb85371d2a3094181869f0c6e1a0441b88350c221e1480d8267062e1b4408d837f09be19d41b44e958d024b54133869f0c2318dc41b8835218a406c948850d2885146e340869b0cfa0ddc36f8c3b0a362ddc31b84450a6e18444238d4904ce406c33a8e9498c3153ca21451b8cfa3d6ca278c61108e352422287e5097a146c2a78c6c9eb718dc1738e61a606446a641c45119ee39846878b9b0c4619f41bb8ce50a9e1a2c25f8f5b190649dc36d8c4518760c0c6668537108e43f481b901b0fca0dfc2c58e6d0d9e14746858633028a17e434a85ef07760db27adcce50d16153c5cd86232106333429b88472036237c87e8521188939865cd86230cfa420c6668e5f8a6e36226c6c11b1b19336e1248c818be617bc2b0c4a7084511461bb808908a2128418f8561188703440dd908a987718ac9da452186fe47a2228cc3b0a4249f42288c43096e2da2621c4431a2d30ee290927d20e60ddc228867d088618746218c811152116c2518e711956397c29d8827108e202c80d93811876336c31b868d24dd397e65a947d198522a61bb862b080e3ffc36585b70d5e1364270848702fa22a2655c5351cbd32062288521188649f430e83770cfa110c65588270d86202c37a878b1cbe18dc6b78c810c1a117433283ed07c2137c08d831904f6195272fc8470fca209c4058547129a4e0c0a286630cbe184c87e8267285532ae015853b0a6a320422e947b184600dc01183ed07c21a041818f5b09be13dc08d936a99030ddc31b8c81228e12dc6554c81987e30b402fc54909f6017a621c61d24fa19f42218c81188647a41bf839322e2397c413884710163dda72fc53520e639c430e84432746336c63c85490c6e0b9c17b8fb698873204183861d06ee19f422186df0d9618ac22d845d01aa00dc1f683ef04ee400c33b83690cfe0dfc72f93a321fa151c8ca4521a4fa0ddc2288443188632042908b4d171a39845c191f7897e153c658851a9cc32e3429b8b770c56451c9668b9c8a4349f42288c431902187473085209cf7153c36748c58d0e1a7a290c67d108e1f9480d86c30f16209c4058377088614841818e7b1189477676484de9cf70c0c31584071ffe42c42de45218a4230da730c4510c3a49f46218c8120e60ddc33e84431cf64b34315845b08ba035425180371cc24404181868d23ba32fc2598ca2a3bb14dc9648ccaa20330dc29b8c249ee308348804e7ba3ee084493e8b1d23ee114493e8637088614dc8ee845b08ba51ec65b80c30946008c1f683e10d02153c0538f7104fe39ea952d055044547de93e8a3b08a249f4621863719020ddc04484430a6e47dc1bf91dd08b632dc06a84bf0a9e422c65881450a454776228927d188618dc6408377088618ac9528fff22423f9c673946b097e32c4291814528c64772964c8e70b224e1c408850b10194a966238c2f0d02153ca21885b1072404434e51f7a3ee0c0c34686d1286a21628fbcc47202242ca640d2d51902116c952845ca28f3f9c7ffc67129193206203862b005644bc96a81531bb2035413a845f07da517a621d27d06ee19f42218c43171a2d7430b8fff08ba2ddc1f683ef0a6e209c4238c811016406c3f2939f228d3ffe30b862b080e1b2c36f8d4517064e845cc4c43a4fa0ddc33e84430c3a310c41388471016406c3f28fff18ea148631b92911e9e1834133837f0cc60db40a285209fff110c33e861d1886209c405927d108e1f9480d837719023ffc8a3d2911e9e099c1bf9146990319f4361878b0dbe320436583030c56231618b845d02360fb44624fff888647a4671c37f1e9d320633e88271016110c36f86cb0c5611741f683e11a924fa48018c469887187493e83770886397c64082e719c63ffc1c08c429fff3ffc1ce4ce385ce49f48398ce323d31a5c183898386ee260a671c44306fe0e4c1ce91710f421e7c73890c52036239c67191d58c6e1a2c368518f86ee1dd43d1839d07460dfc0df83690322))))) (q (q (q (ReplayFast.packedGroup 6 0x34405f80d305f6192471e8faf096e2cd27d7d4351eff18dc1738fb69c7b12dc5dc4db7a86a156ca578db706a23efa6dbc2db06a24d22354c37703164ccc06881ad211513e62288b9f09f20ddc1b5837f2a1a1144354869717651aa627c945f02360ddca86855b08a21fd426986a897672cf433e8a3d1e0614d45d946a986d60dfc1b783bb20f23dfc78194e90d4b14d425b8ca489f31144a84837706d651741b782091f624e7c96181ad031a022c01b87f50d2a034c215867f0cf6517c08d837f04ce54342ad84510d52136423e84f9276a1a942758b871c7a2dba5c3c6371b6e5452354c37706d651741b782091f624e7c96181ad031a022c3fa869528be046c1bf82672a1a156c35490091c7a2e1c42c90c51f5e523a804c2a30cf650d46e0863720193ec6228950908a254342ad837706d60dfca2f84d30cf619b426a8fb109f2046c1b7826720124e4c3628487011638f45c388590ff214d44e7500986ee0dac1bf836f04ce4b0c0d6818d0116527227cc2a309f234d4a1a8dc10c6e40227d8d45f02360ddc1b5837f28ba0dbc10483bb04ce00dc01990792a1a156c6408f7f1f62030c06992c3027a079c1a4818d0d62022c3658615293b38f4a478637293a54562c7860ea93b2044405908910ba527418b4fb1a2de37227bfc2f709f250d46f98fb11ea23dfc12c8aeb05ce2b52a74c67d21fa198482b4faf8b1e54425d9cfaf29d12cf65e18b3d176650d4a89c2e727f137065fa8dc10a6a1be25c3d10f1b222e1a71ec2171c7a0a22a88c6370c1d543e10a94fe8feb1fd4a2e550d898e39fe0ab8377251214c46218e7e973f185c5cf550b8f5215cc1d055098c322e7aa83c7791005541622a939c90e30b9c4385503842626baa80cef908024e72a7fd1af29fb4da49ae54fb896e285aa7cc30329ef085ca7ad40926b953cea6d839ca6a3209c2c79350a9e333f45c985ab29df1ffc77154ed8b221a4431a82390b9953ae22f84808abb12842ae54e998de4c1c5c254e7894645ec22f54e596fa470c614512d82ae48e2891d1232259538e3f287faa9c30fac21554df85b24ee2a4bc685292d537625a8c66a9b71bd43d252618d0a4982a6cc113027d2d561748b54a9af0b9c1728afca9ab128422d54d385ca1952a68c6371cc1533e22183f308fd20861738820a99b1f9428e54cb85d22b82a64d4a700aa063aa63c6371d6153161dd94c3865a0da2a60ce7f0a614b0e1b792c306d552fe3448c9ca97b0b9c32a54bb8fc6206aa5cd4b916ba0ba457154b985ce0b9457f52e3903a206c862901b0d9e1b5432e92e2a96f207440d90c520364a449708f4ea96b18dc34686cea9671a34a58c63723031fe48c054af872e422aa56c4a108b152ae16c824c8ed707bc373876b04d152a62cb85baa82f1a042a38974a2bf457ca0b8b40a94f062c0c780ef014d4b9e2cb92e6a94b1b0c3c583150cc2498aa51d4a30c3618745bb54a3999a18a45cd5305a60a1a7a8e3d1c706295286315809d0816121a142c2e5050908d63468234a93f18dc3c84f8986061a1c1924e639f3a398c7c480471a41527633086d0a9370b8c1ce5495865a5252621c0c51885526604180890905525e2c8863524cd222600d8888804b021401293fca92b01ac1dd9493a73a0da2a46c029041609d406b40cd819a4eda2f8c4230be151a604280c5018e0e5c9fe48a9810a00bca2e445191521144263927d02ae14c42508e5e88a31144454840728d1522609384dea0f7164431a860e91530ddc83d88a89cff12842b144f993be13e44f148a99cfe22a42289469a3ee508625b9420a86b15242a38be6a84312d45e448a99152420a8fbcbf117d22f745fe9469088a47da73fc4512842477473f947d286a5222066c0cd04ed522633c94691a7151f64f3947389f6278aa2fc37726660daca28c1ad0315430e1b483c50592430a73fcc0917ee2f942228e7ea86b4ffca15c6791a715086a10942b285f141c26c542b8c560ddc3388675224241e40be8486a843141c27054178c522f8a9ffc53b0a6a2f6a9fec36b06da021c9ce53e9810a021c1b64a1589f613fc50a5357817603140f39356a76f0ddc9ce8039275b054ca2e53a7943213f451853a1972a44fc5c5518f85ce463a9cec30d061e00e29c1c59b04154d6e17489c4a0af19f482b53338316063c07781e6a64b0b9c5ca52c985ce0e72954c2c904ed4a2e3428687185d49bea33834ca1f7211c3f2902488a30ddc228907b898e4d6493e81570a62128462185629cbf101c6ecc3e108b135e6340936a995711146554d59861a166c33b4545888a345a228c451080e47742a24c838a922b4e34589758c6e1b3a477c6372885146e2c8864125c64c92228c51b08a225d42a28ad311de185c3118b9291df18541bb86cb1cbe04a447786c10a8e508464185b70b7a1abc11184d9061a41ec0fd84bd028a05f41b4851d090a0dfc3f68d5910be186c30e910f16e52b4e30b8ad28a8b35e428d867d1bb2151431b90fb0a921a2c36788590ff214ec25b8c8ea1f712d465a4d798a3611442a385350cfa0ddc41388471016406c3f290831af218dc36786d50cba352632f837f0c1e408c133928a92eb146c22883770d36352430a86cb0dbe43ec4ba91dd8c2e35624bac615090a185c4ba50fb8d8247726a4c51b1bb23524340867d148218dc7f3944310b2) (ReplayFast.packedGroup 6 0x153c7db83a12a1a203493b846107b6503c59e43db8b1e186433d815f17e22e3466b8c37042e1a2c1818637181a15047d887cb1022216c30694b5062a154c3c1844907b61bba606c67b1f621fba5aecb8319562d3259ec61917d22cf481748518d1612fc2a791170da52036a8683a106ee20345ae830723d20dfc60688510a6e289a428c80d2a1a0e845ae91e906fe19ec30c8851074218dc8014c0d8c3219ec423901b1f5e3c9c6718cb690a3513c4284b5d901a0e84a86858f0c3219ec5ae8c0d171a2ddc5c18b4d0a6e38a27a3c51b19e938a61c08f26981b0e84a86867b0c32163c4068b5d23ee085c17386371e8e303429b8f76981b186433d915b1f4a11146124b5da89e3eea406c3a12a1a163c40691e906fe3efc5ae8c0d1c52423c5c1868b0a9e1b4c42c87fd10c62b8a847c2170c320b9c31b8ebf0daa1b442868661250a3d3a714cb3b1c520b9c9fb4c6d86ee00cc9d64b5d8c322d7463a8c6d1782085c345902f8a9e321a7dfc6190cf621446068f271706186433d93069c5347545f44c0d97e22e347d7821705ce18dc75f485198ea3c9c636480d8b1e19ec606885116762e345c18b4d0c6e12fc758880d10b521461738f470c6e38a410b8ebf1d6221446174ebf8b1e186442c87fd0ee6431447e828b1d7e1832714cbb11c522fa27a3cbf1186e3bf47a34c0d98ea31b45e08c0d19571a2c25f854f19553eee63a8c6d178230343458fba9f5f475466b4f7f8a9e32da77ec381186d35262a78f7e963332fc1fc8ca28d4b02740c845458ffe4c4a1d0c4510a8a293c22883a124ee1514a8689e90db63efc352867d1f5e3c0ca58454587423bf4a868d490a6a29041d08efd2a1a352429a92770b1e15145c08c2d042e0c0c18a87891002218c58c45458a921a2c6a485350d8249dc2a28b4b1f6f085c64345459a9214d47f385490b1e352429a86c11f62216c2a24fb1860619ec4068dc1897a226a6a4c67b24ee1b6c93586150fde42246a48fb71b822e248e18c329b8319ec42387e50ff221641bb913f202637040a2851304ce199476989d69a931b6c935861506ee352433d86db24d618543f7908924ee3ec45c091c318593ec633d86db24d618543fc88591f613f9e10a94449f7f18549da4fb7987a470c5c94fb18a921512406c3030d26203277ec3a108a25434a1a8efd0a6a12dc5e64efda4ee2cf433d8b9f0ff221643678cb98c6e27b2655c303268e52d2643c63718df1b3c4bad0f926b91516a5a8fbe8a434b6c30743a1aa1a11441d085212902448c4ba8c6f1e06321c655867d0a8a3002655c3770ff232ac42c8ce911be423c8874c87a24632e45ef868b0cfa43f41bf838123d2309a637ccd91e061a2c5f9867d21fa0dfc1c091e9187125d66438c630a8a31da289c535108e1f943fc88590d16443c89f851306fe0514180836a8a4311441d091232a1a25d42908c6e95a7151c29a836906de0dfc0a290fd0cbf197c81145218a6a19ec1bb85470a4235245c4868b21fa0dfc1c08ad28a43151c29a867b06ee0b9c6a487f9108e21643f288df0a4227b410b902f04ce28dc6e0d13f2862443a290ccbb185214848874c6f88a254341d089752246370429d8efd27fe32d45ba858f0c6e085c345854905ce1b3c42c87fd0ee6431447e828b0c1a12dc6374dc18cf6370478b8b811f6e2e4a6e0c67b0ff221646e0863717ea337410b854922b63efa6e0c7f910b23ac425a8fbf0a9232d24bad12306ee512c33d8dc112ea3524a6e43a188a22e7c1d04d498a6a19ec3fc884710b21f943f985470b1e18dc36a8d490d9d31be0248d2e96b30ba432a485f8ff213e63d083dc87430e84228950d09f205147818c6f228e217c5ac8b8490bf451c29a84511e06217c6748beb0c6e19f47d887f923d221647f3485f8a6a1a2c89f87ed10be20bc367867d0c6e30028a3c4511e062e3c67e8cd917e60b9c31b868b0cfa3ec436791e910b221841bf950b0ff131be5e1867d18dd423e1bf91e9189140261f985a89f7f3efc66e8c2d0c6e47a47f3c37f0da93efe345910f0d9e0dfc31b91e918793afe04583f3088612024bac6f91fcd0e8627c81452a1a0e844ba8f17139e27345acc68b227e1fb442f88df221e1b3c1bf863715a747a45a849759e2e2d647df8b5a874319ec27c81452a1a25d45698535145e38f417385350d16290429a86370d9e21843d484b70ae60e841bf838123d2305a569c8470fca1fe442c8e3d11be2b4c89f90230cbe43f4367837f0c6e47a46194ad38ff221645178ad3148125d66e089750a6a31ec7f3858f10b21ff475f8bbe92eb370433d87f9108e21643f28fe71f7e408c638865f12e93f9e6358ad318f53efe345913f0fda217c3678637141d3ede31b868b23013ec633e8f031f5e52c4a8994529f5f1a2c3468c3098df3c0c6438c6f18ee1a2c31b853523013b4e10b8ed29e2f151c8d54db791be2ece84791ae967b1a2c3468bac8d53085c8e344f988a22e7c2288db72a1a13e41838377167a4d5c354811b0602156c5d9837f2116030406881e706a23c0c78b4db788a254246db950d09f20ddc9ab86a902360c0482b853529f53c5e78b857320ad38f62a38fe69b83151c8a34db786ee13e49ab83072a1a156ca1a8db706fe0db484582c905aa47b471e83811efe2cc26dbd50d09f219ec6e0830706ee4d5c6db8dc10ab6)) (q (ReplayFast.packedGroup 6 0xddca86889b0c3a2e145c78f170d0213ec8a3489baa1a167433c851308a21fe442c8663282e3362406c40127dd1a4e08d84da8cc719e469b45a9811606422cec4510a260e845d08c030cfa18742ce8675060e312c73f8cff1a12151ca59459d8a260e842288ba1180619f430e83772a1a33fc68485470a3a33aa2a9d50109bd144e1d0851306020c1c2ce855317fa343c5cd8c45042e0c543c588411189154e2ce8513060219d42a984f709b6136408d83f30b521a4c4e845a98b3a279a2a9c5a90aa6163c2ce8513060e19ec331880d169a2e3461784bf1705203630c8217163116a62a9859d1019154e1d0859d0a262ffc33a8619173a0c1c623868d0cc6154a2cec3a10b521674a428a568b3b16a4289830711362b4c2ce8b990a6a303661e920917252e6628985a911362b4c183830108a22e7c33d86c30f160c5410b92308b3b0c0433a837702ae4a2429884a10b3a046c6bc4ad3913616a4289867507423ebc5d386631a0614d4569489b8b5219ec1d08c091682189c331913f17e91a4e10b90eb11f916a634986190a260c1c18086751cfe2e642d4889b24c2474a44dcb8109f6431a2d4c58f0c32226c29a90030b52303427d8c2c9733144c33a8e7f286a1a4ca398dda913719eca134693874227641d0867b0a260c042c786751cfe27bc30c830f061a085c44d87ef042e186429a947b12fe25ec77c80390802137c08d94fd0631198e7db85128b3b137c0c78479118d144e7148513199e1a4c2c785130b3a54342288b9f1c5231b467392d5225e099c1dd81511e9219fc34c866317062e345cc854f0c823ddc367466388a216745cf86931c52144c67392d5077631b489781511e9219b413382170b1e18dc30786631021339e2c7928b23462b8c10b928b2621154e10b8cf90b1e0c0c2a98dc115a6142ca5a46939c52144c1d08b9d042e543467c8ce7097e343462386930aa5343628983a10b3a543467c8e29173a085c2288b9f18da4b5489783bb02a23d24a3586991a1a4b4487c931a8aa7163c33d85528b3b38a4289859d199f0e846878451286d321629b90fa8b3b321471485130c32163c34091a315c632143408e29042e186498843f58b3a0fd2642c5130742543467c8e29173a085c642867b19ce12fca35868b20723c9c66749758c3225d2793c63705ce3afc367451d897e20bc79387ed06fe440428e412d8fb6406c25f854f09ea1b4c0969404a357055c1b550fd8a9e47da7adc3f31eb538a687e947d1c5143f62898bfd1c52144c406cb3b17d21a1440650318802137a714c51307422ffa289c3770a2640c429a91ab1c5213ec8fe854717121a0433d862721f949be75488eea4c313ec4e650fd842e43f43f7882f06fe42243f6836b062a0514333851ca3fb144c71484fb235640c429a89cd0c3213dc33d82170fde42243ff831b11fa046c8475147897e47f2714d147235640c428984511c5148c66808b509c5314d47148b89173e5242714c67b0c4e38a28fec69d23ef20dc41a87e720364a3428e51ed89b605dc3fa51d584ce4314a8a51d38a8e376a8e3c58f0c324b728d5c51328e640c4289867b228e2d04313913e90ab1a0442a5147a062144c30c867b227f14d469c45c98b921692898cbdb271a2f32887c2b901da1dea863c681221e1a04863510f972647f461e50c78b1e468c6068ae0a063144c81886812a1a443c5c986190b1e431a887d031042e189c6d18512a18f468c5705031aa1a2792774d2e928de4eda2d4c2170c4e19ec2a984bd042e1a1c18183150f121e2c40088410b523ba434e502389be0fcc804d40911f93b4e173857307452b4e33d82170fde198e3ff908906360c5408d86652012137a289d0310a6a14241d08faf0cf60ddc28987ef108e1f942a38ad304ce3b4c0a293a12046085c25e866328813b4e33d87f910b20ddc1b5837f1e4e1b4c5c586611da5423e1f984e08a2714d47d7867b18122d0c5f7858f26461fb428990129b8319ec42c885b1b8220a281bcfe717ed40c61d0950d148540be27d9260a0071a143438c2c9f7f0fcc3ff85a890a304f4639885106fe49ba7ddc05b23ad3ede33a8e7e9f6318dc6554faf8c4e18645d34fad8c6e52d47bbd0c70c1d2fae6808bea9d9b44c425d4e29842e52922e4c8010b9132ae313867b0ff2211c7d6881d0fe6195459ec27b2a292c6658c86a2888f0ad4223480d8c32203459e4c2f8d0e4c2a606c21716792d7633d8ecc967b1a7458cd03126b91b5e17d80f101e606321edd4e311f90e861ed83a108a21b5c5fc950d19e649dc6208303172e341c67086930c6e153c36788590f0a40d459346d7874211441ed8c7f2a1a33cc58c8c4107b60e842288d070c6e2e5c1738ce123d2153c345837f27ee1b5a58cc3db0742114463f8b9705ce341c3f8c3810c6e48c21edc3a107b629222aac7170fe21552406c217281d1f2e183946710d1150630c82e909824d721edd50d0b1e186433d83a1101a49dc1ed85410f962e0c6178be9196e085c34683030a6e1fbc6e090368f97163c33d868b097e153c81c8bdd16ee309410b85538606474a2a0cbf1171a30dc10b8303062a1e244008b1911f90f6ea86880d24ee163c33d83a108c20f6c2a08b5d167515061d0880d24ee163c2a08c2f17d20c0c10b83150f1220044318b1a8a830e84a86880d24ee118430c83db0d16) (q (ReplayFast.packedGroup 6 0x276410b8ee10a1e3d025d2cbc716862fbc6a48bf692f70d54339866f06fe4b6487082d70bee17ec7a193a3174a085c603496d86c22e642b280d525b1144626b850506fe36dc1aa86730cde3ebc0af81d50302339c96c844320e60b3416d82d70bee33bc9d18e39042e2e92279c67526b25414298402b86fe0e842828faf0cf60ddc01586c50af215fc93e88f112f613cc0a28d0d0322311c66a8ccf1b6a2cbc26f83f300aa23f45c3880112da343c71f8511104d36d61d083770322311c93e84f3028a141425e8faf199e2cbc687c67b06ee25b46428b7f12e232f2623c3a107260e541bb850524fa23c4a3180972612311c5c384df0546100423c84270955311ea31839306ee0e84282927d11e222a41bf8faf09a2405c23f844320e645c4a1c8f2f188e2cf2686c377074214142bc927d1f5e19ec08d89311a1a33566818cf109f63352686c3a10a0a3ebc1bb898f999e2cbc4c74b8786ee22a47744b2f8cf619a410b8b8b09f62e524c7d4fd063513ce93e837f074214147d7837728ba0dbc0c580370412099c269867728de19fc27982a3170e3cba4bdc3a1005615e493e857f0d8a0dfc282837706aa36dc198815106ca0e5c87080c101aa0b3416b897b131e116c59781911a134cdc26f4b2f82be05f41128b2e999f2f1c5a1897517ed2cbe6868d0f1a11263e36283a10afe15e493e833102a214141aa837711e231b44548faf28c624c40c884df07e6100423c93b7131e19aca46820d11fa1ffc5979009060630447718b52965f2f1c7718b42931f15dc6da497b8cda19c42648cce9263135c0be938486630ddca2e92c3031606340108037017e034c26b845f08fe029a015cc6d06ee22a41d085050d9618c40158ef9165e0e541c9851d06620dbc47887f509be1004990847d279a064415184270af612ac93a48f19f5e25ec4c7893112ea23c23fac4d702ee05f42c390d709010cc61c9837f074214147d7837704ce0d9413b87f5006e51bc33f833109e638a426b847d031d38a61518b871a26392c6594b2f87420ddc365863100563be4454837f0a0a3ebc4a08b2f0cd635e40a88157072e030406a82d70aca36dc71484df08024edc2c3948d037e08349ae88030f520e7c5084e2982ee161a6dbcba7181231348f98c8a9af30e841bb92c3188607542c34b2f874214141aa837700561fd433b815102ae0d9452b839701aa0b6c757847b8c0a1912015c3a106ee1b2c3188c6d06fe14147d7866d0ce2132426384d31af205441b28ccf005606442c3809d08f6150c2b2901f20be12a4a1c85fb06b619145d38c0919e2085c3458b2e80570e84282866d0ce2132426384d31af205441b28ccf072613441bf81d90af605e417d848120e645c46db8e631e5e0e8428284c709a21204839802b0886134c1bb88a91f5e38a459e4e638c0a17b271fc377188d38a61bb8e29041a38fc02e90169c7f50e46234e29844a3cc43288f449b6f0e4c8b8907308860dfc7d7837714ae0cb459e85f7188d333e1aa839701aa0b6c16b845f084617dc6678db58bf619126bccc6d07420ddca2e836f031609d41dd81d5072e04f41ad83489a6f0d547f08fd71f16182452b4d2186ee517401094a687e319cc33a812909ae0fc49ce4d1180aa4cdc20780c12529343e81b84450cd319a45bf4d0d9e5a3d143048f3c9a133d9c0f68e6299df3c947988e3f1e5a3ce40f880491a4133ae2c7860c8aa719d41bb93650aa5339e26b81810901333ea438c0898972b645e34b2f8da621643fe8c4b174e2cbc4168d12825b32f4345812c90a331a463e853710a132ae63e8ee3172925b663e896d1729312e31b935d21f21b52623d3a3174a25c467748958c3237145fe837f1129303e5e28b612412303a618c5590d9530b629b9262981b30345fa4c2b9d3a19942e44c038d3217ba305c60b06d1300631b90b30d460dfc41b91d506d12ff631b93030d452fae615850b18d115661d086dd060e19d41bb8157251214c42ac85570afa022422c818d295e008c06080a6974331f45ca8c3f28ee47ca5cec54f2a252e6e63d8c3d070251d2334c213162d142e10b867b0d1a456c8e18db706061e2c285866892eb0b9c31b8cab12ea195244dc89b18f513ee29b84fa97330ddc0a88c42970b0514a6688469707541c1454b3d9f5e0ddc63e8b9519be0b9c345863717ee085c75f86d106fe0da413392ad2a292c661738ffe95a71a2c3468c3492eb18dc971850d296d25c631b868b0a9e1b3c971885912ea19548628b3c92db53bc9ae489b97262e7ca78821717e920360df8cec8c17099ca8a46078d16153c25f91170d9d0e468f29514871f0ddc0ab836b071e0e4428e459d87021be46c8451d86ee22a41d0815728ba421c01480d708a6155c297451387f24dc2228c377074218c475c43a188a2144c1d08a4489f7153c28e43a18a260e8422884fb1a2236d42ce85352a1a33f22cec4510a2613ec67484510742144c27d8d110d0a30045cf906e89f7181c29a889b060e0c0433a859d0a26114473f8cd92902516c4b8896d200613ec77c880d2739181e228889b173e0c1c18086750b3a144c73f8f1b0cf22b4c58c86811e061a7425f8837106a1f9c86288292036404c30586070a41226e289950d08a2226c29a859d19b213ec7818dda96332fac6184ad3971e187461c8d0117e5226e2ce851308a2) (ReplayFast.packedGroup 6 0x1b142bf847f28c60cc42218f9302a23adc23d92de8ab31a0434e88370ffa4e3c1f984df099219a41bb8d7902a2156404e896d06d223c41cb45599af2054433883a10d021a7441b87fd271e0fcc9ae820d0b1e43146bb83771152405c23d836904ce184c221848102f2161c2a18dda88f714441cb82d701aa523200dcb9f0056046c09484d30ab2033423d860b003624f45c393790d3a20dc3fe923f26d6085c3328b7d271a2dba00dc60b0b1e0ddc35185c9106e20d410b87fd218a406c28d86d300362e1a369cb6d271a2dea305c67b06ee1a8c41b88350ffa431480d812d06ee163c28d860b170e23ec9c688f68c172f849c68bd288f70e841bb85590c621b2c2bf80cd023600ac34d8355066205442fd86a3106e1e1486286d3173e1a6c23d45fb973e19ec3518837218a04b45cf869b06aa11ee31b860b072e035422d847a8ab3134c094802b0d36156447e8851127a2e1c2fd84d302521a6c49e8b870546046c91f821706b62e8c31c8fe490a3163c47e802b0d3615645cf85c9042e214400dc01b11c12146269812910a123f601585590cd2134c09486a3106a406c47e893d17ea2fb45c3854f1cda301247ec02b0d36156426981291aee21465c382a30bf60d6c36bc6371fc91b4e18b831b06064cc22acc3a10cd20fc449886691af21b14198447b85a60b6c23d44fb8036243c90488e086a7099c4c7420982ae14c2096cbe317ea13ec5f6402b86a60c1c1048b9f0cf60ddc36980cd19aa0d4c18386d3019a08245cf802b0cf60ddc2ac8b2f025a13841f988fd10021ffc4138cab0a6e2dfc7718c68825b0ddc1048b9f0da60d4c18380cd0cf61564597863118da00ac1d0811b02521b5c4bd814502a204f40968f3f248208ac0fc83f3069219b426c412d860e03346368377115219ec18d92410f061e2c3c283f30d861e8426c866d0992260c428949506fe0e749928537025925ee183837706d606341ca80a722ae160a36bc3a106ee1b2c1838c6d02be15f40c08177229641e41b5836f1dca3b047a88e4307260eec03e819d25f2018c24780e10dae3ca439c8d3d1e6903361d08377098e055ca2e803701991b4e1a9830704122e7c01583770cd225ec5d38d031812322c67882170d16153c3698b99842e0c6c18a811b0cca13847df8ee28da71e243c187772036403c97086d292f70d4c183866904122cf45cf8377142225d44ec466987420ddc0ab927d06d651741b790871732155c01492f48ab32fdc6718be487e30ddc0ea817725850d4e1bb802b173e08241a986310d961eb433d897b0cea0c042ac84db09b20fc408d83f31742490482b85370cd125ee1d0837700562e7c10483530c621b2c3d6867b15a60fc45d08b2f12f60d5479f907902a2160c2b280d5095212849348d3692f70ddc0ea857d06aa4b0c7ee814502ee136c25e8c850a9e32f21a9c94115a60d4c4bd8b990aca035406184a905f62ede7cf86511fc125ee1d0897b0b052e962648b9d88021362569c37702ae49f45cc92c292f725044bd87ac92830ddc33a84d91df210044a09469273925ee1bb83a103aa4b0c0ab8b3d147225c44ec420980560e8436c82090cde0c1c97e420987421b6401582090d5316241d083771d7218c48f48393072a147436c86970d760cb43548565095247b436c86712726407c7be46a98b020e82287c3a10db247a42c483a106ee0e4c36c86970d760cb445491ed0db219c49c98d7724ea160425484a51ef908261d086d906ee00ac6bc858102ae05442b280d5095212941cb858906d205dc1dd827709b6138410490b11efa17fa1edc3db20490fc65f78bf70a9e2fbc5fb919b17c9033693e92c10a6100ae1d0837700560fc406686310d9615e42bf81910a1e0c1c4c183690cda344426f450f87420ddc0c8808b24fa14147d787ad13de2e844ec82170a1e19d418090228a1f0da413386a8819b0fc41d08505019a25042a940cd86ee0e84015850518da0dac1b48151077604f42878377074200ac1b4836b02ae25b428280cd0f5925b601080230812027413b88f181aa53aa3d6cc4d19160e046db40cd874214141bb802b06d6055c4b68ba106d2099c1f88faf0b1e03340c8808b0d522e2c5a9854f1f591aa6354830312e230d2066c3a10a0a0ddc015836b02ae25b41aa88f106d20fc49b2857b02f21eb426f8401019a07ec302946d1e851eb62c7896d06aa0eec133867b097a19b433884d1202e12040fd844320e6539c75b85f7101617ec5698dad0f5a0c447a143f1874214147d78377023625ec180830714ae163c1f886310d9615644b69057174214dc5f58b7e92db2f1c5a18bef176e2e745fb43f1874214144bd8a570b1e00ac7d7896d074214144a08129061a19cc337830102360ddc1b684f304ce021c1dd827701a2035416a82c90aca2e9430283170bde1e24214880b07e2263e221861292f7046c01583a10a0a3ebc33d837706d6055c4bd898f19a925ee1bb83a100560dac4b6c1571263054449887f48a1f0d6c1a1402b874214141bb802b0cea0c1c1b189410a22143c2a98d09031d143e01583070a220d8c1d083770252143c31880a70d9615fc0c64511818202fc1cb450f80560c34094822b09ae046c1d0850506fe0c1c6db835506ee25041b1836106023ebc279851112da161c362847f088641cc4bd80d10dae45c45d28ba120ae)))) (q (q (ReplayFast.packedGroup 6 0x2d4e07c813284d718241354b4987da115a5a1c4c7285d2d06a358cdf0a9233e259ecdd11f3e096c7b4414f829e062c0d5811896631a3494b4b2f89da4caa569c45508fd263e7de8fdd0d9a3f820aac4cf02aa263c50ad4ad0a61263e295852d08b2055482f49838cda32024bdc69912eb22a433b4971807e01ca305c60b1b2e4fac792496d942a4e9a4a0c21104bd24f61a48931822619da487d41b200122a6184890e8c1722a4305490f861600e247ecd7109da37b247dc2d9049d23de032930091e3131c298817d213115662ac933291c3150c29548a984ba095c6d2489b9baa3e8444ac25b1ed91fd625f854f21351eb680b8039024e136a369c54300551aa605084828d270ba457946699c7a28ec2a78a308c173d649f58dba8bf71e3c42d45c98216043433b4559835e062a28ecbb31d61143e17493f8872317d440e438f896e12d4647402b9d52510a00dc01b09ee0d5400d8b9f071e00ac340855911c21722015c01b09ee00ac1c7851d14ad0e3e00d84f700562e7c1c7850f072217ec27e89cc8bf72d9c5b485538a9e49ba287c58f003613dc0158b9f071e0c1c287851d17162dc459e868b0a9e18dc3678439272e216228ec3a1060e1b643544391860e0ddc1c883770a3a25d45f384fd179914762c7851c87231a042a9821726ba1fec80d87f30c6e0e422a9cbbd09fa2ee2287c553003613dc5cf802b071e0c1c1bb82e70a1e25d459e450f973e0c1c00d84f70a1e47a410b837f073a4ca49ae4553803600ac31b84f7173e0e3c1838553167a312c639868b0a9e31ba2a9cb9f060e006c27b850f23d2085c1bf94f526ba19843fd901b2595147610b90330cc253d21f8c37f25950e3e183837702ae0dbca2e838f04ea1472015c01b00560fc42a985c996de13f45c445538d0213dc33d858f0aa61a7c986883507e6136425e86ef214e0c0c5a443f1803600ac5cf83f08ab32f5427e8bec8aa72ccc598850b8702527a1f8c3f1146e278ca7c89f487e313f450f89f329f2277a015cb9f003613dc33d802b0f5a163c1f88b6316862d4c1c083030d1a4b2c42c878510520c5c25e869287e31eb427b8377128219a46678ba10a161a341f8450b92ea30421f8c2170b1e0c0c2858dc118e6153ca5a438f87420ddc62181d50b0500ae00d84f707421b64015866d0cde136c1f8858880570e8427b92fe80370e8400d81db06ee1b740158b9f071e225434088e113ad0e3e1d0837713da1b740ed889480570e841bb801b0dba1b2c5cf802b071e18c227dcd69086a3b421c7c3a10dba076c1bb835509f60c1c897838d071e054486187f5032113ee1d083550a0a13ec1808a5729ee276227dc3a106aa14141c78a570a0a13ec28289d90a0a0ddc10b897129fe30d227dcb9529f230fa015c01b00560d561d0812d8dba4232015c3a10a0a27ba00dc01b060e00ac1bb8b9f025a13ec3188c3106a913ee015801b060e04b435188370f0a13ec1808ec90aa504b65cf801b00560ddc2ac8631186204b22acc3070d4620d480d88371aee0c0427989ed0d0219ec2c788290ab2172425f94c717591726a638bae89e719d477c815709e511ee64a853719510d5633d83550d4620dc41c87fd0f0a17ec606847b0fdd0d561aa85c90a6e19ec69c45fb8cf6163c9ae938d042e2dd45b98b47097e30ba2e4cb692412305a1aacb652412304a096c67b0d021a7409688370b1e1ff489892630a6e2782198c58f271904b65fa8c2d17c5006e015867b173e006c09683310b9203341aa84e10d460fcc41b87fd271e50b444d906516f90d56066811b06aa34746cf821716fa14dc5c945c98056006c1988b9f06aa19a4198812d173e23c401543318056006c0968ad3173e1a8c1988837106a21045cd8c0f0f0a406c3d48b9916a20e0445443318b1e19ec35185c9106e085c3fe938f07e6136425e8c2f16963c345a4412d80362e7c015867b025a0cc4066835517ea2f8c29b8d3886ab1a8c41b87fd271e0fcc30584d8866319a41988bc516822fd417386a3107a20d442086f520361ea432a8639180a1a645e288a906fe260a198c3a10cd21564351883710821ff43d4938f07e61364336898306fe0e7c0df85830623150ca0f412d805604b45da8bc516821a1c34e82e710821ea4750839c825b2e7c01583771801006e5cf802b00360cc4066812d11ee033434d867b06aa1a8c41b8785062230343fc847b8a6e5392188c6a3106e1e143fe88350cf6163c9ae938f042e0fcc8ca86810dde30bc1888d51168904b61bb8331019a006c5cf802b0cf611ec369812c88f700ac1bb83310036033469081510bf50cc600d8b9f005619a4198847b11ef1b4c478c6a3106a210480d87db0f5223c4615821717262e245b788a9097e153c1bf909b13061a645d148f198e22d8434288e1842e522a23dc66900362e7c015847b181a1a8c6078835108220e480d87a91152463c1c08b5091530e7484f82e70a9e2e22428c54f11dd11ee198858f0056006c5cf867b0d46172441b8217042a1ff49c783f309be12f46178ad68663006c5cf802b06621a8c41c847b0da71a8c41b87fd271e0fcc26f860b8cda260c1bf8dc48ab32efc6ed854f17790cc6015801b173e1a0434e8839066211ee5e2918f16810cc601583a10d021a7441b90c50ffa19a400d8b9f06ee22a49ae938f041a0fcc26f86710ab2) (q (ReplayFast.packedGroup 6 0xe9c70551d580ce01fc13490f30e26065c8e9c1431bf9468e3288e1aa337039c03a5195886a34b28c7c3331c1545c669e9157865a382a46bc07f11ad451e703913f86ca37fa898c25b1a59448607682c504b6447e21a88c0a19b000c00790cca22f176470c5115a39a384a889d33d1c0d443e9728dfe8efb064c0a041cd8efa0e6c0cc81cc8ba3175c2e84de3885a10d46f14f058aea15b478241c781c6071a882c021014a0a9a880c47108c6384a87fc0db269543ee18e8842a1f34cf499c82aea1d7005420d50e59e863db412c8dd4a1c326f44d981c51325435e127834c9d0b2bac56c8b009c7b1a2ca5f482f8112021c04283710cea14c2242c62b090905c6417874302e10d7e1af8e8492a3020c0428e3c890b101c242494ba1ae254429a894aa1af14dc29d8968a18f1b1c9ab50c38106021c36286c7055d3e9633d8fa4a16719bc33985ec9db3188c9834e898a7a43fa740d3631d0138ce7198ed902ca3a22853c62d272933b60e28cec97330c1c5cc4edd810e0214183906c9c6b059471a4e839dba3a0a3a8c66f0ea1427e0b181c8a127021c0429092a137021c042837506d9424e1b9836ca11b031c0628087010a0cb41eb508785fa0a9a83cc62b24a938b6716911aa0df18dc62350658c5616da220c407088230aa82cc61b0a7e1fe281cc6192a1d3f2e36f85630d2e3f2a81bc6c11dc9408e243848320270fcc22192b295332a6429e853918e940261ba84f304e6524a279c03902b64ff217ac15709e638f417a836aa007114c2ab852a9b5f18b42068dae9faf0abc07880a49f7f166c10f8c2a9f7b101ca1f4fb7860a047418b4faf8a7a1fe27d6c61f0ca93e4e29486bc83e707b40f983149f1707b412c823e8def1a1c37b91ae9eef2bcc5fc821316753d7ea3f9411172d3d4630f930e9e9f199418a4f4582ae44ba7a0c61f1b453cf60ed85849e73039c6034f378c324162797c9ef042e2942796c69906993cae2c8863526093c9e88f89409e371f8c3c14c6985ba31a249ec21328ad0d261a28349036e24f409e4f178cee17dc774d0a51dd13c36139906c9df300848f04ee985ae0cdc1264ee5842a368a771c5971dc318ac20385b69da308bc8894ec98c5a16e2760c40709b12fbe2548bee971306d45c4483f9d8220fc6d04ec19d82096c12c8f369d833cac12e8f5e9d7f018407282b50e2d3ab6364818c9d5300dc017802900420ddca4947dd81f2065c3ee4ea1879e112c9e383fc9d3b1a049864e8f80b21362746c4a9221116fe31585be9d170424086852c9c4705a40b08e229183126c4604e8781b601d237cc19901d61c6a32bc6170cae202c3068f4f0cb21be232bc85d104e195c368465f8a8e406c3f2865f0d9d3a0e7418e109cff39fc7024e859c2a3a1c0b18e8e9d073a340b18e849cff3a0c0b18e8a9cc703740b484e9240e07423fbc7f701ad36c60208db08eff010403941cd839a1d343bf431990fe0c62728c031081d392e08081329c8717240954e3fa33a035a71ec37b031938e62508529277538a60cc88549bdf14240ae422b8b6608aa6edc69b0c091d7615c875c9b830cac19a8db78baa19da6dac40f006a04aa6d8c25d00e136b61ea84930839367e01e80729b13188c30f8b6a9af31b749354d7780b600e4202822a9ad301fc03e8e248ed307bc13d87688e1f1ed43874d518db216226a4c597222934f610082d1049934e699981ab031534de0088017109d34c6239828a9a43364417493f69a3b152468cca05038a267a688c2cf22f2411a687c3e129590ca603180650651153631e854d0d9d343616c82528457016c1154d098d8a3512678c6830c821b3a1f7c6710a5a14c41f794ac99df188c7284c4d8f2239841bf8c4c99d7069c247924e99cf405c26c4853891e069c88745158a721fe2224c6790a7e36220fbc6370d0219e42c8911b0f2200ac7308c47106e20f40d382e905be0bac862880524f2239c30785cb0b9a125403383d504721c6c0fb87cd1d5a362428a8465089107de0fb885304d11dee076848f0ef531a62c78801101631a42d24b878c6e2e1c1e282dd1cc1338e02d8b6099bf19ec9a8472f856e1cba38ac0610e2933568528250999f17842af4be182922f840394cbd8eae10aca708037066a0942217c499085d32ae24983d50835322e0878908990b06948ef4c7382ae19d41b544f58a761fe2261c0f9098613d2638c15718df0ddc1b54c6d81c6071c882807298d330c410682670551313616e83c0989718b422085bc988f0b943118e60988702849244c358c3233aa618c6192a29220e36e8882985f18bc6d84c2d8c324e3a615c62b2241037e06f8d18978b18b45e24c1180c64392607c19924a1303603194589813065c5a94c078876010c03948319a6210d48318831002a00149254c058cf64db2600c2f305e2035a5fac5370fdd2fbe167931e97db151c8494485810602242424beba57211fa012c377010a021c06280c7242200925f1c599080a16da5f0c7350df92f561bd81db03212f3634c85f292eb1a6480b8974978b166c10f85b8977b04340c74bb5818237ba5d9c03902a64ff213fcf431cce09fc7c6446b88d618325d0c407090d2e6e20284c909bd2e66042808706dd2e2e363819096c302245b04b8983760daa5c3c37f0f21262e02d85b6809301244c54b6d806649625b0c3e10071) (ReplayFast.packedGroup 6 0x1402081311c061cc439593390f8217044158e110bd2386c6c2c491058e1eea606c0651c0e01fc37d87c5108b3834390c1a31bfa067c8f046e980de04f22fec0e300e509b613681a70336383470091df243509b621a91590936019c160807f0e2e1f1438d90630df61f0413685fd0b8e381499c88131c060c740208075256637f427690eb190917f603f82c1093609b403391590e32432438d87c1086a01bc3748c0d1bfa4acc70290fb028109b603391590e361f0421a806f0b821ba46068dfd027a0504185811323ee4b9c3af8e0284d70b2c17c827905fa12840c98e1322ea1ee4879826b1c0e0b04304826c84d7128470991750f821c1421a9159051a34f47018041071a01d470691f7058e37f40d186ec835b0b0413541938b82064c70282cb10260bf417c837921f218b42fe834f1c15064e2e085c71c3612a4823406f9a5a01bc4228e1101a610ec88a406f80de122c7098845239a3842037cd2d22b201bc702819300fa000c0068dff036206cc6fe8e0d0e42490a0c9ce19035a38048ac88451c2201bc70280d31b0a386c2ec855f1c1e064c16182bd1c1a381c0dd87111c2e301c880857123fd064e06988451c22361470d85d90abe383c8ac806f1c0a01940c987bb0dfe301a6c2d159108a38440378e0500ca064c06982c50f761bfc6039114835b45640378e05032606ac0d481ad1b0a37f28acc0e71a5921160378e05108a37f40db8e0d0586064c0d88dff00fa06ac70080eb00ca34b421a848d0f7643d496f91ef0b8e456470d51ef8e1a107412c83cd1c06382c70c91ef1c1d456606980d122b14836216920ca5bf21146fe81ab1c0206e470b85711c2a160c21984e319312116246806f1c0a064c4228e0101d64b7c2768e17037606d46c2ce0d1bfe4bcc16183211b094bae8b78e06a5bf2114700848d01d649664188d2c908b12340378e05035206bc0d68d2d1bfe385c70680e709da21123cec7310f3a140290bc4991c22127424a8e1b1c2645c61f383d2a22b478c70750d1a42e117a425c0e51a5901be03780d1222a382a102d1571c19032e2f0824e80df37f40378e01035a38340d78e1701964bac09ac6cd1c35032e70081ad0352080c100837080df032c6968cbd00de010496f8e0280df01bc42580e3032604d4038800d267504d6030806f0326038c42590db21be37fc16381b31c19032e8688e1a80df064c0688d2d00de4cbc99e82531c064344703831d23ee386c03f82c11bfa382c19682051c02496407381a925e63042037ce191a5a01840c980bf01a217042ed85e10bbe386c708849b00de37f40db81b1035638346ff8e01058e01f4071924d0e26383c87980cb049a34f40f58e07124609e417282f91c11032e06580c5049247dc19d813923e6380a037ce190bb6386c2f08e11093634b48b8806f1c2e06ec0d78134a2e334b405f80d1049a07e4701825d1c120bf46968e0b04ba38241db83a7026b0814700406f9c2213b470d85c103260c7409a87310f823034210806f0022005460882c7058245c470652eb81a24ba691f824ea1a3434470c52e38d9a385a960c3e909bd445619992c0997b126c24b91151c213036276841e90970c7469e8e07058201fc068824d03f2380c1298d2d1096386424d85e11c21081670c8d2d01c638340c980d100c2303418e887b049a34f41298e03040a080c70385c10bc2177c2ed86771c22386c24d91fd249a1bfc707877f086e134470a4c0d9c3234b40718e0d01a6382c8688e1b181a38442f08cbc981b064c163849b181a13b470b81b51bfe4bcc6c2c07d182130366068d8500fe004470384210b824cf296fce191a5a038c06881f927864cbc70885c10bb6386c24d924d25de383a96ecd3d00fe381a96dc28d05f10f5e18e824c825f039c38a40298402381c03f81f91c0637f496d82d709da385c0dd81eb0b8200a41eb812f1c250f5e124820104060b5c0dd919d0a520f5a014ce031bfa13b470b81eb005e00a406b84a11c2634b4097c3d500ce01048ba86ed0f7204bc37252db8402381c0fc8e03006e00bc01482c11c3649548278e1709da38442f493c4a4ab0b0470d82b51c1248fc92a4143836e050a8b8d1711c0d4b4669e8e06a5830934019813ea5670b2c99c825323ee380a8d0c0f323414ab624583cf08954a5e1cd81cea52b0b2c704928d85b2468a945c1a300c60c8494287bb22061d6c0098242a50b00340079400a4eb1c641e3831d24a549860cb8199067b37f419e8e0c926304444985255a4b2036469680f31c02495470280c124ea3844930824ea4eb03cc7008d2d032e01fc03080d9086a20c4276877f1c2e1bec37f87c523fa0b047069263a40a386a930c037018610aa92cc48b091a384c95c8e10a4ab01fc0cb82bd04b248cc425944d063a123c2488e0b1c1a385c70d9251874e22f2925c4ed23a549068ab9015247f176c70c5231802a005c099872d047948467039209851a0bda903c19905721f128fec07f057e1eea8fbc2591c160ccc70251f387ca4baa8f6c06b1b6201c4701803b03f2010c01c83e51c1d45568aa81cea3d337f48f0c8f91bfd443e0d281a1221e37f28eac6511c110c8e696919504ba01048cd4247848e080c10081f9054e0dd41b49215040200cc70082791c0e09240f5848d01d60c8c70d82c123a90c8e10081f9054e09241918e18a3bf))) (q (ReplayFast.packedGroup 6 0x9c037884b231e035c0cf8dfd033a01f403180b101ee1c4c39a86e702990cbe1978e1b043638140cf8dfd033a01f44268e11016203dc8ac848d1c162cbc6088e17063a0c849288e0ca31f0cbc70d819f1bfa067403e884d1c22018c0588489094612a438d8e131c2e1f048d85073865e386c0cf8dfd033a01f44268e1100c602c4704884b231e1c6c3e09073094612a47098e1723630f542769195083541ce037832f1c363824102802d004e41ca8c7ce09040a0cbc70d8027005a01bc2449073a372035a607d2051c2d1b9e284919c840b212c1978e1b043638140cf8dfd033a213470880b101ee01bc06a82db05aa38347038321040a41cc0a684990a121b9a197c21b1c0a067c6fe819d109a384405885c709360cbc8c78e091096303c696832123d238328c7c32f043638140cf8dfd059a38341909159181d0cbe8ac884d1c22126c10d8e05033e37f40ce807d00c602c438c90c9065e3824898808f1a5a001c86f432f833e37f410d8e05181e382c1908e0d065e01bc8f74c0f909a384424d819f1bfa0674058807d0c9703dc608432f909a384424d819f1bfa067403e80b101ee0c748ac8c10843700cc325832f1096086c704432f828a192c6078033231e0b4416b82cb1c0e3834704832f20e5463e32591e0981f2134708819f004e00b4019806f0912126c24c8e1b1c2e0b6412a80d706160464267919c8c9700cc32582d712eb455c126464ba2b238642ea8035003e009c01680330c9638244ba91268c97383470c85db1c36192c4268e1109362134708819f1bfa01f40ce80f70162440c2738e1509da385c0318719078e1c4c39a8c0f0716051c700839902be46c2839c84d1c22067c6fe807d033a03dc058910309ce38542768e1700c61c641e387130e6a484c8e8815f181e0e648d88e008c9721347088e1b0936067c6fe819d00fa018c05880f7006a00cc037831d0c963824425824d0e26035439a814d0a12117c7098d150dcd248e08a81170bd521360cf8dfd006a21340d291f91c2d21360cf8dfd109a463c7028e0b0642383469690731246170418e80b100de47a48f58e0923df0e9c1cb51eb806a15848d151e9859a0b4c7048e071096096c46b518f9246178470c50d1a22e386a839c0350912108a7c5c65124c536de1b28e06924700d4213484d806a109c90584a51c2e067c6fe8489034a4564058849f1c2602040318719219217046968e190bc2381432982411f16132c703825b1c06137c2568e088e77333c70c473980ea001c11d472d8e5a194a325c2cb00660f5a197c31d04a1081639d83c70ede1cdc3ad81f10642248c11d82e323a1067e01a832f1c36192c8398205065e386c16c8e05033e0b5470382cf1c1244c4860831d23d1067e102832f1c360b647028065021e37fc1678e091096067c06a807d016203dc01a87590eb61cd48f787ba8c970cbc70d8113022247da197c205065e382408782cd059204441b8432f865e3814705833323d110962ef8db6865f44c465e884b033e043c6ff807d0162081406a803500de108c70885c7244621320cfc20501aa03040878dff0226044401a8027005a06840ca819f1c2e3804706904f12c60b5c70d8d2d1c12381419791211c210cbe2128e18840b00b419782051c02192c70d91a123a908163258e1b197a08122f1c5e31c2508160878dff032a08122f1c5c1257108161028e0500ca043c6ff807d016200b4013806f065e035c06c87170e72178c70980f7006a43423b6c50908bd178e3258e1b092e110c016802700de0cbc06b80d9040a38140878dff022602c407b85e323d6385a2f1c06500fa178a325c32f1c32044c08885d10c95178e0d087170e723452197d1590bc638343b68e0b065e1df23b6c4890186178c70682051c0a01940878dff00fa02c438b87190f761ce486490f50eda386c8c7849f1c22171c8ff8017011e44c470491df05f947fe4158d2ca31f043c6ff807d016212241028e0500ca1c5c39c876d1c361eec87a80f71c26345470b84a51c22171c8ba8d2c8edb03dc8ff45e3821e37fc07b876d0bc61ce48c791ff8952128c70b8d151c25463e3b681130222463c8fbc5d11c3147be0a684930a12117c709518f8c961db2839d3c51c21178e3b69159021e37fc0cf82051c0a019403e8113022202c438b848d0916384470985e325711db68ac8e1b021e37fc0cf837f040a3814032807d022202c407b80350066463c70381f10eda09bc3048e13197a1c5c39c814d0a124144971476d80fa02c407b876d21e61ce4389814d0936125c2848e1120e6384a8c7d3d304ed08168c782048bd717942f58676a3d301bc0a051e18066093a102c033049902c605882b30066093405891e11c360b1c10251e181620acc01992e88dcf159470b40b3a7a60eec1b840b1856638141628e1b0c9238141628e1b0946384c2538e1107aa12a470b8027057a381c15b8e090586383405980b101ee00d400f802d273a0d941ae8dff1a2a1cdc2778e0303da1b9c0208d2ca22b069c3be832f1c19444e0d281a123d143ee01b84268c9b068c37f806322b247f470386fb001a1f141618e05247e4cf200ac1a300c6456482390f90df61bfc3db87270262003400a8d851c361934708848d105647f42e09112a1f345646038e0f07ca01cc21a8e111c32178421350478346018c8ac80030012) (q (ReplayFast.packedGroup 6 0x38121ebc1351a5a45d43dc90f303e20af437691991c3621140d682cd22a5023e708848d1a5a456400a8061002e01bc04491891c0a023c1368e0705fa46641668e1b1c1a21148fe875b10860ee618e83ab8642474a136c06f27da4632047c01500de02248c48e051c2204d40478e1b059e035c0348dfd25d609ae2468d2d22b2018470583a71c1a211419091fd0eb6194a047c48d1a5a10d48ac813500c20b1404782591c06382c1db83a71c0238340cc82c91c0e30348fe90f527ba1072123d1df1c19023e6969159223d005670880d5011e0be406a8d2d00de09ac17e8291053a381c70182591c0a382c82583a71c02383400a8813048e449a135c0d50771023e09a8e111a5a023c90f91990946384c8ba87c10e0a0bc40208e03053a0eaa047c4891c2234b409a9159086a1b8c8c980d51c36023c702826b1c26128470b826d1c0e4efc1dcc2fd07570ee4705426b8912384409a8d2d086a45648c986e31c36023c7028e19088609ac25542f1886a466a0c9c3ab1c1904d609a8d6d1c3204d48cc8e1b032638142e38e110b824ae47098d2d1c0e0bc48578e0e85e3182424b80430876440475085a10bfd04d60c98e050b8204d490f82f91c3603542e38e110abe383c696843b09e104d60c98e0505e2170409a8e110b8e0a8c70d41358b8201bc1eb84a5026a129c70d41359c2e477c09a43d780da035c018842a8327170470c933d1c0e0a8c70d83d71c2234b413681931c2d0f5e16580ca87a7429412743ab875638021a0ce091c060b2616492da867b0be413c81ac865f123421691be85a7384470282b700ce4564244801700de194470d84a30952384c70b808107aa465488987190f8a1eec86486fb21ea106c925831d0c950b4670d84a91c2e07ac0339159091207e41008e031c0e09ec223910f034a069c19e40cb9c3243ec06540159c160b4400a8e0885a30afc133807f24c2038c18e806b00c2005c16e82d104ba3864701927503f2122419783d300e60b4c707805b06810f4e244806b002e00ec0218e0f06832d846678e1309263842197c6fb0f26494a169c431242e384470b85e124010b4670491571c1a0b44042939885a3498418e884b002e0c1c9298795078e1bfc87791ed068237f2118c813045b382c00ac31d06660cb419a832b1bfa0054706419f83324a5a0a6c3df07a504d63668e0c8163005c3744027859625d200bc84d1c22123400b822d1c01005e4268e1105a238148ca802d004e053470d81351c2e2fbc70482311a5a1cbc2e0819f1bfa02c4031801722b20cbc89a81a3240a3832118c14d1c360b4470281351c2e009c016822d1c022fbc696825b1c1108b68ac8017109a38440cf92591bf905368ac8017109a38440cf8dfd029a4964700414d829a08b47048017033e37f41688e0522b202c44268e110b8e1082116c84d1c220b4470291211a59053600b82d11c0a2134708819f1bfa02c48ac814d1c36171c9458e0d059a47520a6c01705a238140cf8dfd016203dc16d82d51c1a381c0d18321232d005e8ac884d1c22067c6fe84e71c2a0b4470281351c2e009c0168017032e068c7008e0d0af60f5c6968e1b029a4484704931f07564f020a6c0d52359005e1688e05109a38443738e0d002e0b3416982db1c12381c70d807f03e2171c89893da802f113c0cf8dfd05a2381400b8e0b0dce38344268e11026a385c0a68dff00c602c438990f3045a1c6c11891311c120e9c1b28e0704d209e417b471b85a238140a68dff0162235c6db422d8b82171c9314017802e386c197822c8dcf067c6fe82d11c0a02c407b8321002e386c1978c108c971ce4696422d833e37f4058864a802f08b41688e05109a38440cf8dfd00c602c42e3844f0f7643d43ad8243002e465420e444f826a385c0a68dff004e00b403780811c2612842948e3e845b04d470b814d1bfe01bc06a822d0102384c120c5290ac908b61168e0905a238140cf8dfd00c602c43dd875b0482386c16a8e0722624302120c84d1c2202c42e39131048108b61688e05109a38440cf8dfd00c602c416782c91c36381c2e3807f045a194a168c1351c2e1b9c1688e0705b2386c03f80b105963824425819f1bfa018c16b8e0d03461c6c3e6844f01aa01bc2b2444f829a37fc4268e110a1214a42278e128dcf05346ff8117006a007c013802d00660934127897b0baa38621ebc4a9235908162508f92826b00cc1028e05026a0b5c1eb8135033e37f40d2884d1c2213b40a68dff016203dc8ac910300fe36da09ad1591c1a213470880f7033e37f437381a509da02c4881832f02691b9e1028e05063a00cc10dd295049908160cf8dfd04360c841028e0c84372134708821b1c36171c0cf8dfd034a13b405880f722b24a148814205840a38244268e110436386c2e386e700de0c748f78e0a8dcf2134708819f1bfa03dc16482cd1c0e3834190872d190910869458e0d1c160e9c899421b84360cbe0a68dff006a0cba10dd15904350816696884b033e37f40d2884d1c2213b40a68dff016200d412d82050b8e386c10d832f8102384c251815b08bd086e0cf8dfd016206944268e1109da03dc8744205a4ba34dc210414d909a38440cf8dfd00c602c403e819d043638141978e0920e6212c2e0814d1c2e13b424c871b0f82108400b9131109d05364268e11091a00b41978e09040a) (ReplayFast.packedGroup 6 0x1934a2440179c1602c46fe8d2d002a036400b8e03008200141618e0d056e38241d382bd1c0e004c1a8831d21b644fa00bc0050586383415b8e09074e0af49084013800a34b40098e05056e0b0c15e82591c1238347038e031c160e9c9044013800a02dc69680131c1a0ae4704822d00d1004e00280b7002d003e002801501e6382415c8e0d056a381c15d8e1b056e49047024005800a12347088015018632f470d848b1c260f9c8f88e18800b003c0028e050026005e8ab80b11bfa005406c80c11a5a093412990bb1c0609747048e1901e617847008e11005220c2009c00f011e004c003ce09002a19449238e1a800b001400780b11bfa005406c8d2d00c2347c00b8e09017a0e6400386fb0e021c0c098874d0f0238041778197038e073c31187c50a7a01f495b4007800a005406c8d2d00e201b4001800682630ea470540bd802e3824002800f016237f4696808f000e06740d28dff1c2e01b437d90d9017a38448908e1b117a0c748608db6817b02c46fe81a51c2e003c32890d11f1501b600a80b11bfa069470b80d91a5a301c03b8e0f232a47ec7084007802e382400280b11bfa005406c80c31a5a01843e287bb21be23dc37d875b000e01dc11e84170b8210a47084017800a003c0478013816237f400a80f31c02065c06c80c31a5a01843e290df0df6010c00b8076800b003c0588dfd002a03640618d2d00c2096c70480f31c02065c04787c50f761bec87a8c0700da383c0048005182208e44158012811f01fc03e914680db005406c80c31a5a301c03980179c1e10d4009d1e31c21003e0588dfd002a03640618d2d00c238340d1800f1c12005c7028321246638640098e02802f003c70480171c1a01a669690b91c06010400a8231016237f40d180d900c2449c69e8e190406381c2ef91fd0dfe43e2007c0171a5a003c12e825b011e380c0fc8e04801f005406c8d2d016237f470681a3001e5134702400f802e34b400780411c0607e410d400f816237f470681a31a5a018400a80d921be005c70680b11bfa0054060807f0006003c70380691c0607ec047806d0df6436405e887b1c0902f6190823a811f00540608d2d04b60934702406d802a03640388d2c80d3005c0588dfd1c1a34b412e80691c0a0c844644069a5ba005e70680691c0a023c09a8e0f002e01fc70382010102384c00a80bd19c6380c006831d016237f40d180d91a5a01b40988e08832715ec10241318262433c6d84135811e0034001831d016237f40d1801501b234b421d933b00e5023e0588dfd0346005406c80c11a5a01843e287bb0df643d4036808f1c12383c065825d1c32380c9e1932f1c221704197408f816237f40d18d2d00c2005406c87c50df6030c05e80bb002e01b47048e0b06560cd40378e0306461cec708406f83f247ca036c22d1a5901a618e80b11bfa38340d1801501b2030c6968061289a48cc12d8e031c323824009c0690f8a1eec60886fb0eb600140098c0700e6090c70784350b82157c7084069802a02c46fe80d91a5a01fc0068e07026212b48318e0f0e02301a00ac06f00d238440368015016237f40d1819d034a38346ff8e17010a413c8d1406f80de01a47088015011e381415b8d2d04b6212c09a8e0f008610ec38a90cd0102178a09ac0691c220f7c0348e11084601a47088015094e468a065c0430876466a037ccbd1c3601a47089117263101a62088015011e381415b8d2d04b6212c037912105a610d42468e1b0e1a17040658e07010e0b5406b80691bfa064c43281348327068c0f68e0c8197023c7028d2d002a096c15b848d109610d438685c12242386c20882d3002e032c70682db032607b46fe922d010a37fc0d0914f1c2d07b60d28c0e8327023c702807f091a34b421a8015056e096c425813580c21f1437d80768197023c70281f100fe12346968015056e096c4258061002e01bc39087bb0eb60ee411d408f802a4a3470c8015011e176c8d1408f8196384400a82dd00de475412782d1273500567048e19002a023c70282cb01971784065408f9c120054036806f0326023c248848b1c36384c167808901ad023e0c98e0b1c120054036806f011e386c167919901ae0e9c849408f9c1204d40478e07057a4564696806103da01fc3dd875b0ca60c740c9801500da005c03782471c26022406b82cd07563832123c08f1c0e0af48ac8d2d00c207b403f87190ede07c4304826e83db382c704920f1089064e0478e0703e20af46968e0b22b2382400a806101aa1224252849f094e385c7098e1b032644540d28dfc832701fc38c876f0679023e696808f04b20d02047d1591c120054036813500de382c0c9918d011e1224252849f094e380c70b8e131c3607b404093cf058a4324135884e8327382c8ac8e09002a01b409a8e191a5a01840378e0700fe0af4a32875b2192091c0c980d70912129438c8e1704d744549d78dfc8327381c04488d10326384a123ce0700fe45646968061059e0b3470d8e0d108a36120c9c5d91c36182446a408f8592382200ac0151c2204d4037808f1c2609ac7038087231a4624702826d00d237f469681930dda0b0c1234193832e068c0c9426b9c2204d4696808f1c2645d43df90c907ae106c70282bd0ca609ac376831d0efa37f220dc3d704ce0054037806b05964b543fb43d7811e384c70883d72256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222483c44139112104a7c5c88927113dde444918c9ebf222498f49639112258a7a7c88924b53cf6444904e81af222406b4039911200e279bc889202d3cae86288069e1f0714a0a480d8fde42248d79367041a046c71f92d305ba2032784c6e900353c0616e8fac9dff18bc7794efb8c5e02841574c698dea187c63486549d8b150c4414ebf86f20f22639cff91fea145c77d420986ee31cc1044ea18f9a426274cc6030b713a4e0e28a189d0f0b9c56d4bbd85d2091a1f6c3dd29b60c2a1f1c27301422ef41f183ed24912ef6444837711ee00e41b28bbc9d032224452928904e6133a73ec62b090d2e7644480830072405c5ce4d6d81e635b2601c249180524c6498813c91830b144604e6f823642726a7c6dd06f6438a11ac2390469074698689ec83973a646a782591d2502be0e880af0395394e12c8ec49aaf42042828d569ca30ddc99a4e4b8c5a40f2431c7fd0f0a3d3c4314ca38606328a71fc37d014218bc1584e3386fa18b475c4e2b815e01ca714c19b0391388634a86ba9c37187c343871a9c3309746d54e17898e406270ac10f25ca06c47a44e1386ce19da2f9c6730cde19d42f994df2165384679886b51e691f0e31584070f85383ea7694bb0ca9166e2cd81f90b71383623388229c174ac461a4e099ebe3dda6becd7d1d012aee560854f1575381e3048f9c9afb38cc0b481611c412fc6a1a8d7d17e1381656f84fd15b5380e7fb842d1ff92d2603d80811c55149629284a11691195e31b86569c030dd41b44dff80fe01ec0408e529bfb405c26f4de98cee133e26784cd0071378e57482e71605377e24587169b9316240d785809b6f14dc7374db18d3e20dc862871b04f6183a341c6831e55367e029822891fb14ec9ec472f81861cba1b8c8fd1bf108f611e83709b03128c22c489f810e227a6bfc07d21cd0eb627283ac8937039403082bb0936437a460c0db118135f62a78be888df11bc231860c9ad30dcc1b446a18d4240747584d37a14249940984d2d80fe0ad43dd43218c4e0b8c10983209a3f08ec4634d138c42211a686c4a70bed338e76086711855337e33d9186999f19ec79b4cbd85d24cb2651c6872139011e0239070990f00747284c85873e44a488d4c118c2e27b2524c02d025507fe0ff82288a33187c28c42bf85860afc7ab47878f0e29220a1c1110285303e9f4908a90630654418430b8c4652f2166c30b0599303630b9510980f01fc75f415580660552464c6711191006e2d0801a97fb124ca1d4bb388c64ab25c1c6dd1e792cbe246920c9307036c6cf4975807a3a1a217c4a322dd00c6271842e804b00c401243b983020ee21ebc17707ad23ee03d8d68861b0c34a4648f786ee2eca470c619190d235e33e94a491ab1a1493348d18d2a37220aac01f02a9232626689829123189c4484025803a009245ec30928dd21961ef92c0909f325c2a48ca2909b4734241484b81de495a422c6790cfa2fda05cc0ef0171210e02b90949063037484f47f785964c7a3e6c12b00b24afa1d6c19d1c950e961d283ad0d950b5616a9268840308042198de28403080421c843f1bbd08061008fee8f7f141436c85808f2704a409383f485af0b5c12947879e1e283a3c0c2e10c7619523bed03f07411d6e22184c711c11cee12793390b3616e239cc53d0fdd1cd632883a28e5f02fc2b1472d8492082a390c7fd0b16168a38dd3030d3d1c562cb8c2a8e1b14fc89247038c4635ca374c62f24e11b9e31187ee8dc717e49ba42858c460a1235fc61717f91aa631b86391a25193631c8a528c97066c714408d811a14fc815828a86470b94191406f8a6e01ba2f1c0f303cd177e28292be8b9f0ba48c845c78b5e17fa2d3c5050d7d147e85288fa8a33085425fc67d104e1b0c400878b097d130631382170ffa1e1425fcf4f0b4912b60cb81c88957176c68644a787d6108a24bc0c12439113e07780a8884318dc618441b80ae014c0c744118a32476c1b443e7821205721ebc109035205721dcc0ef07570144052434187d6109a146c215051a0c6a19ecdbb08763e6219ac335067a360412c8f08867b097412b8d7e866b3c046be825b1dfd0c8e3118639098220b2190cb830b490c4e94085ba85df1ff43c293910b490b6e310844885a7186466f42d18cfa4102167cf831eaa09646fd42cda25e4b541c6810f267a0d32164c69f05d244ea15bc40909bd0a369b485a684db14fc94f426b86ea0aa2123d4f30ca9090e1dd8f2c847b39f41b4423b806a008c09542318112128498e422d8d8a1b241e0421b8ca23ed2102c4170b9d080e36e837b251d08066f1843b1bd107b634b81c791f20d1a037c4451962147a035c06b00dd04d614191c5062904c630b907a817b19942c5840718560c4c26f40b78c5a16f205ac4bf21f902c63c38d52811f0bb49ed40718a0e3b02036c1bb0ac501a631783a0805318bc35440278ce619ac1a24017891e069c3e2401586f60f12009c0eb245d003e02a8b60800f03c41479316800b003c18e80171c0a02c46fe8005002a001c85c8e0324aa4b42007c00f002a03d400b8e05000a02c46fe8015005238340098e0724aa380c0fc8026802700a470680171c0a004c0588dfd1a5a005406c820106ca37fc86d803b0082380c14682228053005400b8e05002602c46fe8d2d000a02dc05a80d9058e411c70d80710df6) (ReplayFast.packedGroup 6 0x265a09fc13f028204440a74f039f52351c106811b0882280a556cf0315592e8e1738ba29ef726947bd8a0a9f970fa426c4f938cfa4162740d36f1d011a0e30b868283ef185c0fb4c038b323e4a5a4c59f1805055601a81548b331664832433980fa2d220a1c339028529d6264903083db0d3c0f6430d805e0c32436ca7510d91cee165873a81d303a490340138336004a0e6c0e9039920be0dd8fca89e720bc2794ffda1363ff27fad3e91fe9447e3478de09887187c30b8c4886a73bec1a98c42a22f14e45ed4d0d8cda343288ac4fd146d444e8e6847ea21f027c02c8486a20728ac29f89a8a1d343a455a5101a236367c41e50fd89aa19da87dc4fd140930e629a853d15852a365468539187143e629c9360a1df43a45628537156943a629c853f1989439e4418157233917ee2fd92ca8d4318dc35042ff85360bfa864c3f519512c3609f911d0996136a558c14122ee06ac1e14a61956214fc86444458c56111252fcb0d14c2297a781c535155d298629b8a60961b14fc29c8b0c94cb299429f8b109db7309c29f8a8c9cff04243e64e35934a14fc5144e1b9e06386a711ce7f1c4638d476d50e38ce252247fc4b13962614f429f8c2491fb23f4587853d14bd41b68368b4f0c322d42836c61d0c4e312253aca7529053e2e01180a296272a1c29d8a8a94cf2c5429f8a68875f299c29f8b12812b0df40a988f7031e41b40c580950afe0ebc9e08f8aa1bf2d9c86dc211160d436629f8c94a1a323bc3ad9290a19f46742c350cd8a7e14e46114ab1958614dc55850c98a723302860c6810da142ee20287aca0cb100c8324f01a67a3c0285cc113068d427e0298057032140762cb93e707be3202189c12702520c4a759c4051d65405e36e903a899f133c2954fad860e146a7a4c6170c42334a780c24f05960aa2759c597081a25ea752c24b0c91330e29c853f1985291e0838109213d269e4d381c5148d3a3e2068ff8888b101c9628ec083cb030c06981e481eb186c2229172815702ac07a4e1ba5e233ca657c3bb195d36267f38af084870c1c1c683a1048532be89781591e9132b6183838d048744bc96a8ea3048532a62638676990b2a4401c497b9e6e25ea1c9c393072a035a54fc307153d31a627e89b898370f7c2b04bed8ac606d42984ba98ce21e4c26d4b09860e21a454fc1c701652a4674784da950b0c1c1c68ea5225d0236314808c926718845fa491b91f20d32488c249179924361bf8e5091670dfc1338e008ef72a4429f8c4e811f023c6c48a1b223620dc3fe90c51ae624345b78cef13d914be0b6828a8713323c54f8aa285eb0b74297408f85ea446c41a901b107a1bd441b90c50ffa09e450d808f06e60e6433c861f0ef61fe41c4862f1b3e2aa429e904319590e261c488a5992a14fc55443898d0218dc937930d28ae10849658c351f5a123c0f7838901da118c499844685eb446c41b90c50ffa286c04783730cf2187c3fc88a5121a32b445985350c5e028417a8ca8921b1a0431b926f261a515c61a804f203922ce656853b1929229630f837303b61b745c389ed1dca2c223eec3571fbd1dee486891121723eb43c8802b057203b4675452f86fe0052047ca85011e14bc30f8a01223621043d488350f1a406c41b87850d0e0e0475888df1d664d849658c85073a12744f6819b0dee4d9c7c4816b11664f82297cc5507021e4431b8cae811f286c0af8a850d0e14bc047891d12362ee44528389070e3164677911b106e1ff431b926f1cd21dec70d408fa23620d480d88df1d6212741c0878d0d0e187c75992cb13da1bdc3ee8b310de63e24772820f12760694047452f82ae0ddc343911b106e431429788a506fe08241b6844304ce3adc62c48a5a23620d480d92cb18b114be41a901b106e43143c2815706ee237c2a19289114a14bc33a8267088646ac9618eb7202e046c9b389ec8fbb187c88d883520360e045f6878d106e1e143438da30de64d9c5988c8504320bb43ee4a859836187c7808a851752446c6b98cef107a14fc5a28c1306ea42e43178c6918393c0660d8f0124fa150c85c802a9e03187c60b8ba9223635cc6d18cef107a14dc1068b450dea304c71f8f01217318dc60e484f909e151c2a78c98a14b0df4050818c802b1b740ed8014a143187c6b94d9f8c6e31a268fcd1f29590ab615690551b3d427e059834ca12b3a8c1a650938cf64d4a845c53d224930c63fd87f3186141ee1748b069d173cdc26d4c919d161f32647c5390a7e323a54fc537153d046608c82b700712a96552853f0a7a3242552caa50a762a7a826c0c1209941e606180d303bd41ce92283c295db19446eb4adb95b62bb2838d42322592b6e10b8adaa0970924825504f85ba38fa825c6051901411e02a840e9df70df477d502ba34e0aa269cc8f91a71343633886751a1940762868d2ea02f06cca284dfd8d0a4492054c0f1015122264448dfc913f222444f4de9911237a2267c889099d210e44488428fef22243fb479391121e4a189c889062508c6444823087eb22241fa400f9112003a804c88923e53ff6444900892f722244bd44f3911213ca17ac88905e93fe644492809aef22246bb4ce79112339a7fac889292530064448c0097df22245f748f7911223da5b0c88916c11eb644487ac915322244544fef91124e727cec88927f915de44485769f27)) (q (ReplayFast.packedGroup 6 0xa4400a4c39864e36a412b8dbe956f0ba455b4c318c4630e25b1cc3128ad2b1ea2e81b320310bfe20d94a680a7014c17f45a98b520a2a55bc2e516c51dae3b58ac70a6e2ada3b5c53f0a72331a1fbc3f70ed544a6462926d29d9426e8ee942a91134a744444a6fa2524d0429d8a6e98730b9438d4a15987228526dec6230c422b72410c623104135366a68dbc8a8b15143f74fc99fa6426c7e451918042028a7c7c41722ed388e8c8858085e33e3c711404180820bc27e0cfc106d546468ce9186941b1974506518f939e14e44ca4efd9dfa31d28c6c4ff16ed356ea2e81b307cd35566aa843b1ab506ce0688277036541fe83f830a83670da40d9836e84ab035412a51898c6e295a8c3cdc903be1622788c0d51e2145de2c685cb259e16927f5c023006e02246f4845a9c07380c21c84331fe537766ee84351fd53f5e7eb82a8a2e714e47d5c53d197d3a4e7498a00941b19ec7d549a7934e28328b7d4c10a5926764ce937a9f4f401421a8dfa9e533ca46094dab9fd2362a6d3cda71b550b2e16593b89afb35f4a194df18a2e37c26a6c43b086a3e9a6a5cd4b04ae35328abd157138937d66fa8439087e379a587c4b709662c3a7fbc9c509fe26f26facff7087637d2585c20b113e17da52ecb051616112452e4e23942612d450c4d7d9afa096471151598a7e301260fcaf5183e2d148378c1ca2af37144e14fc191f20d0a7a5cfc11e953e3e25b84b3144d3ca625a8c189ad73ca46d244fb89f610ec2168d6a9eeb13642428f3698d331a44e24e218db638827aed1cd1b15369e21f84391b4d3d2e7e784351ba13ca621a8f649c333864a058d9d04b63cd270ccf5d1c323ca2703cd9d086a3d2a6d5ce071b553cee21a8f3a9c0f10ec7ba499d9c0e096c4ce4e079f0a381c7d14f799b5610d47bc44319f363e642188dba858b0af416282c31f1d451e2ee84a687d70fac82f84a69c17382ca2b4005807e00f40024dbd9b7a10b46df500781c6073a304d00d1f2e182480350e39baa10ec7e44d8b9b1650a27e0c43f086637326f0cdd5086a3f4a6c5d41d1f81360e12483489987363c6c18d8a912f225c27e888c9567103409492a29557121420390e2953732d429c8aaa911322242204a9599862aca3bdc77b228e14fc54a8de11535454e29d85370a7e2b028a3cc5d189e37846324889890a101c3158b9b090e014c4448fbf0146030c22f9082a22f1644320931b09c6172a6d9c4fd146520a6414853f222d2dd65ba853f0a6e29c25baca6f0a722dd2549cdb318be14e454951158ffa431461694cf186914be360913905c6084429750fb898e0d661ac83e10a6143e629c8537155d298e531853916394336342941291ef38fc9bf943f005207ec043805b07c223da614c62118512a1e8668a870a6e2a22545ca8b0a7230da7dbc6190c36309a7c8c53715893e2e0438083269d29a63508a689eb711042038fbf0442222275bc6df0dd1375e2c585bc86a7163c986835328ad36ce29f8537152d29ee29d91248ed74a9c61a8eb705821daa4a5d359129528566798539159127f634d8602933b373c6eb86091b6520a653d853714fd1e363018bc48e473e2c24046ef8b1e168c7ad86ee8dd7185c3fc44c58c5651542df4359898e285493d401980320d64194d115143d006600c835913ea13f44f9401980320ca434383590d3e20dc41c878509ee42a430e90f90dee4d9c106811b19c6426433c84c509fa288c5fa8a2e898b284c5fa8a1680330d6400c84c48a17142c82c85391449142e4d08bf51339131634384f713fa13f44cd84c51435006619483590032006c50540198d0e1a7c41b8785107213dc33c9123003227a4514936717ea046c84c8a3c80331a1c34f883909ee19e400c930d13c20fcc5fa92bf13c9131627b8619261a44941f98539257e285c27e8a2e87a3268c27f899a8653142c7c8835880331a1c34f88370f0a4d9c37b804b106a1e341818329218a19e430c858f254e4c34107872326c220a47db8f930a720f443758019098a1ed427e83fa9f233e4487cc9df09fa278a7c8c6870d3e20dc3fe84f70606427408d84e107e630b4505840714fa3e4c7c4ca2309fa284a53ec99f09fa266a505cf91146527f6343869f106e1e145198619261a0fcc27092bf02364d9c53e90f917cd142e28589fc8e47012c34f8837218a19e42c792a7261a083c41480ff07a21c8c97b49fd86b227f47de8a03096628024fed0fb011d0d661ac89fd06b2283c4e186870d3a20d43c688370f0a282c4f64f03962a2fd45914a0b87023e224f8c62b1333100c56946a1842a46ba1acc35913e21a844d848818c5e367a350c2e90d7d0d661ac8a0b0d0e1a7441b86a10cf2266482c8f0313b90d6635086870d3a20dc3c289b306b227246a989dc86b31a1c34e89b3110a22040af8a0b106a406c34d83590c5a451c2b38dc50d7e23bc0d3838705ba0bac938848f21a6454c50084b3140638fc2d9943ea2a73f7c2bf8f18a28f282425b8a009f131a1c8d786f304ae3e2289fd2d3227738fc6b68efaa26b3ef41d04a0b8d421a1c34e88370ffa282c4d951318ae65052505ca0b1cd22772896c129024e3fe2895d43f16c200a2894c53d28552b6656c8e8504262cca893c6bf1b8a214c477512188ca239a84dc4311ba9419624b8f4e86a708341f98352a06314ec9b0414fa3b2) (q (ReplayFast.packedGroup 6 0x12cc511455789663172285cf890e1a29f2279c6170c4232ea1d8c3271872366a189c671225a137a186d2d5225e4cf4189422d845a13dc186812d12d90c36116896d214e0c3218bc61729a10c3611690a91f1218a42248a7c859b136c5488ede845b0b3440982cd0742429c166822d230a220c186919d07610c3602382cd045a1a6c36e81db0b124d7c1bd82dd02aa131c55986cb25ae3fe45ea84d723264b9c1808bd502361a8c41b8785062e1afc4f642cd845a011c1668597061a0bcc05b92570c5a0de415780870b2e02dc6d784f2861b011c18682cc876345ac2b242cd845a011c34d83b10c5a0de41798ed50c06495c2068ec9055e19ac04382cd1ff10ec602383b1060e0dcc1c692d507763f021d8c6810d3a20d480d8837218a011c11683b1060e426c8ee864d18c10c4e7518342845b011c1168597062618b41bc82a9056202dc9a6805509e71014139897a878b1b748674313808e0c34116430986121cb2186c699060e0e3496a912f07763854796422d8d3608b41bd830d0c5a0aa4158809b010e1914202862d06f6180c5e286cb0f5a1b74283430d845a1a6c023831323ba19e43518603106e1fe44a5830d0c060a8c2028507084e402c27584f086270e3400a430da32619c418984de845b011c34d822d0c5a0de428582b0845b011c186869b04590c36023869b0c064774186919709e60dcc183838d225e46541e2909489e719ac8c98507215e13aa1e2c15b0a0e3a82186c373008e1a0436e82a30d36180c8ee8307071a44bc8ca83c511f207741a6866b107e464c52e90af080a103454a81a909e60c342ab8fa7121e1b346ee450b8a1619ac3018ec8845b0dcc1c687cb045a19ac74c450ba5aa09cc31682cd06e62e641c683071e02275c80c80551da913d627a8aee808f011c00c850b102718b41bd88128a17011c28583a0918314ec6b94813a07a430c3228405081a025413982a9074a3fd204acfef0f5a00e426b80948fef36bc85d4645816e44b462545f182ae43ea285c04700321a6c227c3570623080c1bf831111050fc64f6861706f61b740ed8b86876b185c61443af8dba1a6c31b827f86ae3132023c04704fe404413f84f7075e011c33c86870d3e20dc1da8c2107e213fc55287f887e31a1c34f88370f0a19e455793670236426486643b58d0e1a7c41b878504fe13dc1d780470c424d849f2915284ff011c1da827f184a12dc609427f876a011c1d7827f07e212dc22743f1896e185c64a427f876a1a8c41a901b106e431413f862d00320de434d8ed5081a3f5c1338047199a185c868919a876b011c28583f10769142e31083af008e12cc227caa51a010ebea1083ae87e318842589196875f011c1c4c44f17b909fe023838904fe13fc79484ff154a46349b0427f808e09fc1c4850b075e30941dac4b318310ebe343869f106e1e146a994a307e10e2602383af04fe0ed4023838887e30fc427f8aa526c22d121f8ca73169a2ddc29f9360876b1a8c41b8785076a17c41f8942a8be329cc5a68b770a7e3402285cbc9089f12cca108bce87e32c4c3438a6e876b08446a98b1311ad0ebe02394a30c42188c25b8b648713457c9e4942a84ff011c6de88fd0d3609fc7fb936115e909fe6de88fd285502a679f8dd104ba3e7a023c0190dba4fcc05484f70d360d5c00c86dd0b42113c1c49345230a16042c48dc903ba0ed43fb8f5f17de3ddc36582b31a3e011c2d78d92808f399c7a1864521ca09fc0238f8c871302a400c86dd09ee113c34d835707120ebc95f85af1af10ebe8ee8c1718390e267338f431f423754140825d1c0902a600c90a70d360d5c1d791850152477416e86a3107a1bd432a850b0c660fc43b18019071252a473384051cbe478c2f88fdb1bc208bc2338a5d12822d921c4d18505ba1a8c41b87850d360d5c1c48d790b5e4a8c08d823b26ce108c6c58c1e87134774a15838909661afc515450b8c06204c7338f6d08523f4c6ea90e51bc223021d7d1dd0d360d5c00c83af0a163d0c9fa8fa11baa08b412e837f22ad142e8ee86a3106e0fc400c86dd0d360d5c3c283731af20f242d781dd0a164a8c95f811b23664d9c93f8dab183d142e3518837107219e45ec942b0a1628aa1d7c6a3107a1bd441b90c50d36180c7a18fa11baa0974a158a67075e44845b98b0487e327b41f882dd0d7d0fc6351883520361a044f6869b06ae006436e837307e20f0236bc2a30dad308630b8621192a13fc6664c1da3324d8460e84fd182530769b08c20982f19e460e8c3326c21fe442c84b3182e214460a4c338a7e14dc8b94c1d9f224d8460e84fd18653e4629f8f9098674d84619519b997e309487c936097932f7427f8bc8a3332a6c27e8388a2e72a8c27e8ab8a19b45cc3fc4bd98d024d04259838896e718d409890cd0caa2f645b98c2104f63ea2874c53f09662294553d121154d2a569a08389096643a454a9497153546363108623231a2d928cbcaa5285511d629f8474848b4cf4122902a93af42549e9464d93ae41bc3268c4693af27540fb89d6a32b4cf4a614c61875e146c5334c5f98be318462e51938c0616ea5a3c6250c4e2d1a843c6250c4e2b72602c6812236449441b8de3180a189456e4de395ca18a45884ab7956e378a80ccff91bd1082e10586769b7f021c04180bb018e421a105c20b1e6d113e22785889b53) (ReplayFast.packedGroup 6 0x35ca34ec0b7003111be41b90c508dd191631c88d48c23136c5488db509b118068a98aac8aaf101c7ba43098b3e0c22285c53521f113d630e8db0823329d408c444f8942347a1f1c67b1b6d0ebe30b8b86862301445ce42ef861e291a102c08707c507d66489098811b0b940464105a5523fd205bc311020a446c41b87fd03ea02dc1bc82790732011c321844f05de0ebc10a945704090bbe88d8837218a1a0414284b505dd11ee27b92be85df446c41b87fd165640dc10a85ab05de0fcc08d84df254619d467280b519ed113e88d88352036293c477854324fa386a188c105016e011c36e869b276a080c302808f06220d5c150812d17aa135c8714311802a353c1c68356820b0414188861f1ae6191447e43118d02011c9e89125008e190a082c1f5016e09e41cc80470c8604141888ee5075f446c41a901b0d022c5446688cb25965344429926e8623446c41b90c50d023b946b98a67050b163c142930c820b190c88d8835203620dc8628379062233441d78d7325aa0414530431186f20b6c321911b106a406c41b90c514c214fc56783af2506434216dc6810c864492101c6dd276a0e346d492d483eb07d488d88370ffa431410189ed185a515c02782db17ba49bc31b8547096e34bc61a42dba23620dc3fe8c2d218a163c1424203816e07d488d8837218a0de402389ed1a6a080c1d742858c6e11ba101c9ed25aa099c21041f5816e011c5ef81f5040612d45fc4203808e2f7c1bc86dd03b627b430d8b8683eb011c5ef82db1505041613390d0819b283489240b7819a02dc0828047040607d41d0420383ea1afc891864483eb33bc88d883703ea448c1018add042a0bbc1c692d5023600540038bd484070dec67789ad19de446c41b87fd206e085417785ab02360fcc1fc92a309be2da45b38675016907d667781f515ba448c2ab41f599de18940fa844914b107d63128cef0aad04160668047016e27844d789c7223620dc3fe8681042620b428981050b161a6c5e986050d320b946238ed12279033605b8047223620dc3b981f5019a0a1489189e90622080c34e4311a23620dc3c28839008e1a6c33c831116222fd47a28b1e86230c74302844e850b1a643409123224a298496a912f02b632ba0fac0b7008e033414280472246446c41b8773063a07d434e820317be23045fc41f58d36011c300911b106e1e1418881f5089f076c1bd815f0732084481a831b1e0e03f408d818b11f2368489b8ec286232f442598bde850b011c05b80cd223620dc3b986812246449453293bd0407084496a8267050903365bc84b316d502de10180470cf20c4406680b7223620dc27a8ae315ba40c456b40cd808e080c188844f19de27843408311223620dc3c280cd19de29ec4f3444f808e080c188911b106e1e14066844f1dca2cda227c04704060c4488d88370f0a03343408a7b1c12368c59d43118d3a446c41b8785062218445bc4311a23620dc3c28681062218a453d8e0917f246bc6204311972e14ec3b742038406011c34d8357062211ea101c69b089e080c023869b0a16084c1ab8ddb1e85080e34d877b21520d5c101837f1d8a21523bdd11b106e1e1402389d3019a155a3b7d1231ae513d667784f515e51afe47e8c048d3b2c9c588853b180919166b98ee5279118465ef8d53184d11ee05b911b106e11ec4d684c115de456452d45579dca35cc536853f166d142e23d84cf8c2a35e223dce351ae507d65968ec51d5503363138b470c4a1a8459b40b7a10e378a023c69b008e08b406681f50b2e02dc6df8daf080a22a434c859706b6360c75941f5819a08b402391dd03ea13dc34d835b0d32165c18392e70692225c1248eb31e6e1a0427081290a1507d623d8047019a1a6434d822d06b6165c1838349153e0dfc35188410f5220e433c8dc523ba07d48888f0288f7033402386990b2e0c1c654435996c2133a0facc6717ea31ea066c69b03ea08b4066862d004a49c4322840d080a1e3404a40cd808e07d411686810d3e20f441a88050dea406c1ac868123ba0c1c1bb80cd224a1a7c41a87db2036477435f837f06d2099c23d86371a6e18442ab8ca688f711ec259869c8e5b0c1c48d836a8d7f4b2c6c8879119122e8c3794557907a1bd432a88350fb6406c41b90c509661a7462f851b0c220b9c5c843598d02155c854835909e20c2a122c2451e01155e27e864c86b3155c6288c59222e315a0fac1f50d7e08b4340869f107a201427b872d06b244948cc877b26b2131c95f8a91080a1c3401c81eb0d3e20d480d883d0dea20dc86292cb11de18dc86894d106fe0e0c1c2830b24f209a41768ffd091e1dbc47187188e5b1a0434f8837218a19e43969059224a12cc553472d9ae6229429f84fd157d1afe310861706b332ec27e8c94840b357466641f58fea011c340822d0d4620dc8628835203620f437a8805063a0d64a158a9503ea1dec1028cf10eb64e02102c835203620dc86290d11b8a1afc133837f05ce0c1c7008b7a83eb319c4aa8cd31976229420b8ea71cda18e43c084b9095e34cc102871b1a3607d4174923486b31fd435188350fb620f440286171e92477430a8cbb192a1cb420b8d3306b2375a3fac6a3106e431431090e928550d662638375081a10141ac8fd706ca3ff2396c69d19291c360ad90fa8d3b334c66287f51975155e27e85568c9b)))) (q (q (ReplayFast.packedGroup 6 0xdfc40e881f0ffa1e143b08d691cd2354c12f867319362d9c1068ab2864b1a342fd8324881f327c174831719421a5431b82e917960e6430b8655103a206c3fe901b1cd23ac464d8c151ce217e418384a7151e3ee2047cca1160e326c047831d223620f437a840f0c6e327a207c61f126e24d43c8802b0caa069c24780ed05720ba492743db886a0012109ca6d1025079e703843f0866366a063c0c703c6141436c84c71c45031e57283db098e057c06384e10a0a1ad49e086bd1b16213c6e98e6512863f1a063c0c70cea079c54782f71ada258c70041e789a20f6c0f380c70992084c79b840f0eaa079c25e85aa8eab07ec9bf82248b5744ec1d044bd87b619d4338866d0db207540ec87bf0d7640fc1a8822504922c2a1edc4c9084612943df93c08427079c268805b08120fcc2638675097a084c1be82a7031e099c0a285ab15261d5446b8215141e281c1ed8a028eab26ec4db875513852a4e5738a1a91af085454982e915b916ae4f089e913ca1d544f64213837e084c46b85ab159e2b722d5d1230b56204e58082e516bd16ae33d88130b561ffc56f82e529ae24cc57d4adf96ae2fd45ad4add9b2a3ccc21b8f3491af448c46b83dd073e0e8ca0a8adf15c20dfc5368add0a9e31bc33d85371709235e89187a10ffa2b9c33d85ab11c61fe429b8aef11ae2b72577c21726e22bba573c4b31451084e891821316d631546498ca517a20f7429b867d2351084e33d82130b56200c3ff87a915ce313c4998c5295cf505474383a295cb19b484093c1099219d43388c81094e460c2f641e7818e19b42fc908103ce13440f18d450c5a0e820f3c4c90cda19c42fc8c81099619d435b84e10d8a01ac6a440c78192031c04286750cda079c36c85050d761924686908d0165079e06280bb03cd2b6e110821f00712b661a8869706b50016002807295af038c03b4acf90263a145e1821116bd2ace2fc8ec88427084c56d47e99b9e374c28b8d748a8b187c2a247558b1e40943f487ff0ea903d629b80f4914b1b748e5460d8c2e22943064aafa9da3c6c9b34aad8bb24c62553cc2b008d2a9638a80469507122c231884889331c9c3db84ed093243ac081432785ca0ba44e4425795060c9c55282571872139c6b14aa59b36139c6b04327864e097412d8eba95072a0c2738ebd1ca6359254fcd1914612a5626583ea9527287c47e8a1a951f03548bc4a8b9ea637e412c8f8094bb064452e818e950b178c0689132836706cc0ae945c950730e47994a7d90ca109a53dd1e31f9d16fe20385be94f33cbc4ec488f8cda223a278c55b054613c44278fe294e71a147c34a6f8bf21ae2536c2e905ce2b92534cf230ca23c4a533c9ad05ce26ca184c273061129961578d6d05610f061e083c2895f151c2574a63978a00e41108c0294c318b4110840d1da9198e3388daf1e6d017e331864f00bd29760d485e294b742e433b4a59a2263532523d2012572109c1f4852a88ff4ae4857847e921f1a5c4874a13854639ca506cf2b0c1d254640e808b0ee60a2a4a5c4c71295203e2a1880e898b101c262494ba7664a9248dc6230c72246a48fc62312374d0ca69436b9d1e0c4a0e3c307038e0daa201c403081622a2186c38d061a1a6454243c1a3160f02487c6d926e5084e10a8213166923f631b8b6291c736247f38213167123764de84b71369235e10a8b368c0318044d68215138d219611d8864803f00cc00f803512f5235642b8d3883db0c1c1c681ed225d233611d8a7488bb45ec22e48cb8c6e32ca460c6c50d920f22452c443236d223e33886750691220e5d287ad081204a42704881a7ae1362285d1530a15214e263916e905b264c29c89ba8c03085ca81450b8c02142c7d548138b422b623fac2731d511f6e0da82408f1b18dc88a4721877a006204ec09d1b851a967ae847e8beb135c0c8446d8c6e4b2c88a8858877b17d43c683f3019a11b4390862f0d020ef471f820d1ea117d623680cd0e42446c41b87fd06f6254496986a50236049c3c683f3080230b401c89ed0bea08341398efa8f1b0334236943f0e411e0621184a511051a9609486a488db02dc1068f41016e083430f868108d91dbe01b8df68ed3089405b40cd8032446c3b4872106f220f444080cc8ed3446c41b87850b4227b43b4876f0f021a8430f8d730a7a2caa3c0cc4518861dee29e8d728edf1c841bc80cd0c5e410a3b4ca8f13da446c41b878514d11c862d08b9f223620d480d8837218a1ff434083990e421dbc2c7945724de53449658c0d01da069c0f7848f0ed2111c73488dc8edf1c8488d88370f0a27b45a886a115cd1c8688d88370ffa33bc4f6858f28ae13d6340863709e9190e545853d0c851afe531853d28791a7634e85350a7229ca34ecb8d0a7a29c2321c535151112be2a48ab8819b033423dc2db041a3d02066c61f019a2eac34382db041a11b6819858f13d9033631282db041a033429f82db041a189488d88370ffa16ac1fc8da314f10b6e236804705b511b60238e3508da02dc02386431ae611ec4f08da3041e446c41b8d7319de20d480d90c50d02440c4478a1324de5344965842105da12bc0d3844688f7446c41a901b0d02248448f8a931776319c6779037261a0fcc23d912688db1a7418386250d7e14fc23687211d3a43ba390c1371d3a2b4488d8699106e1c8465446bf8c4a) (q (ReplayFast.packedGroup 6 0x1d60778f0b1b4a29b406c87d521ea283c0788f591b4a030c15d82b51ede3d5c03a845911460f2c14b882b0b82104203ac0f11eb20ad47ab82bb1ede02646d240639ed6018c3d98f6711f2392407880751eb1026604c847905aa3d8c30580ca91f33dac6d2848f14da03640618aa50e0a1f5c47c4aa594da260a3d9c48f14da2a943ea87d30dfe1ecc3e38add1eb203c446b8e4895bb0aec15a8adc912b22544ba4add9b4a3db47b78a6d029a3d8c021846301960f3c5d983fd04ba2d8a552ca6d01b212ec23384631c923d8c0788f5905762b72031cf6b00c6392407880ef1b4a3d64552865100ea3dbc7b68f67029a2a0c7b14aa59b4a3c2c53680d9141f01843ea87d10dfe004c001807280eb19447b791711ed9018e7b5848f14da0364061807b00ea3b1c03181a50f8a1f4447cc4bb08e2283a03acf6b091e036406180c101762a9478591a11b4a3d6403080751afe23e47734add9ede05347b64075807a29b406c86fb0fa201d425d8651112a11c47b7814d1ec52a9603d8f6b091e2a940098acf80c23692557c279050209f479292691ead2a9653680d90fa212ec2338aa1a39a3d9a549ce9b14df17147b34a6d9ad6030c5018a0fa3c63d8a501c43b1b49258e3288f58919323243894939887a10dc7b189379eda05347b249359ec6247e8fd8f648b8b057c0b18ee70212171206fd0ff01be09e413e8f2505aa3d5a46bc9831b4923260ca819710c33b9c427c8f91d8d204e26b8e9a8b37166ca5547e38cf64b1a072c74701ca15d417481ce8ecb028481144038bf2100a3aac691070218e47ff45698ad223ba372c2a31fc91906106904e880718ac34b8d450b2e102c20186771bd2166c46442e384220b8c360881d104a1dcc3c287a9051640d418d9139060a34ea2fdc6950d6d177e1678d11107d173631b85aa8b6f3a5c6af82591d3d16ae30b933e802f005c8be458d86fe3fd22b5c67d220e0b4436181bf05ba1e2c9698d8d1c7d14361ad888e89831b7461d44bd8d1618dc73d447381c6434a16cc5db05b24cba12bc2571c31119658b8be504222dfa1c3c021244d0c9603f9218864350347bc427b8a12156a0ebc1d701ad09ae0948f36846719e411942378c46534a119c6c325564492116c3011c01086634a8a6e811b02345e540f5841a02da047c2e504723c9c6a9408d811a08dc11983a1045a31440ed86db011e327410c8c9b0cfa327c93b8c3b182a323407a8c9727e2046c5578b06846f023c64e8ca1046e2c1a046caa1011e327431c8e3d0432326c33e8b0704662d9c6188211123e0234650853d0a72323464c8c97080e177a119c08f193a2c1c1168c5104661b6c650823783ee327a119c219193618b4116906918a108b60478c9d0c72023c64e822d06fe3484583422d845a147460a823319420c1c64f8617011e327471e8219193619f411b885d104e1b3c2a1826b103a431447384430a1a49fc64b426b86162d9c2b4862d06ea3ae464c4237811e327440586f502620c2c1338e0116cd08ce183808f193a446c3c8883d06fe1bd41858b671c02099c3418c9e845b41ec1168219193619f486d8b670c5a0dd464f808f193a164471e81310d06185c40b880b19424cfc3d4885d07461b3c75c856b193108b60478e3d0432326c133822d1ffe0dfc1c08c15060e380486f422d84ce083416e827b16ce18b41354219811e38f464e858d193e190430c8b07042a16945b18e0b22ee1fec401826719561f8c3b287b90f8253b42e690f30e0a305411b823325aa09a462882e30642260c132408f864a326c5e58b070a3208646288bcb064a326c0478b07042a1b6c1c3822d0c661ba464f8c8d08ca382a10cc473182a0c9464d822d0c66170449b893517963ac443087a910b61e3c42c87850702147418193670d422cc41ce839f041e086483e8197181203e4170872924621b92239c47306fe2c1c1928c9b0c3e08b43198bbc88e70c1c1928c9b0c3e0e1c11686331c02327c1338421218a20745ac8b06811f0c94047440f860e38021c3cb0716ce2f2c1928c9b0c4e08b431984c1103a534a192c3250c2e327a192c3870bf23284767822d0c660c941c38b070bf2328455685db0d320c742cb8937126a195417482df05d64084675802a870f165c1c38b670c5a2f142db832512723aca1c3cb07064a188c5e5867d0d3208b431982e50422311c65086e318a20c1c7718c8d011a2a841bb83871db24b8481643878a76420464c4325845a18cc49b8935182a0c945b38623160e0b945e5867d0422354c3c487830f161ddc80d828b0d1a1b4436786c3070e069c24784730ad203848244325982a0c942fc8ca1118a20dc3c2840f041a46bc5e5440f864a17e45528ca0864b18b460a8597045a3b242db8bc5041a2f2c37b8ca10d2a52ac80e425f85d24e2a116cb07081e314464f8bcb04be0b945b38325182a08b481c8c9a845b305425e8ca117963dc438a822c897b18b42cb86951ce217e45598d450bde21ec06a91e2864b314430b8bcb0cfa18dc1928c9b0dc618b4650911b005620dc3fc8569272a3262192c21525062d8a12fc40f18a2327c30b8bcb04be18dc18b86551942207437187fd1cd2326a12fcc9f0c2e2f2c12f8637062e1954650881d0d2a1ff47348c9b0b2e446212fcc15081e31445e5822f1a7a0c0c64f86170c6e0c5c19286551942) (ReplayFast.packedGroup 6 0x3dac06180bf01823d3c0798e491eb2025c74d80e50e6e024c0658ee70342059407d81468127039438580bf0182030c7a78e491b4a00f403a80d9246e38340498f631ece11849dd40e5817e03040618f4f1c920a5c6d24097817e03040618f4f1c92369401e80f300ea003c7b580630cde19d453680bb02160f5c77381a1012e03940fe8843079603a444d8229044616842d982791ec611c491b870f07f903a603180bf0182030c7a78e4900f6369401e80f31eb2003c7b5848f14da04bc15c82b51ec20d847ab40e5817e03040618f4f1c9201ec6d2803d01e63d640078f6b091e29b406c860b1e4a25d409782810dfa0aec3848f6f1c1a024c22c8f66812f03cc7ac80bf0182030c7a78e491b4a29b402b80590c163c947b189750502450491b4075801e49ec0078f6b091e018c1b18f6106ce069c7ab80751c9203c40778da51eb23c2c603857107361d34803407580c60d8c7b083671eae003c7b581a7091e03646d28061052e47f2024c111229501062388ecd0091003e0318a6d01b2067c7858099001e3d8c6d28f3900861bec37e87010e661c243a680e51dce01040248c6d039239242b380f120d63d64284839b02923d84080807480830104724819f1e16039477381611d360144031810b012e04aa072c00f1ec6369479c86fb0f56025c03180bf022a057448480e48083003c7b1819f1b4a3ce437d87ab012e3c2c03180bf02c601047738f67022a057428483d8812f025c773815f001e3d8c031819f1e16026453680d91b4a3ce402189430df61c046368e490e661d3407881c91eb2159c1cd906b1ec214240a1814902023b1a04bc15f001e3d8c031819f1e160264339866f0cea03646d280611e72250c37f8e4901e20b5404b8f591c264eac7ab8f67091634b2007c00f1b4902660cc81971ec201d60a18ec6808305a42e2400f833e3c2c1138ec7032e018403180d923f63d94246814b01e201547ac80410dfe34b47ab820700ea020403e8f671dce0454007407580c6067c78591fb1eca052c0788f5900c2089c7638197091a036402a80410dfe34b47ab809906c23d82020c063008201d40fe92ec8133067c78591fb1eca052c0788f59091a089c763819700c20e6c07487470132401a113c0630222453a0cfc19f1ec602ec06180c11ebe3d6405f8f4f1c923694113846108ce343c7b3422794da089a0cfc0bb018603047af8f59017e3d3c7248da500c619bc33a8a6d01b211c40cf8ee7128643fc0b2827905023a6c792810b00ae210c8eb83cb0b4250920cfc0bf0182030c7a78e4908e202ec7af8f591b4a29b406590fe81cb142407240cb80c619cc337867504fa032a072c3d91ecd032e7098f5680eb3694536898315ae3924078889a80c713a472480f11eb2032c03a8f65091a13a472483bf1ed236940778f0b01e23d640318a6d033e17f456b800301ca3a347b040e580c2066407480e4833f13a472483bf1ed203bc785857501e23d6403180d90e021d34746819f1ec1152e38287d715062a82274c54b0176030c03180c109d23c2c7af8f591b4a29b455790fe844f43fc13c828104fa3c947ab805b044e16cc7b6463f89163d9a2a5c46100c6119c7b384711a1e3d8a274cda5007a0efc7b4806314da15d42fe86fd0e021c14384874d0fae20c4773863f1ec613a423084670a9513a653680d9017e13a404884bb1d36122c537463f9b4a0efc7b4803d14da17f438287d70dfa1c242ba8063017e11c40248a8309d22a4a2e2c5c51d35107e1f38ee6877f0efc03a8f6500c6030c0a591ad1e15052e7248da5007a123453680d9052e1c2c39b874b0f921f5420f8f63029612ec418846108ce1746773854b9c723d9a0a5c56720d614242a584671ece14a47738163032a052a2a5c0d9017e13a40488bfd1525107e4c186fd0f6200f42389406877f01d453680d91b4a0b547b183bf00e600fc40943bf8df6018c03a80ef05aa3d8c78580f11eb23d94246806714da19447b78f6d077e3d8490284d10ba10efe1bf839b01d20efc48e42d581e23d646d28f65091a036406180c1249a170432886471edd01d603180c300ea3db204cc5670e5d01d68a3920080c7030c03180751eca3db455684291a1a418203acf6b096a02fc06080c30ae23c2c7a78e4901e63d6403a8279050209f47928f5705aa032a03ac0bf0182030c2b88f0b1e9e39246d2803d00c203cc7ac848f14da0364411870b21ea1bfc44a897500820b7c378854b165e107c7b185c10b6617fa031cf6b00c63d9403a80991c91175e8a48ec6813302646d2445988c211c422c40998132123c53680d9052e1f5425d846108ce11c47b384599ec60f846c0429794da0a5a208c4d71ec502667b786511eb203cc033863f01310a5e37f898281333c2c03d8a6d00261bec46b407580c63d947b580f11eb201d404c80cb8ca23dba04ccf6b1ece03bc785819b01e23d646d280cb1eae0ad404c86ec81973d9c0788da50182032c020829324d101066d2860b00823c92065c6fb0f6e02648ba407581e23d642478a6d01b201d437d87050f6e1f5c06584bb0ca20f2c2308d811edd01d60778f0b033603c47ac8067091e29b406c80c300ea12ec32884611eda3dbc2088f571a5a0a5c87a80ca88234e946c087110bae3faa14bc0c3079a37647b140cb81e23d643288f6f1b4a20ac04cc5c12371))) (q (ReplayFast.packedGroup 6 0xc478580eb08c2002474d8f6b0196066c2b881c9097605843ea8ee721ea01dc59740db814a00147b1842d091a00c478580eb08c2002474d84a108a63dac065819b0ae2072425d815f02c21f4477384991d463b1a052c0311e1600147b180eb014a122424f84a31eca3dbc6d28639249902960868da5000a3d8c05280311e16002474d8f390df61ccc06d8567063e037e8e48ee681b700147b18f390e021d342468067014a00c478580eb0112002474d800f0082035c15980db04823b9a06dc07d032a058423940a580623c2c075800f1ed6066c2b880cb0392057c052802308ae001400492a2819700140a48f62806304340028f631b4a3ce437d87b70dfe039c0308031065e036c76380f303563b9c03e80cb03423dac25091ac81971234044800f0f760acc06580d681b712340188063000a3d8c6d28f390df61c9c37f80e700c2003c0818f6b0af60c7c1188ee7056601f40ce87ba80c7002474d80f701f2018a002c03100123a6c06d8e49239a3d9406f80e102d205947858ee71b4a35ac00286fb01e63b1c24c81931ed503ce087914a81b7003c23c8055014a002474d8da5007e057c8e68f65086a039c03986fd219603ca018c0db00623daa06dc00901b63924a3885250012136a018c4431b4a039c01840db81b6041e0888f0a81b7002474d80db1dce059406f40db8886041c7b585291b4a3da48e68f65086e128406d80091d36037c0af816f19161af47638567022a3dac2948909006a414208ac4e7091a12643e887df09764a84281411180123a6c0b480de820f369406d80319ed23d9c0048e9b1b4a00fc21f856d091e01cc37d87010e0a1edc3f087d70976118408a81071ec600c40888f64822b15b47b3849f1eca138c28041079ed215b46d2843f091e002474d803f00e61c143eb84bb08c242649dd40df80123a6c06f810682234264822410da39a3d92083c0e100123a6c0228da5020e3d9c8b292fa820f369407080091d36011404591cd1eca1c7c1ed40f38246002474d80df81f203ec430407789da213a021c3df084612947b580d3215e36947b4843f011a13947b68ec70bba174c498404180123a6c0dc81af036a3b1c7858ee702c212b201ecf3922d22a0a004c0f30296002403b8f65007a3b1c95f91490b0606e480f403d9b4a00f403b8f6500123d8c0a384910bce3dba01ec0091ec6052c7b4803d087a369201ec0df1dce01046d28f0b00123d8c01e80f30ace010c380874d106246d4724404180123d8c0a5803d01e6003c0838f6b0afa06bc08a8da50082051c724849121460eac7b791e7113e2204188410781be3b9c0a58f6901e6159c272879d0759037e004814b01be4afc1eb40df81be3dac0a58f6909ca00247b180f30ace3c2c6d280430e021f8428040df8012052c01e852709b1010e02185fc801300247b2807782960432004cda50012392408383df0082119c8298f668083052c7b4843f13061c143eb87010e9a1bf438480db007a03cc2b384bb091e12442458f6b1ede3d9c484808901be3b9c7ac883100823c2a004c14b1ed200f400790a3075611e42308f6709163694073843f02c61f543e986ff0f8e1dfc03980771e4a002487b82930896226c0a6899c820f0f7c0a58f6901ee041c0848ec71dce06740ae8e49022204cc39887d71b4a058e01e800f0756052c7b480f30ace039c21f812e82bb0f7c0838ec702123b9c0ce80f702963da4088813320c61c046d2843f1305052e0a58f67239a05720a5cda50916052a0aecda51eca12340a5c411028f00f40798567022a3ce48b48848807b03cc2b3815f007a39240c0817d1e163b9c0ca81471ec603ac0e481498e961bfc79c8da4828f369401e8e4903023c2c0be8ee7032a03cc2b3815f01d607243a787d70e961bfc0c3800f02922b5c3bf8f2521da3ae409780532456226a097c46108f218fc25d403d81e6057c2b3812f1ec636940a38f0b007a052621f8148807b036c4c1803d0e023dac3a68e288293135c7b4414782be05dc77385d70286369406d87070df64bec4c18f67239a35aa0a1c73325f104be0af89431b4900f6075803d13061bf438087090e9a024497d883108c2174208ac00f08c211c41d58e4882033a4c4cd40f381e63da408a810114310446272812e820304447b2810107be03cc7b4856d025f47e47b541019b4a03cc7b481111eca3d8c95f81010a963ce208ac43f1b490446079810d9ed210cc04684e309ce3dac8a88ec6820315d42b68f0b20ee3daa079c0f308c20bc2079c4d71ec6280c6d280431e721bf43d8940707f63d941e78aa081d310ec0218f3908c60f3ca0140e58ab619a47b540d98256043426c40cb8946025e31d8f6e812742f48db83b880eb41847b64063a2963b1a020c491091e3dbc5f78f6a801f01047248da501e23d640078f6b01263c2c53680d900ea018c7ab407580c2066c2b8848f180e34b43a686ff039e0ba456b4063808239246d2806101e23d640078f6b01263c2c0cd8571091e018c339866f0cea036470983611dce3d8403e839b0eb901060078f6b01263c2c2b8848f14da036404b84bb0fa61c240208091007a3692020c0411d36024c7858075017e057c0b1841e812f11c404b8f628083003c7b580931e1615c42478a6d01b201140b480411ec6025c7668090812f01d4061846108ce4eec7b34093801e) (q (ReplayFast.packedGroup 6 0x1de7708407090a0c4a011c62b225e0e340ad802313323ff2011c023185e298c2cb860280eb0144084817d025501ce36386c900ea49c403940758d9218642c78fa5299e424a039c097132e14e44f2807713c6277c30c80750d1601cc4f540978d8e1b249da40778d8e1b24935407593da01d44f386c70d92277404b807706fe0e044ed869906ea4ed44e3806713de4af428282ef0f99025e34589e280ef1b2423640758d8e159c29d853d13c21df44cb40738c023e3a033c9ed238e26ba031c69916110126860860f06fe099c20740418cfa02c201fc63505d2383a01ec2f7044a00fc020804900c633bc01e82e705ca2baa031c03f0082187c0248063044a0bdc1ad8f3105d2368c59940639b462b52024c6010081010e4e989e9042226fa020c21305ee0d6c3028fa0807f0bdc1128ab714f200f61ad8f30806320fc28f80139f7237ec12e8f54801f1b2436290731181002660594ed18f5001e4d68ed9136500160028f67000e3d8c6d28f39007a1bec37e85670f5601dc1ec85471ed5001e00783df0062108c2b090af00263c2c0318007009247044478074800f003c2528f6b1ede12247638009000e258a004c1a51b4a039c7b78061000a3d9c04080091d363d5c9bd832505821bfc38989710f8e153c259844c800f003c2528f6b1d8e06946d280e71ede01840028f670102001c37d86ff0e6636147b083651a2a3b9a003c00f094a3dac76381a51b4a039c0048e9b007e01840098f0b12e201047b082c709664614003827908323922020c0d5242900c60078f6d07be00c48578423008617742e9840909a203247f7867680631934046400f80ce01040098f0b006200147b3800f229603cc08991b31dce3dac29985171ad6285a020c0131e1600c40d580051ece002474d815f1b4a00fc033914b00c603cc0898ee7008215ec7b58d6b0342145c0738be080cf004c7858031035600240a08053911e136a020d16f01c900c67638f65000a3d9c0048e9b1b4a00fc0188d6b008232aa018cda500623b1c7b284ed09ce3dac7b48d6b00263c2c2bd81af00123a6c01f80051ece3d941ea849301ce01cc37d87b70f5636b45fe844b0c6a14248858f6e806300c476340418f7a1f0483187051c562d4a018c461000a3d9c0098f0b08ce118c7248f6300aa212c05c815f1dce00c40738da48063002474d8da51ad600fc03981430df5004e56780310ae203ac0028f67092a066c04080091d36014c00987bb0e26434c3a3872b21e6057c0b0816b039e3b9c05281111c9201047b1800f00aa028c69283df012e3b1c0338f6f0ca2193c7ac904103120a7c2c64097801e044472480411ec6015405182790106043c75180391ffa0d940f582691ead014e0208f6300a63b1c04c80a518363dbc15d80971eb102966b586ff01d6002474d89711b4902660888e4900823d8c02a8083006215c4075819b0a8600140048e9b001e1d2c0e481cf02be058417080a31dce3d64147829b021e3a8c1ac93d70a55014e15980310ae203ac0cd800f00a63d6404b8f6f00ce1cac3a5915480cf002474d80f900823d8c0338030812f0acc0888e4900823d8c02a800f058e0b047b08f57264e0a3c23e83a505f5014e32880531edd019e081893680a7002474d80f900823d8c018857101d6066c1708f6d039e05343a58f650e56040a020c0310ae200140658f66806300147b38f6b0062124c7b2809723f63d8a018c0671ede00c47b4804112723692020c0671ede014c7b0819900623da47b580051ece02040048e9b001e369401f80e30bfa026438082bf0e9a227c2ba804081131ed4392406780a63d840cc80051ece02040048e9b058e019c724804501ba02246d2809980c20262044c0971ec600c47b48f6b1b4a10dc48f406780623dac0448066813342fc2fe4067812e3d8c0298f61058e00c47b48f6b23f63d940338199000a3d9c040800f01d615d437c90d30fae057c0979256812f00c4004908e80a700c47b48f6b000a3d9c0048e9b001e044407585751c92020c79e8f6f1b4a00fc01e843f0bfa3d8c37d87050ca201543b387d71eb204bc053932700a609e47ab8f2503de06b2044cf69087210cc49a40319ed600c46b580091d363dac6d2803f01c601cc37d873300623d940888e4901123b1c0cb8097036a037a044cf6b011204447248055010602340188f65000a3d9c24983d500123a6c6d2803f01c601cc37d87b7083a1a3c03384f70102003c69281b9012e065404c81991dce3d8408792e51e7a0cfc7b783e50b8600e40f586e101fa03fc3ec84c2812f020c0028f6709260f543db841d00ce020400787c50566035c2548096811300147b380311eca124c1ea8f6301b60224052841d00ce020407588c90b820acc31d92bb1edd036e7b180051ece159c065c03d1b4902960028f6700623d9424987b921ea1f54044856701d6118c25d4089800a3d9c03bc7c704f60f62026cbed0ab500c6252842307d200248fd84de800b00147248031020d001608680311e16029423080091d3600147b18d2501963b9c03e80fb032a058402680e100ee036c044800f0566035c0dd8f61057e0ae47ac828f232209da070c0090062032c1bb818a809b10b424683cd00ce03ac02687c50f764354869871d0f5e43d42b9812107fa0cbc10785448197036c3ed8077814a00147b1842d091a) (ReplayFast.packedGroup 6 0x6741748655103a431430782670f0a091c18a837f0459007e0ce8a0105d2185c015801f143a164431a8655103a207c3fe8785218a202430794ed04ce27cc34b80e31cd2091c50d837f006208341168314806318b476485df0ce21cec018401f833a280406f863303de280406f8633005618b45e281890b2e3514071820d00561a54446851d13e60c1c00f900881bf00ac34a819d05d2223431b81fd0bde396c1018a1b0c5a2f140c48d4501be083407183df0072147449189f3060e4f541ba84ef21ba3e8a101c63703d606720fec637033a165c0f7ca1b03d7150410a80e281af08540ce402b944200ac30b80d6805707ac0af8a211116221c88d8637062e20d4420879100560b7415c901b0f520dfc0d38569143203b4247801521a62804a0a89b483d728844458887002e266a0e8cce3008d005e30b86810c6e0c5c6b9908b0f2200ac15c853f002d073e174831681f7055c07d41c98c1606720d6c24d10f644120d2c059047604aca0c85ad0b9106862f892be833b06840ce89b68343270c0a3800700c626fc46e8505034220b426380f7257e404c29841a1828e237436c80631e1226fa0a3c14709ee271435188370ffa001c36080e300c626fc4da8da30086270c19889b70c5e1e320a3c9c5000e1b0403189bf028e270492f813700860fcc00392bf137620b429b943f136d051e4e280070d82038c03189bf13861c846d1820d00861a0498683f3000e21e495f84d909c220b4184826a825f1fe442c87a10fde1e3c1c093a9073e0bb4097400780c626fc00389b7136a0fe466789c2800f051c00389c500c62d744df4147800e31a44da4007800e26f436c86e901c6018c4df89ad0086189c25f4007828e26cc0718063137e001c4c981a1022626b20d0c1470ace001c87089931366018c4df867b0c3e3a24878837f13620c1c70089c304ce04562c785cc800f018c4df861f028e26cc0718063137e19ec3f78827108e42243bb8377000e04542b589b106fe39449ea89bb028a270c0cfc6370cbd001e4d980e300c626fc33d89ad0086001c80793150629051e0a389c501c6018c4df867b033e26b431386c30f1607b48e189b0833f051c77f89c4828f018c85089be80c723744da80630dba12cc0a389b680c7067c4da835b13722714539883d100a31a44e191570032447c1bf80631381067e46e819d136e18ac4da8505080e35145f58200833b12cc4da419b841a046c220804681f703ec95f41978d8a29945c540f3835203ca0cac4ab0b35064e2cf89108313165c559417d890a3d6a0bdc6190ddd059633a8ac682c70cac8ca41618c4649ca0aec1db1e8a0e3496a8203002a4aa413a83c505f1053e3158d78829b18641a9414b86f64b3200bc0ed091e005a0a3c62b24d504fe31c86e48267031c0c8412f86063ac446f915b20fa12740cd817a80cf0ba4033412193da0e240908147025e3bfc5ff412f825e2fe40a3812106f21a6c099862f220104be097831d0c2e04841cc8901120604fc3718af317fe4b54133863729a21e44015911b05d60b7c0d38837071643143cb8ddf252104fe0a3862d024204fc7798bfe827f2fec097812125061a0a097caf3029a2ffc5d8912917f6052c5fc88c5106a406c2cb8687028e04841bc890514c22a9c0978bdd1eb604fc31b86d115b60dfc0848f9c829b052c5fc81470c5a3bcc090414b82420ef45ff81210db60e2409091bb028d04861c48bc102422ec457982e90fe227b2090c9ed0c6e185c0a38bc10296534432a824717fe207440d837f218a406c1ba830706d2099c606852102422fc20a5c6931781050e34886390285052679d8d96828f051c5e0837302822ffc36d8cb916762bcc17289ed0c3a195440e87fd127a2fe48e58388828f32e459d83ed0742053a0a1c381163105064f68b3b20de2bca09fcbcf027e12cc5ee413f8d021a7c41a901b13da23bc4f88bf082672ffc5f4868517ba27b431b858f0d3e11bc0e8412f89662f3a090c9050b1e16445fc840317f5045633e880c8227044c313821705ce0a2c33e8115063605a40b7885e822b1e2c3c286c30f4205b41ee4113842e189c33e87750ef21ddc84487a506360f740b586c282235314396410f864e299a086c61f042a0c62083c6992095040e1fc8625042a21fc35040ff8c72398207ec6370ca903ee263853108ee43ea07bd2bd0a0a39fa079c17920c9039630b8a5681c7039403989ef0d021a7c41a901b009227a4203862b1daa038c07980f713ca278c42889ec81ef131c29692a327663b7a079c07313de1a0434f88352036150c47789ec80e701cc4f384b713bd01ce07989e30d161b643df89df096627844f4854313da18dc03988e12052010a079c0f313be12dc25989e713c214143df8407174a480c10040e381c626ba079c6950bf242044ef905b13c212c44f340eb8bf217ea033c6c30f520e8c0df8d5080931a6c4f789ed0b1e18643908067223620dc41a90c5203618dc024406793de1a0403389c681cf0dd47d640e581ca277a06cc05701b1039625989e081c71a6c7de89c705ca277c31584070d4a105452c40e180ae48a206fc98b0b7103767238e4d04b2350a06dc30713ad035e6fe808c8197164430d8a0d0b9502e6129933d273102c629f86290fdd02961c993988087180402140a3974a321204cc62f0ec9025e88e94d9027d))))) (q (q (q (ReplayFast.packedGroup 6 0x5485388d9131a085447e8990802b077400a82dd03b61b7403e808100f601fc47988d904220a0c09a87710cce0c043f28c7112fa42d429141dd83ba22840f3897d00fa02044a685471322020465841e7913a14d4435916283bb079c45083730db61b2c43588330a7a14ec4498eff00d20772104c53d0a7622d20f3c99103ce230c1bd898707423d1448c868d02ae01f4040807b00fe18dc25a8db912ae0dfc050820906da10bc71841e79216261c29e867d010201fc6b7899083bb18ac436414199de09e40a0911b106a406c4f685691f61072e00e8a48835b0f7ca0c4165855a0aa20a8d14d056104de18d8c10821b00e47f78f0c8217300446040f7a76208a2051cd8b003d023e44d90e31369015e01c9357025500c602b803105e1023629382cc806304b401880f72532023429383e709b500c694c812d026e00c484b8b0d033a1b6c04783a9076e0ecc96680a301d64ad4900810b04ae2db48b082391aad042e3ab80b28147425c02b8137011e0ecc966808d025a1b6c308866d0ce2132426386b723f218c40ee83b70bfe45fc2b285f701aa34f40d6408f8db61622046c6db1b91015e77f808f011a015c02181e7003d015e11a80570db6473494c8589094a47e40ee91e30e45023e671808d844a18ac8b1405782a202341c3808f0aae015c671408f82a2023441d86db011e46ec021408f803e0e1c0518eff011d028e9ac84c70145037e8e6848081471b6c26c80a30216079c857869520c21ada047c38706e6356c0b28a9120e902360a88ba508c2067436d83992132136c27090b1080e3bfc1129163003e010c2ff847d03ce108c8fc85e1230a419c33481cb1c320cd47828e631c8900c60ce80e301be02340478215213213841f9803120b9037e11b86db0d2a1adc2fc8a32811b425c11b86db0d2a1adc2fc80e3023602341f989f501be28ca046c08f046e1b6c34a86b70bf220ec08d80e3011a425c126824113ea28cc181843b0219093611b86db0d2a1adc07185f9042a28ca120cd9d0872366211cc5b10bfd08de071909713ea08dc9b38789100a28d4a768a36846f28d484b89f50472046c11b8427215e4f2a11bd097026e02340fa8320820716d4112408f811e1b6c08186b70d2a28d2081c103046b04b40a8c6db0ef9040e046808f212e28d42fc80e313ea288c0818a32811f1704046814b011e17fa0a5c4eb215e37d2047c08f0db618b481d408f8296425c4fa808f1399052e0a586db0d6e19bc84b8bad0472170431c823506fe35a46378c71202a05447c1917f17062fc47c0414b826e425c2e0814b03eb40543ab82d71ad1052e84b8bad047217042ff808d029616bc6d341379c4204dc0e8d0af03433d2c00f417b872208da09bc6db10cd041e2138429006e0952020c6230081037e181810c809f2194211404995b2420200bc329002e185c6b940178092005c19484f7098e4afc76083f3003e3a746d94017809213dc0d080168093013c06f8017020e0fcca1f804919de42a2083c4f7002e037c00f84fd0e42225c4418ba50b421b0434d8137146a2ea408340df89ee25b400b804f14161a6c24281d12942101c06f8ec119ce07e436e850d0031013e02785371f11013e27b896d002e013c0968018809f005c02781f50d021a7c41b90c50ffa1b04520835301ae42a2027c1f50d022904986869f106e1ff433c84f7106a05ec3fe9457009e431406b80e311322894182846907ed07d64b68017048207d4340869f106e1dcc44b8f8909ee0744106825309b22a4420285b50b661eb480b8bc5049a42a2129c8971f1213dc0e8820d0992132c56d90a902ba093636094d71a61090600b896d09ee1a6c0fa848503a2037c760888303f21b7428641f5943613f466c4017848207d4126868509fa1a7c41a901b002e26a425e8aa2802f14e452085390d0a1a7c41b90c509fa4a9c44c8016849b07d4018424183ea13dc120824d15722af429b80d91535093629f8539196a036466c4241848207d427b84fd049a14e464780d912d625bc00b424d8aa62682120c1f5148214e44d441f589ee07d495f8241049a13f46748abf080e14fc65d424d94362aa420390d8848313dc0fa92bf07e6426408d86c10d02446c41b87fd0b46199484e89ec83eb13dc31b86d303e9072e0e58d4b04ba096c748422da1c229a2113c9b505ca2d52109c83f0339081e11c8c2484070cd412b8a9e83fb26544e481c513a107be08d817c80bf14f402f41eba8ae27b20c3c6371a1504062cc876e81e703cc0bc907881b3101c44480d919c5037e315840709c2121c0c391ca81af24f40ce403f8c2e00fa018ca2f0a72267a015c0d701c5007e50f802b13e618dc0ce801f139608dc40e87851aa6038a015c637033a007c4e582e50c2e00ac11b881d0ffa1dcc3c290c5127a286c0188a1d0bf21b8c50082f71a5220840718211206a0b8c145866508d500c600f89cb033a08dc41287a9103a43143b9802b0262099c0f683071402526c1bf836901c60ddc33e899b0a5e208200fc01f006218b48b1802a8063038c015819d143639a4401878b03da1a844f9401f833a280400f8a1b0c6e07aa00fc375003e00ac2fc8a1d1402185c0ce82e90c6a195440e90c511ce110c0718031041a20943d494150b22183c133862d256a3ae415786b10d5e040447884f0806318d42c886171402) (ReplayFast.packedGroup 6 0xc034895500221a0431c86210e360ba44694023800601a44c4804712aa00441cc8019223620dc1838773107219e403c86990b2e02b431088ed0442087c6f48bf512ed004600180110d3e1a0400140118022008c41b808100060ef44c4807f106e020441b807b214e032a03dc73f00fa01ec3608621013e22fc0ba811b02fa2552065c839000619e44c284b5013e1ce445f409f9f7a2552040d0c510dd01fe41b90c5010201fc9488003077a20dc3c2877300f601fc48b898911da188c4f6936703360a22011c011106e008c044c61f218a4a9c00189ed1dca234a011c069106e02241b9809f10ea23b401190431309008e3f380030d3601e403e8081096a25344aa802312ed027e41b877300f601fc311828705ca234a044c98900d3000c040807f1ace446a008c08100fe01a441b90c5002101be33192e680d3000c34f86851249005688d8003800601ba008d291125d000e008800310f90046008887700d2005407140698422038a00ac67d05ce01ec03f81610eee1e941d1877521120c6c0b580ca802301a400a88b1000622bc040807b00fe05843b887f3013d000e00888a111561b64044800300fa020403f8131102a1fb409d812502aa14e407d41558006020403f896f1a8214fc37489488263000c040807f02624a4409dc07d010225dc4ad89608263020403f87e5024a4a440018977131214e43f1412591561b64086c62d24e10226034808100fe02243f5880b013f4a4445f4089800601a445c807d0102256c45b401180d2022445f80690006004445c40898a7a000c03e808100de05cc39e87450fca253447f867d0d86185c4bb406f802a2212008c0811a2d003629f8d12800722ac0348375013e04340378003117e25544c2853f10d63ae2001c069010201fc30b92910c6e205c40a880b218a1d143e7881d1126000c5ac88ac8007185c008800d000601f4040807b00fe14fc23a92af1a8205d425983ff01120492037c2090262185c25a806f116904c625a895480df020403f81730e821d14405806e821b027c1ba8015125e248400a861b1156020431b84b512521b6495a89250a0a24b434585810b1e203a04fc375115601a400a808100fe18bc75c809f125222c4497853d0c2e4a4440592af11e9027e2638131013e22ac1ba862f1d720c3c0ad8b8922dd027e09888ab0dd20dd43178eb9002a01e4040807f0276027c0868ffd0a520d94746882f1f2a055431c88a6827710045694131915601a41ba862f1d7214ac09d8197026222fc4c281c502e61cf43a1901b0f4e1cd43674197a10a14ac22a8079032d04ee842852b08aa01e409d81978cfe1a244538155813e3fbc864413b8a5622ac1ba862f1d7204c44c2854912c104c622a808100fe36e41bf8ffd013f027c317946081f7185c32d406980d222aa065c07b00fe03ea034c015019601a207dc62310e101a603483a0815b01ec03f8161125d01be30986590d8501a60aa806f01f604c4056855d00d102b609880d308be0f84a1f406980de055407d837d026201a403e807b00fe02b47128e2f214a063c138842f221e38c4102813b072e1b34713413ba73e4f0475740ad81f61df4037815f015a003403d807f032e0d949bf8e571c9e178c09d86b31c6e38742b78e54832f1fd40a9806f01f60df43be8069287e44ac04e8059032d04c6034848281f703ec0378155010201ec2ad86691ce903ee0aa806f06fa06d40c680fb026106d69e0845a82ab01bc0ab837d031a49ec0d7885280df055405081b512ce01bc2a7895c836b020425a89491a2e25520aac1b5039a026c050807902aa0fbc08684cd273e075425a892083ab020403f84b512aa244c34683811b7107360da809b0142020403f892924723a041f789850a4a18dc948939f1016245442e8eb0836b055c0da406f80fa253c4c2806f12cd06d6050807d036a253c4c289670c6e14dc303895c836b028407dc4b501f504c6040807f12522614948880b10ba531c48a81570d2e0c1c22e40fb8102255468b81571291032e03e808100fe032c1be8eb902620a640da8eef0a0a03ea0dac37d1d720a6436c903f00fa01fc7f481cd29aa2b2c0da817903a9073636c903f1fd20df475c829900fa01fc0e685291a1e0756776807f00fa3bac216888a839b0df475c81b503aa0d2c95e41b58db2161a098c6d9207e06d447d8157026237fa0dac5050db2160403d808103ba0ce41be8eb9052a39041488e5d04f2159c0af81b506ca39ac0f381cd1c76076444f86511ced079e040807b04ba34fa0eec37d03ba06340ec827104621efa0eec6d9207e055c098d4d50f7d032e00a80ca81f705e46a840cb819620cc1bb8eb8819714141bb8eb910d63ae436c807b00fe07740f391cb01d603ec45380cb124225540b092930261032e03f8537127625644bb84170d1e18d406541e783ce24b44af807d010201ec03f816101f61dc44b787e512b5079e36c807d010201ec03f85a111223c243b890710fca079c4a2895b1291079e03d807f11221dd43ff85371276144c46741dd83ce23ac78488e520e207720f3d1cb11ca03ec0eec53711d100560ee8015026b1414018401583ba35e44c880151186077436e86c9121621ac29f89572052472c4798135131900564c8801506fe020403f838d12321a346dc413580f601fc95392931121005648581dd00fe)) (q (ReplayFast.packedGroup 6 0x7bc118cb9319de33f2117c9ed03e607bc1158b3920de2bc2115c22b0dba1ba4066822b25aa07cc0f782db052a4e52115c209158207cc42280cd03de446c41c826d197e18bc1bc883d25aa33dc13386831b3e08a667a804519e5089e10a886282832ce40a08bf2841307cc0f7911b106e21141048faf00be185c66e420983e607bc88d883520362ae46418ac4840b146451e41f383da03320f7c1f3040a03341c68d030c2e0c1c7008267108a18dc2d582d30cba33fc85381ee840b1dac8de8acc83e72e545fb81f30ed62c94108820514aa180c191863919fe05ec08d87c2840b32b406641f3964a2e5442280cd123632b452a41ef959a2d048c040cd83de01e410281f3019a1a04113848502fa101c8538fbf0cc6046c26c84f72682185c1048ca31879089e16d820d224a18845ed86f7184508160f980cd040a20a40768a86840b05f4853811b1502328c32141f3819a07cc10280ed041329fc090805f17cd08163408a89186e2d2c311908a83e7007c06681f3029e12cc61141f3819a03b40a784b317b503360668a3c83df00c428280691475079e18e801883bb10e400f41d590c614643d09130839b18e4a5e41c789ae4b4a0dad4210241000e33e859d000501de30180768337204442d91e50841065e58789b4831f1a6c022860282eb188411941738d361f72098c4af1575044680d8c82809301242d3409589be2e6c04a40ed86061a1c37b820d008e39bc22040cb81da123c06540919afa3a0ca19835f086e26d2035d15d126101162cb8699060e19dc0228edd02d6198a022c6990222165c55393550d320c1c33b84cb0d360d6c0488131008a01ac871416d8742142a022c69b008a0242088c1111d9505ae10f830882230c1c1c683730221059e311820d046605740b0ca5f20de43ba097c62b1741000e001812e82ab000c239413f8006126a09dc0030aa9049600190d481fb000c38b40cb80061c62059c4a900d9024634c8597060e0d22022c6991d960c1c2f0860505ee04ec02280b30121011630280450baa2a9a059c6991d96043a048d3550121011630281250d323b2c55b82f701961a6476585e11f3608bc30280b306fe03f40228bc7073a1e8c21a876104c503f62f08f9b0492236c2168eb31f3102ce302830725ce1a642cb8a5b0bc209241838605077602cc3e58085204e1b24048823d1e62515480c84b308161192065c2f7156e032c17b8ab7007a03f42d9833c81fb0bdc3058ae881973e842ed8fa30c6e2e9a048cb6d00d610c2022cab705ee011410882490bc23cc41158430808b2adc17b8091008a17043018fa0808b00141838a550d32488402283448123188c0028ab7007a0bdc183831d160608447988fa10b66180c2e08699068a024415e865303e21d64879826f0c6e032c7d140919e62349c8168f85228a450c1ae83651cb2106c7788167153901163118d2706fe0c741ce8ed90f421e943b987850dea07cc0228211047e1d648798091050e3e14045836506ba3bc40b38a6b031e45240c640918c460af407e826e808b0e743d087850ee6188c18e900f05160c6c329816f008a1d6438484b30972024209dc131024b2f5c5b886230d323b2c4da82f7044e084479881250bf2316c46582471f460dfc16c886882631a6476581310d323b2c4da82270d323b2c88d8317107a21043b187a902760dfc8888c5882771a64434822f12822dba098cbb9166a0b9c18b89ec824b0bdc1138fa081f71a645e68ea50bd903962048f3681af478c069813c819717646c540bd84321b146a440ad940e071451d409f99f233b463e40899dca2c8a040d4d729962d6a03fc04729422aac55340238c460714011407da6ee04fc9bb86d714a501ee674902f1a0d01e60038a4b00d312dc00f4007800e01e2006c4b3003d001e0348007142213040064069800e2844006806900362942034c6dd207d00360038a110dba1ba452b800714220dcc4528a51001a038c4ec8a7906361e2440080d6801b295c08d888914a2163c30c8a39000e284436e86e914f216943fd901b23121a2c25e8e0b0d9e1d6c521400781c601a45288079000e2764089801b1355001e0348a5114ae001c521800d0a7202644d5400d80d200345284069800e290c071806900f23ef44d5853914ae185c0f790570cc20c04332867d104e202c3fc8859181a22cc9654079945a12cc510406993b2295c0038a431472462483f84bc801b038c28c89c4800f462452b800714a228e4345800d1022216c61a875b0d9d003652880e30ffe39a44e24007a6b6001c51c868b14ae46243f889ff121a3ffa003c39900d2001c75b8069000e18b41ba86cb098e101c7608889270a15e403a927a800f01a41ba89ab01ca038c1cc867d145a003429f8a5720361fcc36194c70f5227fc183851b14aa1a64003835b22220dfc0e3406980f2201c4ec82e700d20e741c089ff060e131c9738a39003e295488f8a5680f3276417380e313560394034839d070227fc183837f07ba19f43b987f90a7e05b42638a2d02c24b9c51c840704ce295435482a314fa007c9519399082e01d473940698f4a1bd48c4830a80473ebc27c40159c9642b2008c6c908fa17d2001c015106e022400180110732006403c80691312446c41b87730f0a0c1c01180ad11da27b47df89610cc64b9c05e893f0c8a229a011c023114e) (q (ReplayFast.packedGroup 6 0x18c03389ce80c701a46794041808209e404f4041804628f402085f90c460b9c0018063147e084431c81cd07da05ec40e81bf02361dcc1bb85a88083008c1cc804880470104011800302be446c41e88410ec61ea403980811f7a011c1068681015a31ec4b98cc5164618841749415096a0b248888e6104ca0664161863d02a902b630b80730102008c001804106fa006488d8835203620dc862831d0d020c5c47792cb015a073c183851b008a2c82056c2b9034e249c044c38b078e032a040c0410046020463b8cfd039e2c7a040c0230d02020488d8837218a0224056828517b502b604089ec8113008c340808100e6446c41b90c50ffa000c0a689ec8103008c88d88370cf208a401186c10102022467e40818082008c00c911b1072000c039837d0d0202043608317039e0bb458f80730006008c18b82dd0d02446c41a901b25960dfc47788f7034e123c13c8837218a368c10782850842251c223408198ee31ec31b8307033501ce020803d00e6008c0568081062d02b601180410032446c42087a9106e1dcc0018c7b17264b248078377060e4b82040c041010101ce0118073000501060118041015a03345708cef15e1033601180410006033459140ad804601043408003003e02b406689ed042a3d441f983f9287e3312066d11b106e1ff4a2b809901e902b688d88370ffa16844719457046207aa039c20d00fd01060208073000602b41d0802307e2000a056c0410046446c41b878500e6000c1bd809f0dba076c80b83af0c562c8c5c980471aa6059c61e409f8742000a039c62d0006405c033c0031f7a017e006838f197d0106011800306f6010436e81db075e33f2020c003074233cc01186810d3e20d480d80230d02000c67e84b5062e4b2c66082dd06fe23da011c023001a331a011c02319fe101c001802319fe25fc189802319fe18ac2de820d1a0618dc0018fbd172a188c1d0901718fa39f417389510615008e00180230142006a011c0230d8a408c681402380063c2461d8cfe8007000c30b8a40800703340718a070006008c00380410cfa067428280668083010451e80030046001c4d0853f0a0a03645124041819a281c0118003000e168436c89a101c606741028113231e14fc3748a248047008c01fd11b106e1a6c0718227028d008e07189a10d0228f4011803f090a101c0be8fbf0cc6046c76084f70d4620dc84e90c51482199431b860c807f0b6c1068a250a7e05d2011c0cd140e273c31182e701da27dc02280ff147d00268a785808007008c02f807300062c7409080cd18ea00246798efd197900260668c75024200248d78d53041a2e340c48cf7007e33d2004c0cd18ea1e143d08efd2221000e4d0853d00e6017c01180cd013e19f40018afd0a32010463b8b5b015a31e40048c7b0dd6201a056c0cd0312083463591af18f604443c140038a7a4df4001879f2036193c758409f819a2efc5788bf10a1d01ce4d08023019a2ebc6058643186e2bdc33e8f0f0f421bac61e405f819a21144d080230032340c61f8c7d19f22b3430b81c521e1008e4d080cd00be008c039867d013e31f454c8b5b015a0dfc63d867d019a185c31b90ab0d1631aa056c307019a380406d8c7b04ce045463b409f80be008c18380cd013e2e3408b8cf3023a380467b82670842205c05685cf1639047604f811719e601cc1bf8cf70c3e259433e8637023a07bc883865705a242ac42c81c303820b8434586d5092a04ea08ec63719ae1a2c7ff82e90d7d045e02f8023013e2e344b48cf900e619f418380db06fe33dc30b8637022e33d4037c16b00dd045e3448d210d7e42aa04fc0730cfa017c01180cd060e14f40e2814103ca07cc1bf838507064f4c700814504ce036c4bc8d030c2e18dc375933f02e2027c42c865d0b26165408f811d05da153409240db860e380413993d31d4618b476e83750d2e036c1a381631a924b9c6a28117201107ce0e2839f1d121e7c30b901b27bd07960e2853d03ca0e8c3d086eb172507960668080828314f40a08b8f0a322b820a0c1c50a7a19f418381410c3e1f8c88387f306fe380413384211481050629e867d19fa1bac3d08f0f163d01ce0668bbf0242071454089ed0c2e18dc03987f90f4250545784073824203342ad94351a4634ac82681e50c91008e011807317ed008e31180cd0cfa008c0a08a9922a6142c29e811319e618ac2038d4519ea073417186be804731f40118cf88283188c33e87f90f42033405683dd140d017e88d8839106e033434d86790dbe017c0f98209028208ac54c869d02262852115ccdf0dce2e3a104c0cd0d36446c41b86df00be19e4104822999be1bac67e42098dd2142a0f9ca7f158633bc23d86e914e1017e066869b0dbe043402f41ef8dd633da02fc1ef171a29c402f8b8083df446c42087a9019a07bc54b8ac11da61c0a0f7c1ef223620dc33c86231f5d07be2d0911b107a1bd463a8623039a08a2066c0cd03e607bc88d8837106a431480d8209045608bc5c68623060e0dcc1218f4719ed08be11782350dba08ac06681f303de446c41a901b106e4314183837325aa32b46bc91cb04ce1854210851b19f508be117822b019a07cc0f7911b106e1e1416d820d062a0c041b992d5036707ec5b681b2846b08d411581f303de446c41c884517262b140588cc4846b053c117822b03e6) (ReplayFast.packedGroup 6 0x1c400b403d8046002c000830725aa0dcc897838d061a5314751834d0cd606cc5534019a23620d480d800702623aac4778ad0802f0c1c88d8835203620dc86280b509e628d40738cbb096a3392005c69b000e000436f810d0016005c8ee400b800e35cc00b800b02d9005e00c80ed000100466fa801e800f1a040038011007e00f48ee8017224900f6000803d01da006201fc007000203d4000803d0032063c9d9819d002200f411181f905ee252c56c889a807b00f43608011000e446c41b87850ee600040ce8047007e0b9483782111a620a2c18d808b02de04bc55a403f8002001c008803d007e29dc29f814f16f900fe0ce8001002207dc01f89d4808f27b40fb906f167e00fe0228022807b133c6b9401782c22dd2008c0010c5a4e54000819d000e004400f8047041a006476e911b106e1e14340806513da0c6c08d8017224a43bc951870d0095005e3108a2a800f00040ce803f00a618b41be80071f16007c003801902be159c0308065002e00f2032c1cf03ee12cc0378c64807b011c106803d0966319a01ed11b10821ea441e87630d020ba4a0a86f30706398413284910c9600f2030c0470442087c106911b106e1e1404a813680a700fc88d883520361a040ce801f00a601840e78317259612cc17a8b5680c3007c2598b7c80a7007c83784b3145500fe0678000807b01840aa400b8002131c005929b004600f403b80e101e900f6203869b1686004601190a701d9002e000869b0016004401190a7008a0d6c5238603015900460008047001618b49ac869b004601143018be315b61c345a1400b8002011c9d9819d0d36008c4a5914304461a6496a81f90c060bdc1ad889a800300040ce803f13a641bc5274001807e293c1ba80530ace446c41a901b0d0209e401e819d0d3623bc18b86170c6e4b2c0e782eb05be123c0d3801100020e2c18e81e70dba09fa000d11b107a1d8c41b803f0f2a1e6c3cb87530fae03f425d806500c2000400588bb1f2601ea008d11b106a406c47786812596069c247803f0966004418e838b0f2e03f449591bd12a5014e88d8835203600f401f80530c2e320c3bd8abc80f708741304053807a00fc0ce80f90c2e2b241bc8011223620d480d819d062e00fc0fb8d0505ba20dc86286790d3214542248003199218bc86884c704ce059201ec19d007e00f41cc8681223620d480d8011063a05748978f45028a000c029819f130223bc18b92cb0aa20b7c0444053807e01ea01ec69b007a0674029803f13da073c5e1405381fe006488d88370f0a014c053875f02a644ec85240538d3603fc31793b50dbe006489f92d30afe0d6c04e919f00a5029e317811b221e0c6c10680a704e644aa07fc19d223620e401f867901fe044400181cf12663342088c68100320ba448686f281ff00fc0068c6281f300fc68381cf18fd03d634d84c505b503b6315869b080e007c022847f0c060d6c7e440db8c062f8a067c02300ef1a6c03b409582360252066d2a30005032e2958002816f49ec00140b187f2007a02dc05b23e9001e853815d002204d400340af82a20ac404e875f225502b66f0801e814f0dd49fd902a813f18b41ba8307043e09cc9c192d504890256331862d012a4ed2037cedd060e01ba04ccfc71f86145c77a40978402007a040c3e5283101de022807680bf0cac3a8404b84422b6c0958b9a8047006402580110d360d5c011805f00e616d46bc4073a1c6007a02fc0190b6235e2011c04b012e020434d835700be004400f8073004616cc2838e1e812f1a6c1ab80190102017c0258011003e298410f90a700e616cc3018d8b012e026433a850709b902662ee8a9520c1025e10f81cb239e198c8304073803e375421f80728103017c02580110d36006444480d9070e2064853850680e7012c10681b51f521a0458983b52249019e28387f7285d017e02580110d36007c00c805f214e005c1ab85071c3e16cc7ef405f81c6017c0258019041a1a6c716811b06aa141c1bd81db213e2f5417f90e7014d017e008862b0032405c89a404b8022011c38a89fd0b7d008e33c801f09fe0f444e88a270d023a54058401180320ef400f8db300be133c03383bd0d4620dc00186790a2a2694071802300ce017c1de86a3106e20e40398d470236000c33c8bf5145229d428a801f06f6025c3c08d4702360dec0ed818b028a000c1cc812d002213ec0258d5480e71b741de867920da1fe4546837b03b60ebc6244067877a038c0338f1d00e6351c4fd4073898e046c26d869b00ce141a008d01703b60042033c3bd003e36cc01180e30ed2131c80183730dba1a0434d80670236136c951932124fe150c8d6885506fe51e2033c3bd1a8e42747b98b4f1892199427a404b9f52351c02580f90246432c3948749181240bc05740238046017e1de869b1e3a181428381728047008c8de81db0dba0de4071911b106e1e1403383af02360ef402f8c4880cf46f40ed86dd06f206448f380b680bf03d406740238dba038c37483bd05b6083437b8c491db63edc119401b8d2e1ae2001c01b140e000c011846100bd008e09a80228007008c018850500461b6c001877d1449018e21390af1f95006e00d80e2808308540ea401b80c6008c00180410b42006c22840639482000c0068a251f7a026451e40418082273c0118a3d00c638cc00140638082)))) (q (q (ReplayFast.packedGroup 6 0x73e26a80c6806b00d470c40f7a4760e1c0444015802a03da0e6c09709b2129433a84a6821b18ac2ff400380060432025c0032971000602580008223044400040fd800603f200dc01b0001012602480008393000c4d340bd817a00020e2c0030555070e0018bb480af000c02b41c180062972075c0eb000103ce00180f2821f000c08741bf800607f2063c0010006031a0ddc003150906d600191a48367000c54741af921e00020d4c003153d069e00188d4833f000c7c5419b800634e20ccc0031e2106560019186831f000c3c3418d80063dea0c5ce11000106263df8000830b000c24b417f800643820bec003218d05ee840800082eb000c68e41739aa20002012c003004905c6001851082df000c9e0416d800615620b5c00328bd059e001935682c742c40004161a73e00020aec8d10001056e7be800082b34e4c000415783d200020aac6b7000105463588000829f1b64000414d8d5a00020a5c6ab000105263538000828f1a5c00041458d2a00020a0c00305f904ee00181de826f000c0f1413580062822099c5f9000104c600182f6825f000c57f412d8d6a0002095c6b90001049635d800082471abc000411f8d66000208ec00306a1045e2a38ce0820b151c58d410380062812070c6c9090d037600180e081b711f40bf40cf8006000434a82a5007a134c09940cd806e032e7f782731c01029e6ec807a8117000c1a88ad9070e135c20381a51d66011202ec505000100e6001801900c200e4033800f019e12843cc80da809f000c83c81af247500d603c83b080631a243458a348007000400183790db640a402e40038002013c01a803100061ad4356834f026a067403ec4d100fa47348f191fb00f6032406a80b3019a4ee4545407d8002022c03e404f8002013c1bc8031006a000c35a86ad069e134436d902919aa4ad402d8213000200c4001834f009e0de436d86b5006a42bc81492b50d5a016c15184d119aa3bcc26b80cb076e0a8404a819d0b6e037416781690c6e029a027c001006200d4001916302060dcc85786b50d5a134408b83a7009e10142068d590209045e00080350006458c081834f03ea000400180310d6a084a066cb6d20aa35da03ec225009f010c04f4003800200d402780030b8e458a027c07d000100d60008117019a013c00180310d6a032c09a827b01464734214842701a600d46f78098822f0004018804f0006032c11d84270d6a028a027c0cb003e473402784a500f6034c08b809b016a137a08cc09b00f5045e00081350196034c00c8e1704f6026c8e680b3022d007e08c8de7003e37b2065c0cb0001026e04d802318e5046601180771fe5045e08b8de5003e37aa08bc02300ee3fc2009c01304f602cc10d4115884e028a086c37506ee07f2085c0010d2a17e410c901d1a1102ce2a780b281cf01dc76b40e182ee078a059c5471461024e000803105ee0674000803103c6080a007c0d12121000e09a82f100621ad400180a3239a1784556800f026a1b6c240809309be34343be90668007003c05980310d6a04d426880cb03c2419c8d981a9009e043400140cb826a1b6c04ec77d05e1017609a82f0801f00c435a86db00ba135c007837b01cd003e018805d016617e435a8135001e1b241bc8185007e2134178400f806202cc35a81350db64b34007902905e1017605980310d6a1b6c05191cd01c20de481483c300ba134c04e9061021608ec1b191f90195042e1bc83630319017601886db0d6a02cc070837900ba039e04e819080bb1b6c01886b50d2a02cc05185e10ba603841bc8ebf09be013c966809d0cea032414e829100ba082a070c00f24d5032e04c80e6816717e401886b50db602ec06080bf018602cc26b80a3239a013c1bd903b01c2042c04e84810c6102ce01886db026a1ad40598373018602fc06080bb078203841e140b3818600c435a81350d2a1cbc05980a3239a129c21183e901960d8c04c40b38db60dcc01886b503da2ac409a8695018617e426891e3022602cc1b186770b3e03dc0e482f3007d044e77484248167030c8f184d10176044c05b806701663c5c339859f0232231a089c0c323c602fc91e810d821a0f843b640998132008c3f44111998601e46c3410d8fd201dc7e88ef70a2e3f3207fc54f146903f60f1822c81cf039c03340f980c2000a07ac1a91bdd03c60388d9481db1004454841281cf52b400140e183a6075a06dc2991d59033e1bb836f06da06ec96c40b5821237ba053c63915a1027e6d080771e9902761e486cb01e20a84007409b9bf237c46bd40959e4201dc6c7408b8d2a4f9c73885970be6065436290b10ced022600c84da809304d4024407f835e48f203dc0190195007e216801e80f310cc00f4077886a007a038c43f003d01be20b801e800714b400140678a62000a032c159000501860ab800280a705ac04f404b9e2a1ad478f40479c06007a022c14b003d00fe112801f0086052201ed05501ed00e693e8002804710ec00f4001800201e200cc4c70005005e04d8190801734f412882d71d51001e0f891668003000401180450002005c03f800b06f6008c003869b25aa44bc5cc83a103f6054c331836b00cd005e011800b00021a6c00b92d5225e056c07a9359276607ec8a180390c5a036a00bc0030046002c00380010d36006429c92d506e62e6401e82730cc6) (q (ReplayFast.packedGroup 6 0x7e0028013008a052c0d240158026005200dc54f03a500562ff8044802700140a28013025a04cc00a801f190e016c01181a5010206b43c9811d0656056c483801a804700140098133002a007c77c8c87025a136c0118e8a803f0014009812d09b2025c264801e804f04c4087804301e2062a00fc0050026054409691f9084616040b74015800a004c0a8812d002e005401390bd003e00a40bb8127025200ac06f8096805700140a886cb025a2e940a2847709aa22f403380ed20be015c062923b031100a6002801302a2007c365812d028a04dc0c4804f039a023400c847700cd007e0028013025a054400a8027002e04cc85e822502621b24070884d09aa370400dc03503390056002801302a21ba2009c01300920e8409b4013800a012409b837d02de070c0a2811d02ce004c06e93d50c920cb43c985ee80270014014811f009204dc0b7811d060e05ac030801b038619240a9803f06fa07043658167002a051401580c7019e066c25383e50aee0a9c01d83650026007c0198104807f0604079816a806f357c03b8eb48057031c26f401f803e40347f6802b1bf100ce2a7801f201a0dc47f6802b9f6a40040d1813e802b0014014811d009205bc0e1802b0b2e047c07d864923c6108c5a485bb09920052015c049026d00a6002811d028a05540a7816f026e00a40a281550d8e1b140cf8ba90066136c01584d88067051433a84a701f500a6014801680633ecc0388dc68053051c0aa814f026e05f40b7802911062e940604029828e05540a7816f0f3204dc0be8ba90d8e00a406e80b70056011c8e6809a805700140a390fd23c6017a014c4e109b653240bc80c6804f138426d8409018e036c943402380aa031a00fc0e71ae1006e0b7807e802f0474002400b800a025c096801e800b002c0d782f1000a005c099802302461ba40144017802e04dc0058005028e008c00d8f1900e60634268802b007a3d0a00dcee305e1005e00b80050062006c00581470066034c09c81b1037202dc01b80270bee473406b8098806f008c00581470676129c05680a309a21092019c033006e17542f280ac806f002c0a389308067002c0a38032803700c400b80050046006c0918133005240fc1784029826202aa00dc00b028e0d1c1a1824b003642cc36291cd05e2120c0149083036a02aa018c00b002e051c018802700d60d0a018c0050bb600c2019c027126100c62f480ac802f002c0028033003602b43638017006248940db81a680630cdc2f54017801600cc00d817d0d8e02b40028147004619c433a803107d2092425384d312f605bc00b83a08067001401180330062178426880a280670014019800b028e044c005837703364892019c0050016008c26b80a30bc2174c0b08031911e002a002c0050b4200c42ff80ad0852109c06a81b3006e093c0474031a15e01f2002c069007e00141518033026a00c403c804b05d218b40cb8b2908fe01bc7ea40798016051c7ff837f161100fe0348a30800b29345198a4500de15240ce80051ba63f448e690af1fb203a47e340058016051c13d800f240200641e9803d1b9a4f8c002400d80d204d2005c19d00f201a4090800b001a02f4106813504be27e2006c079007e008c006813103760bc40e3943e801b01e401f80ab05e20df431780a1015d002e01f8079014e00340058004814f01e401f8069014e048457c8b29025e18e40a187550a3a190457140a7807e01e4011877d0016048c87280ad113604040d9842a801b00340cb8069040e332a03ec2f1015a17fc20380a2807f00fc03c807d05e229d421380ad111217fa03ec0230476135c08a403f80f200fc011810b028a0bc403e8225007a18bc26880a880fb0674011860b21ca04c409186e8807f0674011807905e2029c03e81230bc21ba401f40ab844a010c0878f3080fb051409586c500f20bc4053807d0153444c051407d828a04ac36386c51a7a01e401184d100fa0b2c0b240a78b2e04cc770407980ba008a019c639030d008e0558033036601e401191e3022100ce0a28125029e02ac0ab80a701521764019807115d902a608880a7814e2edc0d9807980f229ec01140a7814e055c2ec80791f9d029e0538fdd0e5e003c0658141176d029e05481b3014d02a615180cd146a03bc2a180f7015242dc4c740f7967a03be2a48b28819b0a8c31c8fe08197003c95d40ab83a2008e01181dd00e2372a011cfc50046374203cc07900ee3742053c0a71ba2008c03b8fc50abe3f3a053c1dd00e201e46e5855f1b99014e0698dee806701c46dd4021804200bc0298033006e032c06680a702e602aa029c0ef0bfe03da019c0f701de17fc0b88053004200bc0198ff9019a030c05380bf02c2006491d80ab01b3053c2c040ab8742036405540cd81de03dc01780210bfe04c402981710199044603880791b9903de02280ef81de09240108037005e22a405f803301ee04f479640f781de092401b80c3005e00cc01083f502ba030c88440ef818600dc211811d03410006088807100ee0002060c4230325029e01b80c30846029c0608044814f025c06180bf01de16cc67180a70312076407b40a7812e030c3cc81d3039e029a0e9c1d31bd601e46f941d380e201dc7fd41cf8a9e151c0068cb681df17fc060c09701de030c0608033005e00840a283f5039e22f49dc864902b5) (ReplayFast.packedGroup 5 0x5bc214800b09ae005c07c806102d9005e008805d002605bc214800100fe00560598028802300140084009800a0024008c4d9002a136a004c05d026d00160028019000219b40bd827b001a132c0b1867500164734253805302310016000866d02f60022000c023001a005c00e80110002008400280130016006c745840d02b10016008800b002e00440008025007602fc42b802300420074183802b09aa01641f287ad0009009601180110002030c05f800d0112162491d80248023008c0068063002603ac008802f09c20bc4374916d004d00be017802300c6005c18390610056004c00885d309aa390c02880df05e100be0118063002600b60088009801a0272000c00d00024ed4004802d024e04a4005801d002e0c1c01584d50b5e104c0868080805b0ddc00693b5002e0c1c011802b09c206441f285af08fa411a004c00d00024ed401180130012171c27040098046006a000c017060e00ac00483870002004c0e2813b030a06ac86b40018012046c00e8017005a002c00083f309aa011c071817f031a05842c5828c800b00ac011800d09b2069437480231522005c26c81610b5a07fc0068159000a024a016c023001a0652004c023011200240468031004b02cc0e94009802e00941ca80d1060e00ac0048013035602e41a640098046138400b8307004a0e549e9916d003a034c052931709b6132c044800d005a010c0048023000200d40bf402d802e0e54011800d037a065413d402580460224006813b0b1202cc13d81d2803b005c183802b004602140178087003a00b404180bb018a3b74012939904460fac0e5813b007e0244439403b804602fc06180d92476006426c8015002100c601184db09960224006808d01ea161200fc019239a007c03d40299bf201dc800401f894a4734026401b8026018c00a800a8023003402e8588801b005c027803b003e1114006819d0206053c0718a31008228ca006c057003e003400d801109b1006e02b814f009e1b14a4c801f174a00ec222802908121354454803d0cee016c3c980690036003c397910d028203f417480308037135400d805480d300ec0a791e30ac217ac0d9805f907e03f200dc01f0035016e01d801f0089015e02786c52932007c5d2803b09c2136c0728671008a00ec0148cda80ab013c3629499003e2e9454888a909b200ec01480b70212104c022400d829e0032008c01f00761354008404f829e0bc2025c5471efd00166e08004808f022c00240438666001201fc32d000900ee0a8800480670534002402b82960012014c1490009008e0968004803f047c0024015802a101c00f8183002601140028151288d))) (q (ReplayFast.packedGroup 3 0xc007803300220d048e690af26324804214830f060e026c0698199020e37bc1b3815f0efa137c03a83a104f2392c0098f811f2e182473c8df9058a001a009c0ff0a9e012c08b80b107c50046001800104f60052007c0010089000e0008045000601ec95c8009012a004400584d7005205d44d181c90c7206a4037803702d20bc423c8a128007004400480010006129425480950352072403786392009000e2a18005001e004c03392b9088600440048001012a000c0e4818f0c464e1a007c00f002701942b1400f801a00440028067001e01b422786e9181d004600693b500720e82004c005002600241bb801100ba) (q (ReplayFast.packedGroup 2 0x3b8c00686e91f760adc00388cd02f6478c2b080c9230a3fbc2f5805e801f0004001814502f60bc2005c00d0002000c0a2815509ae002c00780070476473421191f900f6034c05a400f801a000c0038001028a055411d84d702f6002c8e691f90136007a003c0090059000e00180010091000e0028001001a) (ReplayFast.packedGroup 1 0x220014005800f09be000c0a280011dc600343748fbb000e05ec0048095031a038c0df8217013d0046002800b001e137c00181450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36657 : (runProg 6 (evenMask 217) (s36657,get4 s36657 0) p36657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h52 h56 h63 h64 h68 h76 h84 h90 h93 h100 h104 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R Z7830 u52 52),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),(R (R Z5404 u90 90) u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6886,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3997 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4945 u90 90),Z1088,Z1088⟩,⟨(R (R Z1972 u104 104) u110 110),Z5633,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7054,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4285 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5121 u84 84),Z1235,Z1235⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5828 u117 117),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩,⟨⟨Z689,Z4649,Z689,Z689⟩,⟨(R u63 Z1560 63),(R Z5277 u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6782 u68 68),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3550,(R Z7630 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z4847 u12 12) u76 76) u100 100),Z909,Z909⟩,⟨Z1791,(R Z5455 u107 107),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6918,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z293,(R (R Z4023 u12 12) u76 76),Z293,Z293⟩,⟨Z1118,(R (R Z4993 u100 100) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R (R Z5678 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7121,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4427,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R Z5167 u84 84),Z1358,Z1358⟩,⟨(R Z2320 u61 61),Z6073,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3415,(R Z7472 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4743 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5301,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2560,(R (R Z6804 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3615,(R (R Z7695 u28 28) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R (R Z4879 u12 12) u76 76) u117 117),Z942,Z942⟩,⟨(R Z1842 u52 52),Z5488,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 Z2836 63),Z6953,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4114,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z5029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5726,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3191 62),Z7211,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4506 u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1387,(R (R Z5204 u90 90) u117 117),Z1387,Z1387⟩,⟨(R Z2370 u42 42),(R Z6727 u68 68),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3455,(R Z7528 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z761,(R (R (R Z4763 u12 12) u76 76) u84 84),Z761,Z761⟩,⟨Z1654,(R Z5345 u90 90),Z1654,Z1654⟩,⟨Z2613,(R Z6833 u68 68),Z2613,Z2613⟩,⟨Z3651,(R Z7741 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4913 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R Z6994 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4206 u100 100),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u56 Z1191 56),(R Z5065 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5796 u107 107),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3317,(R Z7310 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z653,(R (R Z4607 u107 107) u117 117),Z653,Z653⟩,⟨(R u93 Z1484 93),(R Z5243 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2451 u127 127),(R Z6750 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3510,(R Z7588 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5368 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z6857 u68 68),Z2649,Z2649⟩,⟨Z3729,(R Z7765 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3787,Z7850,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4831 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1756 106),(R (R Z5413 u90 90) u117 117),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2735,Z6890,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1101 u30 30),Z4958,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R Z5643 u117 117),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7068,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4299 u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩,⟨⟨(R Z700 u110 110),(R Z4679 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u63 Z1572 63),(R (R Z5281 u107 107) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6787 u68 68),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3568,(R Z7646 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4853 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5460 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2792 62),Z6925,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z297,(R (R Z4042 u12 12) u76 76),Z297,Z297⟩,⟨Z1124,(R (R Z4998 u100 100) u117 117),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R (R Z5683 u100 100) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3105,(R Z7134 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u106 Z484 106),Z4443,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1365 u28 28),(R Z5173 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R Z6525 u52 52),Z2336,Z2336⟩,⟨Z3424,Z7497,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R (R Z5315 u90 90) u100 100),Z1638,Z1638⟩,⟨Z2585,(R Z6811 u68 68),Z2585,Z2585⟩,⟨Z3619,Z7712,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z4885 u12 12) u76 76) u117 117),Z958,Z958⟩,⟨Z1893,(R Z5495 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4131 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5036,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5732,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3208 126),Z7220,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z621,Z4523,Z621,Z621⟩,⟨Z1391,(R Z5213 u107 107),Z1391,Z1391⟩,⟨(R u63 Z2407 63),(R Z6733 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3470,Z7539,Z3470,Z3470⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4771 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1658,(R (R Z5352 u90 90) u100 100),Z1658,Z1658⟩,⟨Z2633,(R (R Z6839 u28 28) u68 68),Z2633,Z2633⟩,⟨Z3665,(R (R Z7746 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z4917 u84 84) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1929,Z5606,Z1929,Z1929⟩,⟨(R (R u57 Z2948 57) u61 61),Z7002,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4223,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1200 56),(R Z5071 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2202,(R (R Z5803 u107 107) u117 117),Z2202,Z2202⟩,⟨Z3322,Z7325,Z3322,Z3322⟩⟩,⟨⟨Z663,Z4624,Z663,Z663⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5250 u100 100),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u40 Z2456 40),(R Z6756 u68 68),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3519,(R Z7593 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6865 u68 68),Z2658,Z2658⟩,⟨Z3737,Z7776,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R (R Z4836 u12 12) u76 76),Z875,Z875⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R Z2743 u61 61),Z6894,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z269,(R (R Z4006 u12 12) u76 76),Z269,Z269⟩,⟨Z1106,(R Z4979 u100 100),Z1106,Z1106⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5656 u100 100),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3033 57),Z7082,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4323 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R Z5142 u84 84),Z1296,Z1296⟩,⟨Z2300,(R Z5858 u117 117),Z2300,Z2300⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩,⟨⟨(R Z704 u110 110),(R Z4715 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1582 93),Z5287,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2518 57),(R Z6793 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7660,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z919,(R (R (R Z4869 u12 12) u76 76) u107 107),Z919,Z919⟩,⟨Z1822,(R Z5475 u107 107),Z1822,Z1822⟩,⟨(R (R Z2821 u117 117) u120 120),Z6931,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4071,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨(R u40 Z2041 40),(R (R Z5698 u100 100) u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3115,Z7152,Z3115,Z3115⟩⟩,⟨⟨(R Z514 u12 12),Z4462,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,(R Z5193 u90 90),Z1374,Z1374⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6716 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,(R Z7512 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,(R Z5320 u90 90),Z1643,Z1643⟩,⟨Z2599,(R Z6818 u68 68),Z2599,Z2599⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R Z4892 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,(R (R Z5589 u100 100) u107 107),Z1898,Z1898⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6975,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4172 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5047 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2164 106),(R Z5739 u117 117),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7265,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4528,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5218 u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2417 63),(R (R Z6738 u28 28) u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3489,Z7561,Z3489,Z3489⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4777 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1668 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2640,(R (R Z6844 u28 28) u68 68),Z2640,Z2640⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3974 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1051 93),Z4929,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u40 Z1937 40),(R (R Z5621 u107 107) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2961 121),(R Z7020 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4246,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5080 u84 84) u90 90),Z1210,Z1210⟩,⟨Z2209,(R (R Z5812 u107 107) u117 117),Z2209,Z2209⟩,⟨Z3328,(R Z7343 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z675 u30 30),Z4628,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5256 u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u40 Z2463 40),(R (R Z6762 u52 52) u68 68),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3527,Z7598,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4800 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5390 u90 90),Z1706,Z1706⟩,⟨Z2662,(R (R Z6872 u52 52) u68 68),Z2662,Z2662⟩,⟨Z3754,Z7800,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R (R (R Z4842 u12 12) u76 76) u100 100),Z884,Z884⟩,⟨Z1779,(R Z5447 u100 100),Z1779,Z1779⟩,⟨(R u62 Z2777 62),(R Z6899 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z289,(R (R Z4017 u12 12) u76 76),Z289,Z289⟩,⟨Z1112,Z4984,Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7096,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,Z4363,Z436,Z436⟩,⟨(R Z1312 u28 28),(R (R Z5157 u84 84) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2313,(R Z6001 u68 68),Z2313,Z2313⟩,⟨Z3388,(R (R Z7451 u28 28) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4738 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z6798 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7689 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (R Z4874 u12 12) u76 76) u107 107),Z926,Z926⟩,⟨(R u40 Z1829 40),Z5482,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6939,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4091,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5021 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5719 u107 107),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R Z3119 u122 122),Z7195,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z531,(R (R Z4480 u100 100) u107 107),Z531,Z531⟩,⟨Z1379,(R Z5200 u90 90),Z1379,Z1379⟩,⟨(R u62 Z2358 62),(R Z6722 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,(R Z7523 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,(R (R Z5340 u90 90) u100 100),Z1650,Z1650⟩,⟨(R Z2608 u122 122),(R (R Z6827 u52 52) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3644,(R Z7732 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z4904 u84 84),Z973,Z973⟩,⟨(R Z1920 u117 117),(R (R Z5594 u100 100) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2935 57),(R Z6982 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z334,(R Z4183 u84 84),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5060 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5790 u107 107),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),Z7293,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4591 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5238 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2431,(R Z6742 u68 68),Z2431,Z2431⟩,⟨Z3500,(R Z7578 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z799,(R (R Z4782 u12 12) u76 76),Z799,Z799⟩,⟨(R u1 Z1675 1),(R (R Z5364 u90 90) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,(R Z6849 u68 68),Z2645,Z2645⟩,⟨Z3703,(R Z7756 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z3980 u12 12) u76 76) u84 84),Z194,Z194⟩,⟨Z1076,(R (R Z4940 u90 90) u100 100),Z1076,Z1076⟩,⟨Z1957,Z5627,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7034 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4267 u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5095 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2247,Z5821,Z2247,Z2247⟩,⟨Z3341,Z7370,Z3341,Z3341⟩⟩,⟨⟨Z680,Z4641,Z680,Z680⟩,⟨(R u126 Z1541 126),Z5262,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2486,(R Z6776 u68 68),Z2486,Z2486⟩,⟨Z3534,Z7614,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4806 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R Z5397 u90 90),Z1724,Z1724⟩,⟨Z2694,(R (R Z6881 u52 52) u68 68),Z2694,Z2694⟩,⟨Z3763,(R Z7815 u52 52),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z7831,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4827 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5406 u90 90),Z1744,Z1744⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6887,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3998 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4946 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5634 u117 117),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z3020 57),Z7055,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4287 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),(R Z5125 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u12 12),(R Z5833 u117 117),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩,⟨⟨Z690,(R Z4658 u117 117),Z690,Z690⟩,⟨(R u63 Z1562 63),(R Z5278 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6783 u28 28) u68 68),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3563,(R Z7632 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4850 u12 12) u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5456,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6919,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z294,(R (R Z4026 u12 12) u76 76),Z294,Z294⟩,⟨Z1119,(R Z4994 u100 100),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z5680 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7128 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4434 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1361,(R (R Z5168 u84 84) u117 117),Z1361,Z1361⟩,⟨(R Z2321 u61 61),Z6337,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,(R Z7488 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4744 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5303 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),(R Z6807 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3616,(R Z7696 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R Z4881 u12 12) u76 76),Z943,Z943⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6955,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4115,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5727,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7213 u52 52),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4518 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R Z5206 u90 90),Z1388,Z1388⟩,⟨Z2401,(R (R Z6729 u52 52) u68 68),Z2401,Z2401⟩,⟨Z3456,(R (R Z7529 u28 28) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z772,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z772,Z772⟩,⟨Z1655,(R Z5346 u90 90),Z1655,Z1655⟩,⟨Z2625,(R Z6835 u68 68),Z2625,Z2625⟩,⟨Z3658,(R Z7742 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3895 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4914 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u40 Z1925 40),Z5602,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4209,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R Z5066 u84 84),Z1193,Z1193⟩,⟨Z2194,(R Z5797 u107 107),Z2194,Z2194⟩,⟨Z3318,Z7313,Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4614 u107 107),Z654,Z654⟩,⟨(R u93 Z1485 93),Z5245,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6751 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,(R Z7589 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,(R Z6859 u68 68),Z2651,Z2651⟩,⟨Z3732,(R Z7767 u28 28),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R Z7851 u52 52),(R u1 Z10 1)⟩,⟨Z859,(R (R Z4832 u12 12) u76 76),Z859,Z859⟩,⟨Z1757,Z5435,Z1757,Z1757⟩,⟨Z2738,(R Z6891 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z247,(R (R (R Z4003 u12 12) u76 76) u100 100),Z247,Z247⟩,⟨(R Z1102 u30 30),Z4959,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5648 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7069,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R (R Z5136 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2296,(R Z5843 u117 117),Z2296,Z2296⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z701 u110 110),Z4686,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1574 u29 29),(R Z5283 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2507,(R Z6789 u68 68),Z2507,Z2507⟩,⟨Z3570,(R Z7648 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1817 u107 107),Z5462,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z6926,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,(R (R Z4043 u12 12) u76 76),Z298,Z298⟩,⟨Z1125,(R Z5003 u107 107),Z1125,Z1125⟩,⟨(R Z2024 u104 104),(R Z5685 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3106,(R Z7136 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4445,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1369,(R (R Z5174 u84 84) u117 117),Z1369,Z1369⟩,⟨(R (R Z2342 u110 110) u125 125),Z6705,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,(R Z7499 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4749 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,(R Z5316 u90 90),Z1640,Z1640⟩,⟨(R Z2586 u52 52),(R Z6814 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R (R Z4887 u12 12) u76 76),Z961,Z961⟩,⟨Z1894,Z5497,Z1894,Z1894⟩,⟨(R (R Z2876 u120 120) u127 127),Z6964,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4145 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5038 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5733,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7241,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z623 u29 29),Z4524,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1392,Z5214,Z1392,Z1392⟩,⟨Z2408,(R Z6734 u68 68),Z2408,Z2408⟩,⟨Z3471,Z7548,Z3471,Z3471⟩⟩,⟨⟨(R Z781 u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1659,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R (R Z6840 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3666,(R Z7747 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z4919 u84 84),Z1046,Z1046⟩,⟨Z1933,(R Z5617 u107 107),Z1933,Z1933⟩,⟨(R u121 Z2955 121),Z7003,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4231,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u56 Z1201 56),(R (R Z5075 u84 84) u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2204,(R Z5805 u107 107),Z2204,Z2204⟩,⟨Z3323,Z7335,Z3323,Z3323⟩⟩,⟨⟨Z665,Z4625,Z665,Z665⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5252 u100 100),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2458,(R Z6757 u68 68),Z2458,Z2458⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z811,(R (R (R Z4794 u12 12) u76 76) u90 90),Z811,Z811⟩,⟨(R u65 Z1701 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z6866 u68 68),Z2659,Z2659⟩,⟨Z3738,(R Z7780 u52 52),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R (R Z4838 u12 12) u76 76) u100 100),Z877,Z877⟩,⟨Z1767,(R Z5443 u100 100),Z1767,Z1767⟩,⟨(R Z2744 u61 61),Z6895,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z270,(R (R Z4007 u12 12) u76 76),Z270,Z270⟩,⟨Z1108,Z4980,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5657 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7084,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4327,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5143 u84 84),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2304,(R Z5864 u117 117),Z2304,Z2304⟩,⟨Z3384,(R Z7442 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z705,(R (R (R Z4733 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨(R u93 Z1590 93),(R Z5288 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2524 57),(R Z6794 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3606,Z7667,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R (R (R Z4870 u12 12) u76 76) u107 107),Z921,Z921⟩,⟨(R u40 Z1823 40),(R (R Z5477 u107 107) u117 117),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2825,Z6932,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R Z4075 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z5007,Z1129,Z1129⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5703 u100 100) u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3116,Z7154,Z3116,Z3116⟩⟩,⟨⟨(R Z515 u12 12),(R Z4469 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R Z5195 u90 90),Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z6717 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7515,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5321 u90 90),Z1644,Z1644⟩,⟨Z2602,(R (R Z6819 u28 28) u68 68),Z2602,Z2602⟩,⟨Z3635,(R Z7728 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,(R Z5590 u100 100),Z1899,Z1899⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6976,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4175 u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5052 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2166 106),(R Z5743 u117 117),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7272,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4529,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5220,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 Z2418 63),(R Z6739 u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3491,(R Z7564 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z787,(R (R Z4778 u12 12) u76 76),Z787,Z787⟩,⟨(R u1 Z1669 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2642,(R (R Z6845 u28 28) u68 68),Z2642,Z2642⟩,⟨Z3690,(R (R Z7752 u28 28) u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3976 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1054 93),Z4930,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u40 Z1939 40),(R Z5623 u107 107),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u121 Z2962 121),Z7021,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4247,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R (R Z5081 u84 84) u90 90),Z1222,Z1222⟩,⟨Z2210,Z5817,Z2210,Z2210⟩,⟨Z3333,Z7346,Z3333,Z3333⟩⟩,⟨⟨(R Z676 u30 30),(R Z4633 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5259 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u40 Z2469 40),(R Z6764 u68 68),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3528,Z7605,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R Z5391 u90 90),Z1712,Z1712⟩,⟨Z2663,(R Z6878 u68 68),Z2663,Z2663⟩,⟨Z3756,(R Z7801 u52 52),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R (R (R Z4843 u12 12) u76 76) u100 100),Z887,Z887⟩,⟨Z1787,(R Z5448 u100 100),Z1787,Z1787⟩,⟨(R u62 Z2780 62),Z6900,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z290,(R (R Z4018 u12 12) u76 76),Z290,Z290⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4421 u100 100),Z440,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5158 u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2316 u61 61),(R Z6005 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,Z7454,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5294 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z6799 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3612,(R Z7690 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z938,(R (R Z4876 u12 12) u76 76),Z938,Z938⟩,⟨(R u40 Z1831 40),Z5483,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 Z2832 56),Z6940,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4097,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5022 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2052 40),(R (R Z5721 u107 107) u117 117),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z3120 u122 122),Z7202,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4483 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R Z5201 u90 90),Z1381,Z1381⟩,⟨(R u62 Z2362 62),(R Z6723 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R Z7524 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,(R Z5341 u90 90),Z1651,Z1651⟩,⟨(R Z2610 u122 122),(R (R Z6829 u28 28) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,(R Z7734 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z976,(R (R Z4905 u84 84) u90 90),Z976,Z976⟩,⟨(R Z1921 u117 117),(R Z5596 u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2936 57),Z6985,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4184 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5791 u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z7294,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4594 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5239,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6744 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨Z800,(R (R (R Z4784 u12 12) u76 76) u90 90),Z800,Z800⟩,⟨(R u1 Z1677 1),(R Z5365 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2646,(R Z6852 u68 68),Z2646,Z2646⟩,⟨Z3716,(R (R Z7757 u28 28) u52 52),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3982 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4941 u90 90),Z1077,Z1077⟩,⟨Z1960,(R Z5628 u117 117),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7035,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4270 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),(R Z5116 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2248,Z5823,Z2248,Z2248⟩,⟨Z3351,(R Z7375 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z681,Z4642,Z681,Z681⟩,⟨(R u126 Z1542 126),Z5263,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2487,(R (R Z6777 u52 52) u68 68),Z2487,Z2487⟩,⟨Z3545,Z7615,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4807 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u42 42),(R Z5398 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6883 u52 52) u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3775,Z7827,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7832 u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),(R (R Z5408 u90 90) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6888,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3999 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4954 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u110 110),Z5636,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3021 57),Z7061,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4288 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R (R Z5127 u84 84) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2280 106),Z5838,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩,⟨⟨Z692,(R Z4659 u117 117),Z692,Z692⟩,⟨(R u63 Z1563 63),(R Z5279 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2503 u110 110),(R Z6785 u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3564,(R Z7633 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4851 u12 12) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1814 u100 100),Z5457,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2789 62),Z6920,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z295,(R (R Z4030 u12 12) u76 76),Z295,Z295⟩,⟨Z1121,(R Z4995 u100 100),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z5681 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3102,(R Z7129 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4435 u107 107),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R Z1363 u28 28),(R Z5170 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6409 u28 28),Z2332,Z2332⟩,⟨Z3420,(R Z7491 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4745 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,Z5305,Z1634,Z1634⟩,⟨(R Z2582 u52 52),(R (R Z6808 u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3617,Z7698,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R (R Z4883 u12 12) u76 76),Z954,Z954⟩,⟨Z1879,(R Z5490 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6956,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4123 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5032 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2105 u42 42),(R Z5728 u117 117),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3201 126),Z7216,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,(R Z4519 u107 107),Z599,Z599⟩,⟨Z1389,(R Z5210 u100 100),Z1389,Z1389⟩,⟨Z2402,(R Z6731 u68 68),Z2402,Z2402⟩,⟨Z3458,(R Z7530 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z774,(R (R (R Z4766 u12 12) u76 76) u84 84),Z774,Z774⟩,⟨Z1656,(R (R Z5348 u90 90) u117 117),Z1656,Z1656⟩,⟨Z2629,(R Z6836 u68 68),Z2629,Z2629⟩,⟨Z3661,(R Z7744 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4915 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u40 Z1926 40),Z5603,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u57 Z2946 57),(R Z6998 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4211,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R Z5067 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2196,(R (R Z5798 u107 107) u117 117),Z2196,Z2196⟩,⟨Z3319,Z7316,Z3319,Z3319⟩⟩,⟨⟨Z657,Z4621,Z657,Z657⟩,⟨(R u93 Z1487 93),(R Z5247 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6753 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3515,(R Z7590 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z808,(R (R (R Z4791 u12 12) u76 76) u90 90),Z808,Z808⟩,⟨(R u65 Z1695 65),(R Z5371 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z6860 u68 68),Z2655,Z2655⟩,⟨Z3733,(R (R Z7768 u28 28) u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R Z7852 u52 52),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4833 u12 12) u76 76),Z864,Z864⟩,⟨(R u106 Z1758 106),Z5436,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2740 u61 61),Z6892,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z267,(R (R (R Z4004 u12 12) u76 76) u100 100),Z267,Z267⟩,⟨Z1103,Z4960,Z1103,Z1103⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5654 u100 100) u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7075,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4321 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5140 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2297,Z5845,Z2297,Z2297⟩,⟨Z3378,Z7416,Z3378,Z3378⟩⟩,⟨⟨(R Z702 u110 110),Z4687,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1580 93),Z5285,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2509 57),(R Z6790 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R (R Z7650 u28 28) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4857 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),(R Z5473 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u126 Z2816 126),Z6928,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4051 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,Z5004,Z1126,Z1126⟩,⟨(R u40 Z2031 40),(R (R Z5689 u100 100) u117 117),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3107,Z7138,Z3107,Z3107⟩⟩,⟨⟨Z493,Z4447,Z493,Z493⟩,⟨Z1372,(R Z5178 u84 84),Z1372,Z1372⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6713 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,(R Z7502 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1641,(R (R Z5318 u90 90) u107 107),Z1641,Z1641⟩,⟨Z2589,(R Z6815 u68 68),Z2589,Z2589⟩,⟨Z3627,Z7715,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z4889 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1895,(R Z5504 u117 117),Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6969 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4147 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5734 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3231 63),(R Z7250 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z625 u29 29),Z4526,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨(R u63 Z2409 63),(R Z6735 u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3472,(R Z7550 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z782,(R (R (R Z4775 u12 12) u76 76) u107 107),Z782,Z782⟩,⟨(R u1 Z1663 1),(R (R Z5355 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R (R Z6841 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z7748 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u29 29),(R Z4921 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u40 Z1935 40),(R Z5618 u107 107),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u121 Z2956 121),Z7009,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4239 u117 117),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u56 Z1202 56),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2207,(R (R Z5807 u107 107) u117 117),Z2207,Z2207⟩,⟨Z3326,Z7336,Z3326,Z3326⟩⟩,⟨⟨Z667,Z4626,Z667,Z667⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5253 u100 100),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u40 Z2459 40),(R Z6760 u68 68),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3522,(R (R Z7595 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,(R (R Z6867 u52 52) u68 68),Z2660,Z2660⟩,⟨Z3739,(R Z7794 u52 52),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z879,Z879⟩,⟨Z1770,(R (R Z5445 u100 100) u107 107),Z1770,Z1770⟩,⟨Z2772,Z6897,Z2772,Z2772⟩⟩,⟨⟨Z287,(R (R (R Z4014 u12 12) u76 76) u107 107),Z287,Z287⟩,⟨Z1109,(R Z4982 u107 107),Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z7088,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5144 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2306,(R Z5953 u68 68),Z2306,Z2306⟩,⟨Z3385,(R Z7446 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4734 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1591 93),Z5290,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2525 57),(R Z6795 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3609,Z7677,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R (R Z4871 u12 12) u76 76) u107 107),Z922,Z922⟩,⟨(R u40 Z1825 40),(R Z5479 u107 107),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u56 Z2826 56),Z6933,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4079,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5008 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5717 u107 107),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3117,(R Z7156 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4477 u100 100) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1376,(R (R Z5196 u90 90) u100 100),Z1376,Z1376⟩,⟨(R u62 Z2351 62),(R Z6718 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z7518,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R (R Z5323 u90 90) u117 117),Z1646,Z1646⟩,⟨Z2605,(R Z6821 u68 68),Z2605,Z2605⟩,⟨Z3641,(R Z7730 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z4896 u12 12) u76 76),Z969,Z969⟩,⟨Z1902,(R Z5592 u100 100),Z1902,Z1902⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6978,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4176 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),(R Z5748 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7274,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R Z4539 u117 117),Z632,Z632⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5235 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2423,(R Z6740 u68 68),Z2423,Z2423⟩,⟨Z3495,(R Z7566 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z788,(R (R Z4779 u12 12) u76 76),Z788,Z788⟩,⟨(R u1 Z1672 1),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2643,Z2643⟩,⟨Z3691,(R Z7753 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z3978 u12 12) u76 76) u84 84),Z164,Z164⟩,⟨(R u93 Z1060 93),Z4931,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1949,Z5625,Z1949,Z1949⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4263 u90 90),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1229 u84 84),(R (R Z5090 u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z5818,Z2212,Z2212⟩,⟨Z3335,(R Z7354 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z677 u30 30),(R Z4634 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5260,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u40 Z2472 40),(R (R Z6769 u28 28) u68 68),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3530,Z7608,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1713,(R (R Z5393 u90 90) u117 117),Z1713,Z1713⟩,⟨Z2664,(R (R Z6879 u52 52) u68 68),Z2664,Z2664⟩,⟨Z3759,(R Z7806 u52 52),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z889,(R (R (R Z4844 u12 12) u76 76) u100 100),Z889,Z889⟩,⟨Z1788,(R (R Z5450 u100 100) u117 117),Z1788,Z1788⟩,⟨(R u62 Z2781 62),Z6905,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z291,(R (R Z4019 u12 12) u76 76),Z291,Z291⟩,⟨Z1115,Z4989,Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7100,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z446,(R Z4423 u100 100),Z446,Z446⟩,⟨Z1341,(R Z5165 u84 84),Z1341,Z1341⟩,⟨(R Z2318 u61 61),(R (R Z6021 u52 52) u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3412,Z7461,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4740 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5296,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6802 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7691 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R (R Z4877 u12 12) u76 76),Z940,Z940⟩,⟨Z1833,(R Z5484 u117 117),Z1833,Z1833⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6942,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4099,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5023 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5723 u107 107),Z2083,Z2083⟩,⟨(R Z3121 u122 122),Z7204,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4498 u100 100) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1384,(R Z5202 u90 90),Z1384,Z1384⟩,⟨(R u62 Z2364 62),(R Z6724 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,(R Z7525 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z754,(R (R (R Z4761 u12 12) u76 76) u84 84),Z754,Z754⟩,⟨Z1652,(R (R Z5343 u90 90) u107 107),Z1652,Z1652⟩,⟨(R Z2611 u122 122),(R Z6831 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3647,(R Z7737 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3884,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z982,(R (R Z4909 u84 84) u100 100),Z982,Z982⟩,⟨(R Z1922 u117 117),(R Z5599 u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4189 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5062 u84 84),Z1182,Z1182⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5792 u107 107) u117 117),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u126 Z3306 126),Z7300,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,(R Z4595 u107 107),Z647,Z647⟩,⟨(R u93 Z1475 93),Z5240,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2449 u107 107),(R Z6745 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,Z7584,Z3503,Z3503⟩⟩,⟨⟨Z804,(R (R (R Z4786 u12 12) u76 76) u90 90),Z804,Z804⟩,⟨Z1680,(R Z5366 u90 90),Z1680,Z1680⟩,⟨Z2647,(R (R Z6854 u52 52) u68 68),Z2647,Z2647⟩,⟨Z3722,(R Z7763 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3983 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z4943 u90 90) u107 107),Z1079,Z1079⟩,⟨Z1969,Z5630,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4271 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5119 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2250,(R Z5824 u117 117),Z2250,Z2250⟩,⟨Z3352,Z7377,Z3352,Z3352⟩⟩,⟨⟨Z683,Z4643,Z683,Z683⟩,⟨(R u126 Z1546 126),(R Z5264 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2490,(R Z6779 u68 68),Z2490,Z2490⟩,⟨Z3546,(R Z7616 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R Z5399 u90 90) u117 117),Z1735,Z1735⟩,⟨(R (R Z2714 u84 84) u120 120),Z6884,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3776,(R Z7828 u52 52),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R Z7840 u52 52),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4830 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1755 106),(R Z5410 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2731,Z6889,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),Z4955,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5639 u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z3022 57),Z7064,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4291 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5839 u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3372,(R Z7409 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z695,Z4667,Z695,Z695⟩,⟨(R u63 Z1571 63),(R Z5280 u107 107),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6786 u68 68),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3566,Z7636,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4852 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5458,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 Z2790 62),Z6923,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z296,(R (R Z4031 u12 12) u76 76),Z296,Z296⟩,⟨Z1123,(R Z4997 u100 100),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R Z5682 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3104,(R Z7130 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u106 Z473 106),Z4437,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1364 u28 28),(R Z5172 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,(R Z6493 u28 28),Z2334,Z2334⟩,⟨Z3422,Z7494,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4746 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,(R Z5308 u117 117),Z1637,Z1637⟩,⟨(R Z2584 u52 52),(R Z6810 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3618,Z7705,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z956,(R (R Z4884 u12 12) u76 76),Z956,Z956⟩,⟨Z1883,Z5492,Z1883,Z1883⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6957 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4127 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5034,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5730,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3203 126),(R Z7217 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4521,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨(R u63 Z2404 63),(R Z6732 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3469,Z7532,Z3469,Z3469⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4768 u12 12) u76 76) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1657,(R Z5350 u90 90),Z1657,Z1657⟩,⟨Z2632,(R (R Z6837 u52 52) u68 68),Z2632,Z2632⟩,⟨Z3663,(R Z7745 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z4916 u84 84),Z1023,Z1023⟩,⟨(R u40 Z1928 40),(R Z5604 u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2947 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4218 u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u56 Z1197 56),(R (R Z5069 u84 84) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2198,(R Z5800 u107 107),Z2198,Z2198⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z661,Z4623,Z661,Z661⟩,⟨(R u93 Z1490 93),(R (R Z5249 u100 100) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2454,(R (R Z6754 u28 28) u68 68),Z2454,Z2454⟩,⟨Z3517,(R Z7591 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1698 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R (R Z6861 u52 52) u68 68),Z2656,Z2656⟩,⟨Z3735,Z7769,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,(R (R (R Z4834 u12 12) u76 76) u117 117),Z873,Z873⟩,⟨(R Z1761 u100 100),(R Z5439 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2741 u61 61),Z6893,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4005 u12 12) u76 76),Z268,Z268⟩,⟨Z1105,(R Z4962 u117 117),Z1105,Z1105⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5655 u100 100),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3032 57),Z7078,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5141 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2299,(R Z5848 u117 117),Z2299,Z2299⟩,⟨Z3380,Z7427,Z3380,Z3380⟩⟩,⟨⟨(R Z703 u110 110),(R Z4714 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1581 93),Z5286,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2512 57),(R (R Z6791 u52 52) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7659,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z4868 u12 12) u76 76) u107 107),Z917,Z917⟩,⟨Z1820,(R Z5474 u107 107),Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z6929,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4055,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,Z5005,Z1127,Z1127⟩,⟨(R u56 (R u40 Z2036 40) 56),(R (R Z5694 u100 100) u117 117),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3114,Z7145,Z3114,Z3114⟩⟩,⟨⟨Z506,(R Z4455 u117 117),Z506,Z506⟩,⟨Z1373,(R (R Z5188 u84 84) u117 117),Z1373,Z1373⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6715 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,Z7505,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1642,(R Z5319 u90 90),Z1642,Z1642⟩,⟨Z2598,(R (R Z6816 u52 52) u68 68),Z2598,Z2598⟩,⟨Z3632,(R Z7716 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R Z5587 u100 100),Z1897,Z1897⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6972 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4159 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5043 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7253 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4527,Z626,Z626⟩,⟨Z1427,Z5216,Z1427,Z1427⟩,⟨(R u63 Z2413 63),(R Z6737 u68 68),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3475,Z7551,Z3475,Z3475⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4776 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5356 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2638 u52 52),(R (R Z6842 u28 28) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3677,(R Z7750 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,⟨(R Z1049 u29 29),Z4926,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u40 Z1936 40),(R Z5619 u107 107),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u121 Z2957 121),Z7018,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4240 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R (R Z5077 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2208,(R Z5809 u107 107),Z2208,Z2208⟩,⟨Z3327,Z7337,Z3327,Z3327⟩⟩,⟨⟨Z670,Z4627,Z670,Z670⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5254 u100 100) u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2461,(R Z6761 u68 68),Z2461,Z2461⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,(R Z6870 u68 68),Z2661,Z2661⟩,⟨Z3746,Z7799,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R (R Z4841 u12 12) u76 76) u100 100),Z882,Z882⟩,⟨Z1773,(R Z5446 u100 100),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6898,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z288,(R (R (R Z4016 u12 12) u76 76) u107 107),Z288,Z288⟩,⟨Z1110,Z4983,Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7093 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4355 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5146 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z5957 u68 68),Z2310,Z2310⟩,⟨Z3386,(R Z7450 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4735 u12 12) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),Z5292,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7685 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z924,Z924⟩,⟨Z1827,Z5481,Z1827,Z1827⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6934,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4087 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5718 u107 107),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3118 u122 122),Z7181,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z519,(R (R Z4479 u100 100) u107 107),Z519,Z519⟩,⟨Z1378,(R Z5197 u90 90),Z1378,Z1378⟩,⟨(R u62 Z2356 62),(R Z6720 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R Z7520 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5325 u90 90),Z1649,Z1649⟩,⟨(R Z2607 u122 122),(R Z6822 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3642,Z7731,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R (R Z4899 u12 12) u76 76) u117 117),Z971,Z971⟩,⟨Z1919,(R Z5593 u100 100),Z1919,Z1919⟩,⟨(R u57 Z2933 57),Z6979,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4182 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z5058 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2177 106),(R Z5789 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7276 u52 52),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u93 Z635 93),Z4547,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5236,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2429,(R Z6741 u68 68),Z2429,Z2429⟩,⟨Z3498,(R Z7568 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z798,(R (R (R Z4780 u12 12) u76 76) u117 117),Z798,Z798⟩,⟨(R u1 Z1674 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,(R (R Z6847 u28 28) u68 68),Z2644,Z2644⟩,⟨Z3696,(R Z7755 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1072 u117 117),(R Z4933 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7026,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4266 u90 90) u100 100),Z387,Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5094 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2242,(R Z5819 u117 117),Z2242,Z2242⟩,⟨Z3339,(R Z7355 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z679,(R Z4635 u117 117),Z679,Z679⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5261,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2477 u64 64),(R Z6772 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,Z7612,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4805 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1718,(R Z5395 u90 90),Z1718,Z1718⟩,⟨Z2665,(R Z6880 u68 68),Z2665,Z2665⟩,⟨Z3762,(R Z7813 u52 52),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z897,Z897⟩,⟨Z1790,(R Z5452 u100 100),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6910,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z292,(R (R Z4022 u12 12) u76 76),Z292,Z292⟩,⟨Z1116,(R Z4991 u100 100),Z1116,Z1116⟩,⟨(R u71 Z2016 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7105 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z457,Z4425,Z457,Z457⟩,⟨Z1355,(R Z5166 u84 84),Z1355,Z1355⟩,⟨(R Z2319 u61 61),Z6029,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3413,Z7470,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6803 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7693 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R (R Z4878 u12 12) u76 76),Z941,Z941⟩,⟨(R u40 Z1836 40),Z5486,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z6949 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4107 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5025 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u122 122),Z7208,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4499 u100 100) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1386,(R Z5203 u90 90),Z1386,Z1386⟩,⟨(R u62 Z2368 62),(R Z6725 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z7527 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R (R Z4762 u12 12) u76 76) u84 84),Z758,Z758⟩,⟨Z1653,(R Z5344 u90 90),Z1653,Z1653⟩,⟨(R Z2612 u122 122),(R Z6832 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3649,(R Z7738 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4910 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z5600,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6991,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1189 56),(R (R Z5064 u84 84) u107 107),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5794 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7303,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z652,(R Z4599 u107 107),Z652,Z652⟩,⟨(R u93 Z1476 93),Z5241,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6746 u52 52) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3505,(R Z7586 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5367 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R Z6856 u68 68),Z2648,Z2648⟩,⟨Z3725,(R (R Z7764 u28 28) u52 52),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z4944 u90 90),Z1082,Z1082⟩,⟨(R (R Z1971 u104 104) u110 110),Z5632,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z396 1),(R Z4283 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5120 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2259,Z5826,Z2259,Z2259⟩,⟨Z3353,Z7398,Z3353,Z3353⟩⟩,⟨⟨Z686,Z4644,Z686,Z686⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2499,(R Z6780 u68 68),Z2499,Z2499⟩,⟨Z3548,Z7627,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4811 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u42 42),(R Z5401 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6885,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3778,Z7829,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36657 ok36657)
