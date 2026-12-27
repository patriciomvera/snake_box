import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s19419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033172054) (lf 90117) (lf 90117)) (node (lf 1387172460461703188) (lf 999900282681540634) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 65427854647335) (lf 12886040640)) (node (node (lf 614411) (lf 138000521658388) (lf 614411) (lf 614411)) (lf 1153027620096901296) (lf 141303956054201) (lf 7527172387765978988572)) (node (node (lf 12282159251) (lf 138001863180330) (lf 12282159251) (lf 12282159251)) (lf 972888033719779464) (lf 3178785) (lf 819749693805723692)) (node (node (lf 55528894341157) (lf 101166882029576) (lf 55528894341157) (lf 55528894341157)) (lf 66526426882121) (lf 3424627) (lf 12214517814))) (node (node (node (lf 1335431) (lf 1117015860944126048) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651925158) (lf 999895885306118180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 827465) (lf 126452897726550)) (node (node (lf 9961593105863934033926) (lf 138004682424342) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 97926681079912863791333380) (lf 2105533) (lf 1008900880973791272)) (node (node (lf 1269787) (lf 138003608961118) (lf 1269787) (lf 1269787)) (lf 6241755211) (lf 3522869) (lf 1008900880974135340)) (node (node (lf 88859811120685952419553286) (lf 666609712812425228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 104576584816600607743361050) (lf 85771235426332) (lf 102260621885498))) (node (node (node (lf 9463472261) (lf 1130494775062216712) (lf 9463472261) (lf 9463472261)) (node (lf 1126003273486450842) (lf 7453340380972290916390) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16040902862) (lf 1117019160754192486)) (node (node (lf 139273) (lf 16845766688) (lf 139273) (lf 139273)) (lf 98531217785703672605851654) (lf 3178761) (lf 12482723880)) (node (node (lf 18143888236557) (lf 138004682850378) (lf 18143888236557) (lf 18143888236557)) (lf 6375989323) (lf 3162439) (lf 918844280247222324)) (node (node (lf 90067113590792198824411146) (lf 828753600296828940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123160269275294) (lf 126453166161960) (lf 126456722931776))) (node (node (node (lf 1237127) (lf 1130493675819008012) (lf 1237127) (lf 1237127)) (node (lf 106115691405495) (lf 891820490707484740) (lf 106115691405495) (lf 106115691405495)) (lf 1859763) (lf 1035913683047612444)) (node (node (lf 12013756563) (lf 1130525563267301412) (lf 12013756563) (lf 12013756563)) (lf 598087) (lf 3326223) (lf 123151745466408)) (node (node (lf 1297071879269613584) (lf 6051225685288554807304) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 1728659) (lf 3178841) (lf 15435874356)) (node (node (lf 4228243495) (lf 7305766419586253045782) (lf 4228243495) (lf 4228243495)) (lf 15504023779) (lf 100064886997046) (lf 13422641224)))) (node (node (node (node (lf 155655) (lf 16643981398) (lf 155655) (lf 155655)) (node (lf 34638307680279) (lf 101166210138144) (lf 34638307680279) (lf 34638307680279)) (lf 1108016365720846534) (lf 1035937874518523976)) (node (node (lf 1155085) (lf 138004682407956) (lf 1155085) (lf 1155085)) (lf 5033746499) (lf 136905708208312) (lf 112160655638556)) (node (node (lf 12416376969) (lf 138003608223786) (lf 12416376969) (lf 12416376969)) (lf 58829040083011) (lf 3162407) (lf 8264961094718503436332)) (node (node (lf 125355869642914) (lf 882806691161735176) (lf 125355869642914) (lf 125355869642914)) (lf 15101272265) (lf 3449251) (lf 8412724203990356328502))) (node (node (node (lf 1597579) (lf 126459138850916) (lf 1597579) (lf 1597579)) (node (lf 12953526455) (lf 855775192826593318) (lf 12953526455) (lf 12953526455)) (lf 991305) (lf 136348770959450)) (node (node (lf 1695889) (lf 137999044395034) (lf 1695889) (lf 1695889)) (lf 15369543875) (lf 17249018049) (lf 109955995041832)) (node (node (lf 10404224881745549475850) (lf 1130514569895690302) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 12249052438445024641036) (lf 3309887) (lf 94565114265644)) (node (node (lf 126455045701766) (lf 792714907673067532) (lf 126455045701766) (lf 126455045701766)) (lf 6510321741) (lf 10470121500) (lf 12482986042))) (node (node (node (lf 10000375941) (lf 1130507969201946632) (lf 10000375941) (lf 10000375941)) (node (lf 12685107357) (lf 8191246172719034187814) (lf 12685107357) (lf 12685107357)) (lf 1007667) (lf 868359)) (node (node (lf 11879456905) (lf 138002265882656) (lf 11879456905) (lf 11879456905)) (lf 113812943986883) (lf 3293449) (lf 1008916274136809512)) (node (node (lf 103364630364308) (lf 792710509358055432) (lf 103364630364308) (lf 103364630364308)) (lf 16040714443) (lf 3342663) (lf 1117004865827602484)) (node (node (lf 1417261) (lf 792723704303091732) (lf 1417261) (lf 1417261)) (lf 6510338137) (lf 1105960) (lf 8265060189303468556360))) (node (node (node (lf 9740061023700435124228) (lf 138001058463756) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105565935550622) (lf 7969885257028256448574) (lf 105565935550622) (lf 105565935550622)) (lf 958565) (lf 85767947190300)) (node (node (lf 1243008891726479364) (lf 101166210834470) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 5973286981) (lf 3326229) (lf 737320)) (node (node (lf 1335331) (lf 96766150311944) (lf 1335331) (lf 1335331)) (lf 14497235092) (lf 3359067) (lf 7379535399074901999670)) (node (node (lf 11879678096) (lf 8191327228716233981974) (lf 11879678096) (lf 11879678096)) (lf 15504007331) (lf 12214951990) (lf 13690945612)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033172058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65424633159703) (lf 792724804888477732) (lf 65424633159703) (lf 65424633159703)) (lf 1108016365720617126) (lf 13422878792)) (node (node (lf 112710479093893) (lf 1130494776001740822) (lf 112710479093893) (lf 112710479093893)) (lf 15235326147) (lf 1007707) (lf 8412724189696705167388)) (node (node (lf 14563844233) (lf 138002266718282) (lf 14563844233) (lf 14563844233)) (lf 99739700883462732043010058) (lf 3195179) (lf 100067101294636)) (node (node (lf 1368103) (lf 7969876220142187741192) (lf 1368103) (lf 1368103)) (lf 1777865) (lf 3375485) (lf 126456051843126))) (node (node (node (lf 7158066364012550996100) (lf 16643981418) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136352328261814) (lf 855785095410728998) (lf 136352328261814) (lf 136352328261814)) (lf 58830516477995) (lf 123154362876000)) (node (node (lf 1695879) (lf 1130512368456482842) (lf 1695879) (lf 1695879)) (lf 13490495621) (lf 3187075) (lf 136347495333928)) (node (node (lf 102814874558611) (lf 1130512371275055172) (lf 102814874558611) (lf 102814874558611)) (lf 129756131049612) (lf 3473729) (lf 1008900881645305900)) (node (node (lf 22542605918217) (lf 7305577262904345001996) (lf 22542605918217) (lf 22542605918217)) (lf 53332690034775) (lf 109960491499560) (lf 126456320278586))) (node (node (node (lf 13221666949) (lf 1130525561388253192) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 891820490170613828) (lf 1564735) (lf 1564735)) (lf 2056439) (lf 16644104312)) (node (node (lf 1812111379) (lf 1130494776941264932) (lf 1812111379) (lf 1812111379)) (lf 1035941177416278150) (lf 3244301) (lf 13422362664)) (node (node (lf 10671579287) (lf 7305577260705321746440) (lf 10671579287) (lf 10671579287)) (lf 6510190665) (lf 3342667) (lf 123151745499188)) (node (node (lf 97318390243469) (lf 891795194289324054) (lf 97318390243469) (lf 97318390243469)) (lf 15101313240) (lf 109960223064116) (lf 1008916274136957000))) (node (node (node (lf 9740205152083120300038) (lf 1130525561656688652) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 175926223028256) (lf 7969885260326791331908) (lf 175926223028256) (lf 175926223028256)) (lf 7986798647) (lf 819740900128636956)) (node (node (lf 1220741) (lf 1130512369261789222) (lf 1220741) (lf 1220741)) (lf 5973286921) (lf 3277079) (lf 1035953265466703912)) (node (node (lf 11208532131) (lf 792724803009429512) (lf 11208532131) (lf 11208532131)) (lf 52232775721031) (lf 3514795) (lf 8412553067204515938358)) (node (node (lf 3959857203) (lf 828753601236353050) (lf 3959857203) (lf 3959857203)) (lf 129757741859012) (lf 1026922978950807610) (lf 13691076684)))) (node (node (node (node (lf 1335429) (lf 868442) (lf 1335429) (lf 1335429)) (node (lf 101717107859607) (lf 855780697230000164) (lf 101717107859607) (lf 101717107859607)) (lf 991335) (lf 9328869462)) (node (node (lf 7527046280383705464964) (lf 1130507970141470742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 14161633475) (lf 2105595) (lf 10469851164)) (node (node (lf 118757323341960) (lf 16846274736) (lf 118757323341960) (lf 118757323341960)) (lf 112163810721930) (lf 3375413) (lf 105564659515436)) (node (node (lf 56628540203047) (lf 8191327221019652587528) (lf 56628540203047) (lf 56628540203047)) (lf 16711885001) (lf 3473789) (lf 864793390150582330))) (node (node (node (lf 4630585349) (lf 1130488177992351752) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751532957909018) (lf 972878685722574886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15906480301) (lf 15033491552)) (node (node (lf 1140957193) (lf 138004682457114) (lf 1140957193) (lf 1140957193)) (lf 8412634141899923931268) (lf 3252619) (lf 1026920777309929512)) (node (node (lf 837755303000948874) (lf 1130525565549002822) (lf 837755303000948874) (lf 837755303000948874)) (lf 647243) (lf 3195205) (lf 837769590141796404)) (node (node (lf 58827026571307) (lf 1071938084570038284) (lf 58827026571307) (lf 58827026571307)) (lf 1576312102422495310) (lf 9328869416) (lf 12885606464))) (node (node (node (lf 188423) (lf 1130484879725854732) (lf 188423) (lf 188423)) (node (lf 11732417495893935570990) (lf 882809992917844030) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 2056419) (lf 918820090991149084)) (node (node (lf 14161191059) (lf 1130507971080994852) (lf 14161191059) (lf 14161191059)) (lf 48933166964805) (lf 3211535) (lf 1026932871938015272)) (node (node (lf 14966579351) (lf 7305586267904576503816) (lf 14966579351) (lf 14966579351)) (lf 12396644405983100600336) (lf 3211601) (lf 123152416636980)) (node (node (lf 1062952877965025420) (lf 7969741119849947774998) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1859683) (lf 837769595577647158) (lf 123158724870216))) (node (node (node (lf 1138699) (lf 137998641659924) (lf 1138699) (lf 1138699)) (node (lf 141300197695665) (lf 8191327257303536304202) (lf 141300197695665) (lf 141300197695665)) (lf 16577781943) (lf 837755298638151708)) (node (node (lf 1252030384766599174) (lf 138004682555430) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 119310502125705) (lf 3195163) (lf 126450951569448)) (node (node (lf 1351717) (lf 1071947979906400264) (lf 1351717) (lf 1351717)) (lf 52232641372183) (lf 3285391) (lf 109963377180726)) (node (node (lf 12282388627) (lf 8191102050933888303130) (lf 12282388627) (lf 12282388627)) (lf 129757741613220) (lf 900825487650652224) (lf 737366))))) (node (node (node (node (node (lf 155653) (lf 15301640278) (lf 155653) (lf 155653)) (node (lf 11363716796102272647188) (lf 8191327230915257237530) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 131407143526567) (lf 109960223178824)) (node (node (lf 1155211) (lf 1130507970007253012) (lf 1155211) (lf 1155211)) (lf 1597507) (lf 140754200477912) (lf 900805693421453340)) (node (node (lf 819742003734659206) (lf 138001997414442) (lf 819742003734659206) (lf 819742003734659206)) (lf 118760746303624) (lf 3211553) (lf 864785690750517292)) (node (node (lf 125905692565667) (lf 855780695350951944) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769417) (lf 3252619) (lf 1008906378532306998))) (node (node (node (lf 1597575) (lf 15033253984) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651925142) (lf 130853696208932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 827433) (lf 1106006)) (node (node (lf 1187979) (lf 137999044313114) (lf 1187979) (lf 1187979)) (lf 13490495683) (lf 1941693) (lf 11543085096)) (node (node (lf 50029725442067) (lf 16846274744) (lf 50029725442067) (lf 50029725442067)) (lf 5167996941) (lf 3359035) (lf 1116987273641639980)) (node (node (lf 88859811120685952352403462) (lf 6051198665889813790732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510321755) (lf 1035913685531148316) (lf 1008908577555529786))) (node (node (node (lf 10000343173) (lf 137997836435464) (lf 10000343173) (lf 10000343173)) (node (lf 1126004372998078618) (lf 8191210143922015158310) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040902862) (lf 15436144742)) (node (node (lf 270353) (lf 16845832224) (lf 270353) (lf 270353)) (lf 98531217821732469624815622) (lf 3211529) (lf 1026926274868150312)) (node (node (lf 15944730714125) (lf 138004683014238) (lf 15944730714125) (lf 15944730714125)) (lf 6375989319) (lf 3211591) (lf 1117002666804314164)) (node (node (lf 90068884478223274941366282) (lf 882806691430170636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123160269275294) (lf 9329000488) (lf 12885770304))) (node (node (node (lf 1368199) (lf 1130494775330652172) (lf 1368199) (lf 1368199)) (node (lf 864796144299327646) (lf 909834889216999492) (lf 864796144299327646) (lf 864796144299327646)) (lf 1728691) (lf 774704901304713244)) (node (node (lf 14161240211) (lf 138004682539044) (lf 14161240211) (lf 14161240211)) (lf 4899528713) (lf 3195157) (lf 125351037157416)) (node (node (lf 1297089471455658000) (lf 792718205939564552) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 14161584277) (lf 3227993) (lf 136347495776308)) (node (node (lf 106114751766673) (lf 7969849206241004863510) (lf 106114751766673) (lf 106114751766673)) (lf 15369789635) (lf 100064887128118) (lf 136352864600136)))) (node (node (node (node (lf 286739) (lf 1026943867054456922) (lf 286739) (lf 286739)) (node (lf 30239992635415) (lf 104465953177632) (lf 30239992635415) (lf 30239992635415)) (lf 1108016365720846502) (lf 1035937874786959432)) (node (node (lf 42334217805837) (lf 1130488178931875862) (lf 42334217805837) (lf 42334217805837)) (lf 13356277955) (lf 140754200232120) (lf 1026906483659063324)) (node (node (lf 14563860617) (lf 16846274602) (lf 14563860617) (lf 14563860617)) (lf 58829979623499) (lf 3227943) (lf 8412535047308448284716)) (node (node (lf 1026915284114751620) (lf 891813890416492552) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16711950553) (lf 3539321) (lf 1008906379203444790))) (node (node (node (lf 1335443) (lf 15301689444) (lf 1335443) (lf 1335443)) (node (lf 136902151184567) (lf 909818389160345638) (lf 136902151184567) (lf 136902151184567)) (lf 991273) (lf 1106010)) (node (node (lf 1302667) (lf 138000521707546) (lf 1302667) (lf 1302667)) (lf 13758963909) (lf 17248821441) (lf 5771788328)) (node (node (lf 10404368996933625331722) (lf 1130522266477199422) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 112713566560397) (lf 3350935) (lf 1116987273641672748)) (node (node (lf 1035927981061849222) (lf 828743704692031500) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510321693) (lf 94567328481320) (lf 123157785346106))) (node (node (node (lf 11074117765) (lf 891787500862357512) (lf 11074117765) (lf 11074117765)) (node (lf 12953559213) (lf 8191327237512327004198) (lf 12953559213) (lf 12953559213)) (lf 811059) (lf 1106026)) (node (node (lf 96766755176584) (lf 138003205521440) (lf 96766755176584) (lf 96766755176584)) (lf 127007486189767) (lf 3326217) (lf 1026930672914726952)) (node (node (lf 103364630364300) (lf 5534689829625983565832) (lf 103364630364300) (lf 103364630364300)) (lf 14966972615) (lf 3195211) (lf 13690830900)) (node (node (lf 24741897609229) (lf 828753600833699860) (lf 24741897609229) (lf 24741897609229)) (lf 53332690018337) (lf 1138728) (lf 9150503904843137646664))) (node (node (node (lf 9740205138888510980100) (lf 1130507969470382092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015844192414) (lf 8191246185913173721150) (lf 105015844192414) (lf 105015844192414)) (lf 958517) (lf 1008892084880834588)) (node (node (lf 1220755) (lf 138001058676774) (lf 1220755) (lf 1220755)) (lf 598085) (lf 3162391) (lf 1026943867054456872)) (node (node (lf 2617548835) (lf 738665108498317320) (lf 2617548835) (lf 2617548835)) (lf 14094467220) (lf 3490139) (lf 7527109351664846848054)) (node (node (lf 12886352016) (lf 1071975468637028374) (lf 12886352016) (lf 12886352016)) (lf 1876069) (lf 918836587893719098) (lf 8412724216084984234060)))) (node (node (node (node (lf 1106053) (lf 15301640282) (lf 1106053) (lf 1106053)) (node (lf 101717107957911) (lf 828753601907441700) (lf 101717107957911) (lf 101717107957911)) (lf 9076870067985174806694) (lf 112159514902604)) (node (node (lf 112711552966797) (lf 137998775959574) (lf 112711552966797) (lf 112711552966797)) (lf 13624729795) (lf 1007675) (lf 8486511165991677591580)) (node (node (lf 14564139157) (lf 138003206242392) (lf 14564139157) (lf 14564139157)) (lf 927853687049044106) (lf 3260715) (lf 837764094731173932)) (node (node (lf 30239321546787) (lf 7969885227341442498568) (lf 30239321546787) (lf 30239321546787)) (lf 2040025) (lf 3391869) (lf 12214681654))) (node (node (node (lf 872488965) (lf 138001460928574) (lf 872488965) (lf 872488965)) (node (lf 1531963) (lf 882806693175001126) (lf 1531963) (lf 1531963)) (lf 1630370142498865226) (lf 123154631311456)) (node (node (lf 1695903) (lf 1130514567479771162) (lf 1695903) (lf 1695903)) (lf 15369609413) (lf 3195139) (lf 426024)) (node (node (lf 6862900449933387776138) (lf 1130525565414785092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1062962225558880396) (lf 3522881) (lf 123156845821996)) (node (node (lf 2751782949) (lf 7453151215494289850380) (lf 2751782949) (lf 2751782949)) (lf 52232909938767) (lf 112159246352424) (lf 12483117114))) (node (node (node (lf 13221798021) (lf 138004682309640) (lf 13221798021) (lf 13221798021)) (node (lf 35738356244535) (lf 972886382975057990) (lf 35738356244535) (lf 35738356244535)) (lf 2023651) (lf 16644137080)) (node (node (lf 1812127763) (lf 137999715483684) (lf 1812127763) (lf 1812127763)) (lf 1035941177349128326) (lf 3260685) (lf 112155958018088)) (node (node (lf 12819095707) (lf 8191020976244990836744) (lf 12819095707) (lf 12819095707)) (lf 630857) (lf 3457357) (lf 136347495645236)) (node (node (lf 846773498580074636) (lf 828753600967917590) (lf 846773498580074636) (lf 846773498580074636)) (lf 140752589668568) (lf 136348770959412) (lf 13422510152))) (node (node (node (lf 13490004101) (lf 138004682342412) (lf 13490004101) (lf 13490004101)) (node (lf 175926223028256) (lf 8191327255104513048646) (lf 175926223028256) (lf 175926223028256)) (lf 7986667575) (lf 8264961085922410414108)) (node (node (lf 10537312389) (lf 1130514568285077542) (lf 10537312389) (lf 10537312389)) (lf 598025) (lf 3293463) (lf 125351439925288)) (node (node (lf 12013838499) (lf 828753600028393480) (lf 12013838499) (lf 12013838499)) (lf 52232775720983) (lf 3424613) (lf 8486340043499488362550)) (node (node (lf 3959873587) (lf 7010510430214329516058) (lf 3959873587) (lf 3959873587)) (lf 129757741858980) (lf 102263910383674) (lf 136353133035596)))) (node (node (node (node (lf 1597573) (lf 16643981402) (lf 1597573) (lf 1597573)) (node (lf 135802102669463) (lf 891809494249029668) (lf 135802102669463) (lf 135802102669463)) (lf 843849) (lf 123154362794070)) (node (node (lf 7527046286980976582794) (lf 1130512368188047382) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 15235375299) (lf 2056429) (lf 136349911810076)) (node (node (lf 118759605059732) (lf 138001461477438) (lf 118759605059732) (lf 118759605059732)) (lf 113263322349706) (lf 3391797) (lf 900814489246040108)) (node (node (lf 88858040197222780681601030) (lf 1071978766232436744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232909840411) (lf 3506557) (lf 109963645616186))) (node (node (node (lf 1409392645) (lf 137997836353544) (lf 1409392645) (lf 1409392645)) (node (lf 1126004373065261234) (lf 999900283486847014) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1958118) (lf 125353654567012)) (node (node (lf 2214731789) (lf 137999715434528) (lf 2214731789) (lf 2214731789)) (lf 1630279) (lf 3285391) (lf 1035927976698888232)) (node (node (lf 837756402512576650) (lf 138004682817606) (lf 837756402512576650) (lf 837756402512576650)) (lf 647239) (lf 3227973) (lf 1026920777309929524)) (node (node (lf 58827831877675) (lf 6125012663782550487052) (lf 58827831877675) (lf 58827831877675)) (lf 15034212558) (lf 123154362794024) (lf 12885639232))) (node (node (node (lf 319495) (lf 1130485979237498892) (lf 319495) (lf 319495)) (node (lf 1432179870104240174) (lf 891817192172601406) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 2056403) (lf 85767947091996)) (node (node (lf 10403111059) (lf 1130511269615927332) (lf 10403111059) (lf 10403111059)) (lf 4899528773) (lf 3244303) (lf 1035940071326973992)) (node (node (lf 14966841503) (lf 7453160220494521352200) (lf 14966841503) (lf 14966841503)) (lf 1728595) (lf 3244369) (lf 15033172020)) (node (node (lf 1062952877763625100) (lf 8191102048734865047574) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6913040483) (lf 900819990092513334) (lf 9150611991234194735176))) (node (node (node (lf 106507) (lf 1130493676355878932) (lf 106507) (lf 106507)) (lf 9445602264933595545776) (lf 2039929) (lf 837755299711893532)) (node (node (lf 1252047976952643590) (lf 16845766698) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 119310502109321) (lf 3244315) (lf 1117019159478976552)) (node (node (lf 29140078370853) (lf 96766150393864) (lf 29140078370853) (lf 29140078370853)) (lf 1777753) (lf 3482023) (lf 9150503894947532996662)) (node (node (lf 12550824099) (lf 96767358353434) (lf 12550824099) (lf 12550824099)) (lf 1892455) (lf 105562445135936) (lf 1026943867054456918))))) (node (node (node (node (node (lf 286725) (lf 15435874390) (lf 286725) (lf 286725)) (node (lf 1387172460461588500) (lf 96768029392928) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 135805726941351) (lf 1008916276754251848)) (node (node (lf 1269899) (lf 1130512368053829652) (lf 1269899) (lf 1269899)) (lf 4765294659) (lf 140754200477880) (lf 8265042150715703230492)) (node (node (lf 10134659209) (lf 138002265882666) (lf 10134659209) (lf 10134659209)) (lf 118760746287240) (lf 3244321) (lf 1008900880973856812)) (node (node (lf 125905692565637) (lf 882802293115224072) (lf 125905692565637) (lf 125905692565637)) (lf 1549291054346977352) (lf 3408249) (lf 100062672404534))) (node (node (node (lf 1204363) (lf 136354475212896) (lf 1204363) (lf 1204363)) (node (lf 9076626847213796245654) (lf 999900283352629284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8121000009) (lf 123154631229530)) (node (node (lf 1187975) (lf 1130493676758532122) (lf 1187975) (lf 1187975)) (lf 13758931139) (lf 140754267504828) (lf 100059182432296)) (node (node (lf 50031738724379) (lf 1130511271360757822) (lf 50031738724379) (lf 50031738724379)) (lf 5167947789) (lf 3244351) (lf 11543429164)) (node (node (lf 127005875298467) (lf 6124985642184786214924) (lf 127005875298467) (lf 127005875298467)) (lf 6241869901) (lf 1116978478823964700) (lf 12482953274))) (node (node (node (lf 11074084997) (lf 138000521560072) (lf 11074084997) (lf 11074084997)) (node (lf 12953559227) (lf 1071961176059396134) (lf 12953559227) (lf 12953559227)) (lf 1007735) (lf 15436177510)) (node (node (lf 9731940489) (lf 138001460477984) (lf 9731940489) (lf 9731940489)) (lf 98531217821735768226848774) (lf 3227913) (lf 12885426216)) (node (node (lf 18143888187405) (lf 5460866824533992112136) (lf 18143888187405) (lf 18143888187405)) (lf 13893198023) (lf 3227975) (lf 13422362676)) (node (node (lf 90068884532267570048622602) (lf 909828289194442764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14966964382) (lf 136348502523944) (lf 136352327729216))) (node (node (node (lf 1630343) (lf 137998104870924) (lf 1630343) (lf 1630343)) (node (lf 105565935583414) (lf 999907981276201030) (lf 105565935583414) (lf 105565935583414)) (lf 1126035161941164210) (lf 8412490002516081475612)) (node (node (lf 7748434236364146507923) (lf 137999849701414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 48933166964745) (lf 3227925) (lf 123151745499176)) (node (node (lf 10625756967207516209168) (lf 7305604282303086018568) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 14564237461) (lf 3277145) (lf 868404)) (node (node (lf 105564995944592) (lf 8191210135125922136086) (lf 105564995944592) (lf 105564995944592)) (lf 15369789603) (lf 1116992772475125814) (lf 13690912844)))) (node (node (node (node (lf 548883) (lf 1035951066443415642) (lf 548883) (lf 548883)) (node (lf 34638307581975) (lf 972881979022753824) (lf 34638307581975) (lf 34638307581975)) (lf 1071983720075411622) (lf 1117002667811340360)) (node (node (lf 80999653353768227677749252) (lf 137998775877654) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 13624713411) (lf 2056315) (lf 1116978477548650524)) (node (node (lf 14564139159) (lf 138001461411902) (lf 14564139159) (lf 14564139159)) (lf 58829979639883) (lf 3260711) (lf 819749697295401004)) (node (node (lf 125355399856260) (lf 7305766411889671651336) (lf 125355399856260) (lf 125355399856260)) (lf 1843417) (lf 3187075) (lf 123157516910646))) (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (node (lf 16711622839) (lf 999890383049932838) (lf 16711622839) (lf 16711622839)) (lf 598057) (lf 1138778)) (node (node (lf 1695883) (lf 138001058578458) (lf 1695883) (lf 1695883)) (lf 125907840344261) (lf 141303889002688) (lf 123151745187880)) (node (node (lf 10404369013426366930954) (lf 1130525565012131902) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 129756131049668) (lf 3408193) (lf 11543461932)) (node (node (lf 126456052375686) (lf 7010429357724455305228) (lf 126456052375686) (lf 126456052375686)) (lf 6241755165) (lf 102263909990440) (lf 9150611983537613340730))) (node (node (node (lf 13221601413) (lf 1130512367248523272) (lf 13221601413) (lf 13221601413)) (node (lf 12953559197) (lf 1071978768245702694) (lf 12953559197) (lf 12953559197)) (lf 679987) (lf 868363)) (node (node (lf 1204243) (lf 138003608223776) (lf 1204243) (lf 1204243)) (lf 927851487757353094) (lf 3178765) (lf 1035937872303685672)) (node (node (lf 846763051944411276) (lf 666607513789169672) (lf 846763051944411276) (lf 846763051944411276)) (lf 16040714439) (lf 3244363) (lf 136347495612468)) (node (node (lf 164929764409380) (lf 7305793440084505690132) (lf 164929764409380) (lf 164929764409380)) (lf 6510338081) (lf 1026915282369413164) (lf 112163608428616))) (node (node (node (lf 79791760605864921497911300) (lf 1130512367516958732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581121) (lf 1071965575716585534) (lf 1581121) (lf 1581121)) (lf 8121147479) (lf 1026906483658752028)) (node (node (lf 10537312403) (lf 1130507971215212582) (lf 10537312403) (lf 10537312403)) (lf 4899512329) (lf 3211543) (lf 123152416636968)) (node (node (lf 2885984291) (lf 792723703497785352) (lf 2885984291) (lf 2885984291)) (lf 14497120404) (lf 3277151) (lf 837769592289312822)) (node (node (lf 1466419) (lf 792723704705744922) (lf 1466419) (lf 1466419)) (lf 13134604253569890156580) (lf 102263910252602) (lf 9150593979034708475980)))) (node (node (node (node (lf 1138821) (lf 15435874394) (lf 1138821) (lf 1138821)) (node (lf 105015777091751) (lf 96768029442084) (lf 105015777091751) (lf 105015777091751)) (lf 843877) (lf 1035940073810214988)) (node (node (lf 6346382602072256233604) (lf 138000521674774) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 14161600707) (lf 2056379) (lf 9150593952646429409308)) (node (node (lf 14564139145) (lf 122057602801758) (lf 14564139145) (lf 14564139145)) (lf 927853687049044106) (lf 3440941) (lf 102266124582956)) (node (node (lf 30239724216359) (lf 1071965572092706824) (lf 30239724216359) (lf 30239724216359)) (lf 136904298930377) (lf 3416479) (lf 136351656640566))) (node (node (node (lf 1409359877) (lf 16846274677) (lf 1409359877) (lf 1409359877)) (node (lf 34638576050203) (lf 891813892429758502) (lf 34638576050203) (lf 34638576050203)) (lf 15906676941) (lf 1117015861950873696)) (node (node (lf 927828394321723526) (lf 1130522264061280282) (lf 927828394321723526) (lf 927828394321723526)) (lf 13758931077) (lf 3219847) (lf 900819985864507432)) (node (node (lf 711654513434574986) (lf 138004682801220) (lf 711654513434574986) (lf 711654513434574986)) (lf 129756131000460) (lf 3547567) (lf 125355869110316)) (node (node (lf 2751782921) (lf 7969660049559096819724) (lf 2751782921) (lf 2751782921)) (lf 12913153249393756520526) (lf 9060401192) (lf 136351925076026))) (node (node (node (lf 1105927) (lf 666609718516678668) (lf 1105927) (lf 1105927)) (node (lf 35738356244527) (lf 999917876343980120) (lf 35738356244527) (lf 35738356244527)) (lf 2023635) (lf 774704900767809564)) (node (node (lf 10134659219) (lf 96768030105636) (lf 10134659219) (lf 10134659219)) (lf 1646665) (lf 3326221) (lf 112156226453544)) (node (node (lf 14966579355) (lf 5682272789415183171592) (lf 14966579355) (lf 14966579355)) (lf 794701) (lf 3490125) (lf 737332)) (node (node (lf 1062952877965025444) (lf 7010510428015306260502) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 17181712606) (lf 1105972) (lf 1008916274808094792))) (node (node (node (lf 13490069641) (lf 1130485979774369812) (lf 13490069641) (lf 13490069641)) (node (lf 21475368992) (lf 1071975471858253894) (lf 21475368992) (lf 21475368992)) (lf 16712130791) (lf 100066027552796)) (node (node (lf 1237015) (lf 1130522264866586662) (lf 1237015) (lf 1237015)) (lf 119310502125765) (lf 3326231) (lf 1117018059967332392)) (node (node (lf 15235063971) (lf 7010510420318724866056) (lf 15235063971) (lf 15235063971)) (lf 48934106488855) (lf 3441003) (lf 837769593363054646)) (node (node (lf 12550856883) (lf 7305658335394219212826) (lf 12550856883) (lf 12550856883)) (lf 125909249589412) (lf 1116994971498381370) (lf 123151745499222)))) (node (node (node (node (lf 1138823) (lf 125359358771296) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 909823892758544420) (lf 100617327796375) (lf 100617327796375)) (lf 843817) (lf 123151745466379)) (node (node (lf 647185) (lf 1130514567211335702) (lf 647185) (lf 647185)) (lf 1613893) (lf 2056381) (lf 819749693805658152)) (node (node (lf 118759605059720) (lf 138001998348358) (lf 118759605059720) (lf 118759605059720)) (lf 1679437) (lf 3424565) (lf 109962706092076)) (node (node (lf 88859811084653856798556166) (lf 5534689831825006821388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 104576584825608357357961290) (lf 3539325) (lf 918836584605384762))) (node (node (node (lf 4630618117) (lf 1130493675550572552) (lf 4630618117) (lf 4630618117)) (node (lf 9224227824150620029082) (lf 130854233096230) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040902862) (lf 1117018061242564708)) (node (node (lf 139277) (lf 137999849668640) (lf 139277) (lf 139277)) (lf 47834058006599) (lf 3318163) (lf 12214255656)) (node (node (lf 1286173) (lf 1130522267282505802) (lf 1286173) (lf 1286173)) (lf 778319) (lf 3260741) (lf 1035930175722176564)) (node (node (lf 32438747488291) (lf 792718206208000012) (lf 32438747488291) (lf 32438747488291)) (lf 123160269275294) (lf 125353386082344) (lf 123158187999296))) (node (node (node (lf 581639) (lf 1130488178260787212) (lf 581639) (lf 581639)) (node (lf 1432179870104207406) (lf 972881985465417790) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 2056371) (lf 1008892084880736284)) (node (node (lf 12013723795) (lf 1130512369127571492) (lf 12013723795) (lf 12013723795)) (lf 40136939708425) (lf 3260687) (lf 13690830888)) (node (node (lf 999903581552459926) (lf 7969669054559328321544) (lf 999903581552459926) (lf 999903581552459926)) (lf 6107619411) (lf 3260753) (lf 1117018059967332404)) (node (node (lf 3154468903) (lf 855785094336987158) (lf 3154468903) (lf 3154468903)) (lf 7181475939) (lf 918834388870463542) (lf 125357748158536))) (node (node (node (lf 221195) (lf 1130494775867523092) (lf 221195) (lf 221195)) (lf 1153027620231151800) (lf 1693419988264583256) (lf 102265050841116)) (node (node (lf 1252047979033059334) (lf 16845832234) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 118760746303684) (lf 3277083) (lf 868392)) (node (node (lf 55528357437477) (lf 855758700152176648) (lf 55528357437477) (lf 55528357437477)) (lf 53332287348809) (lf 3359091) (lf 112162400469046)) (node (node (lf 12550824083) (lf 101165404864538) (lf 12550824083) (lf 12550824083)) (lf 6912794663) (lf 1116998270033264704) (lf 1035951066443415638))))) (node (node (node (node (node (lf 548869) (lf 868438) (lf 548869) (lf 548869)) (node (lf 1499191) (lf 999889283538255904) (lf 1499191) (lf 1499191)) (lf 131407143297191) (lf 1026930675263766600)) (node (node (lf 1663115) (lf 1130514567077117972) (lf 1663115) (lf 1663115)) (lf 5033730115) (lf 1153058410315055288) (lf 8412634117704157593628)) (node (node (lf 12416376981) (lf 138003205521450) (lf 12416376981) (lf 12416376981)) (lf 1663051) (lf 3277089) (lf 11543150636)) (node (node (lf 94569074278532) (lf 891809492369981448) (lf 94569074278532) (lf 94569074278532)) (lf 1549304248956297288) (lf 3424633) (lf 12214550582))) (node (node (node (lf 1335435) (lf 9150621013826612281444) (lf 1335435) (lf 1335435)) (node (lf 9076653868811560468630) (lf 101166210170918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120999977) (lf 136348502523994)) (node (node (lf 1302673) (lf 1130494776270176282) (lf 1302673) (lf 1302673)) (lf 125907840311491) (lf 17249018081) (lf 105557411659816)) (node (node (lf 50031738707987) (lf 1130512370872401982) (lf 50031738707987) (lf 50031738707987)) (lf 6241755149) (lf 3277119) (lf 1008900880974168108)) (node (node (lf 100066766635142) (lf 666609713483513868) (lf 100066766635142) (lf 100066766635142)) (lf 6241869853) (lf 10470088732) (lf 1008908577555562554))) (node (node (node (lf 13221568645) (lf 138001058430984) (lf 13221568645) (lf 13221568645)) (node (lf 12685107373) (lf 7969885243834116915238) (lf 12685107373) (lf 12685107373)) (lf 974899) (lf 136348770959466)) (node (node (lf 11879456909) (lf 138001997414432) (lf 11879456909) (lf 11879456909)) (lf 98531217821735768159698950) (lf 3260681) (lf 109956934729768)) (node (node (lf 86322065875085) (lf 5534653800828964536328) (lf 86322065875085) (lf 86322065875085)) (lf 14966972619) (lf 3260743) (lf 1008918473160097844)) (node (node (lf 90068884532267569981440010) (lf 8191327223218675843084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1843297) (lf 136348770959400) (lf 918844281186779208))) (node (node (node (lf 1122313) (lf 138000521592844) (lf 1122313) (lf 1122313)) (node (lf 105565935583390) (lf 130855172767814) (lf 105565935583390) (lf 105565935583390)) (lf 991349) (lf 918820090991247388)) (node (node (lf 1220629) (lf 138000521805862) (lf 1220629) (lf 1220629)) (lf 4899528713) (lf 3277077) (lf 125351037190184)) (node (node (lf 1297089473536073744) (lf 1071941382836535304) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 14497235140) (lf 3342681) (lf 16643981364)) (node (node (lf 12886352044) (lf 1071965573032230934) (lf 12886352044) (lf 12886352044)) (lf 15504007363) (lf 12214919222) (lf 1117004865827717196)))) (node (node (node (node (lf 548899) (lf 1117015860944044122) (lf 548899) (lf 548899)) (node (lf 65425170161687) (lf 999903577189629984) (lf 65425170161687) (lf 65425170161687)) (lf 1108012517094375590) (lf 1117002668079775816)) (node (node (lf 81000833945388945089052676) (lf 1130493676490096662) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 14161584323) (lf 1007723) (lf 10469720092)) (node (node (lf 12416360585) (lf 138001998282822) (lf 12416360585) (lf 12416360585)) (lf 58829979607107) (lf 3309863) (lf 9150404810258172526636)) (node (node (lf 125355869642884) (lf 7305793433487435923464) (lf 125355869642884) (lf 125355869642884)) (lf 16711885001) (lf 3219847) (lf 125356540198966))) (node (node (node (lf 1597603) (lf 136354877866086) (lf 1597603) (lf 1597603)) (node (lf 16711688377) (lf 101166882275366) (lf 16711688377) (lf 16711688377)) (lf 8120770601) (lf 1035951068926492768)) (node (node (lf 1302663) (lf 1130507970409906202) (lf 1302663) (lf 1302663)) (lf 15369576645) (lf 3162371) (lf 125351036878888)) (node (node (lf 10404369013426299748362) (lf 138004682752062) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 112713499443340) (lf 3440961) (lf 8412724198492798189612)) (node (node (lf 1035927981061849222) (lf 7231790286609372577804) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1826911) (lf 109960223064104) (lf 125356808634426))) (node (node (node (lf 11074183301) (lf 1130514566271811592) (lf 11074183301) (lf 11074183301)) (node (lf 12684992669) (lf 104465416306730) (lf 12684992669) (lf 12684992669)) (lf 111830139851395718072385586) (lf 1138794)) (node (node (lf 1543675923) (lf 16846274592) (lf 1543675923) (lf 1543675923)) (lf 1035937878814244998) (lf 3195149) (lf 1117002666804314152)) (node (node (lf 103364630315148) (lf 7231790284410349322248) (lf 103364630315148) (lf 103364630315148)) (lf 16040845519) (lf 3260747) (lf 704564)) (node (node (lf 164929764360204) (lf 6125012669280108625942) (lf 164929764360204) (lf 164929764360204)) (lf 6510288929) (lf 11543863340) (lf 13422477384))) (node (node (node (lf 9740205152082650513412) (lf 1130514566540247052) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 21475369022) (lf 8191327250706466537534) (lf 21475369022) (lf 21475369022)) (lf 8121147447) (lf 7527091322972686172188)) (node (node (lf 1286293) (lf 1130511269750145062) (lf 1286293) (lf 1286293)) (lf 729161) (lf 3227927) (lf 15033172008)) (node (node (lf 2886000675) (lf 828752500516749320) (lf 2886000675) (lf 2886000675)) (lf 48934106587159) (lf 3318163) (lf 8264979114614571089974)) (node (node (lf 3691421747) (lf 747682203357724698) (lf 3691421747) (lf 3691421747)) (lf 130307497435301) (lf 1008908577555300359) (lf 123158993305676)))) (node (node (node (node (lf 1204357) (lf 136347495776346) (lf 1204357) (lf 1204357)) (node (lf 105015777091735) (lf 101166882258980) (lf 105015777091735) (lf 105015777091735)) (lf 6913040425) (lf 1117004867103031372)) (node (node (lf 7526974222789667537028) (lf 138001058545686) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 15235342531) (lf 208915397509212) (lf 123155772080156)) (node (node (lf 101165137297544) (lf 138003608895582) (lf 101165137297544) (lf 101165137297544)) (lf 113263389532298) (lf 3457325) (lf 8412580083304722071596)) (node (node (lf 56628540153895) (lf 8191264170624869285896) (lf 56628540153895) (lf 56628540153895)) (lf 15101272265) (lf 3441021) (lf 864793389076840506))) (node (node (node (lf 2483101701) (lf 1130485978969063432) (lf 2483101701) (lf 2483101701)) (node (lf 32439015923739) (lf 909828290939273254) (lf 32439015923739) (lf 32439015923739)) (lf 15906676909) (lf 1117015862219309152)) (node (node (lf 1187857) (lf 1130525562596212762) (lf 1187857) (lf 1187857)) (lf 15369543813) (lf 3227907) (lf 1008906378532012072)) (node (node (lf 837756402579759242) (lf 1130514570432561222) (lf 837756402579759242) (lf 837756402579759242)) (lf 1695823) (lf 3178821) (lf 1116987273641803820)) (node (node (lf 2751766537) (lf 8191020978444014092300) (lf 2751766537) (lf 2751766537)) (lf 1576312652513886286) (lf 9328836648) (lf 109964048269376))) (node (node (node (lf 73735) (lf 666609718919331852) (lf 73735) (lf 73735)) (node (lf 34638576148527) (lf 130856380661848) (lf 34638576148527) (lf 34638576148527)) (lf 2023603) (lf 85765396955164)) (node (node (lf 10403094675) (lf 138001058660388) (lf 10403094675) (lf 10403094675)) (lf 4899528773) (lf 3162383) (lf 1008918473160097832)) (node (node (lf 12819095703) (lf 7231799291609604079624) (lf 12819095703) (lf 12819095703)) (lf 794697) (lf 3178833) (lf 1026943867054456884)) (node (node (lf 1062946280693858444) (lf 7305658333195195957270) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 17181712600) (lf 1138740) (lf 9150593976835685220424))) (node (node (node (lf 900799099506311300) (lf 1130488178797658132) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106115691389105) (lf 1071978770393186374) (lf 106115691389105) (lf 106115691389105)) (lf 16712130743) (lf 7527109337371195686940)) (node (node (lf 47832446984211) (lf 1130525563401519142) (lf 47832446984211) (lf 47832446984211)) (lf 110514274869385) (lf 3162395) (lf 15301640232)) (node (node (lf 1017911383462019235) (lf 7305658325498614562824) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 52232641470535) (lf 3457387) (lf 102266795671606)) (node (node (lf 12282388643) (lf 7453232287984164061210) (lf 12282388643) (lf 12282388643)) (lf 1062975421309026468) (lf 12483387450) (lf 7114276950)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (node (lf 105015642742935) (lf 972874287541846052) (lf 105015642742935) (lf 105015642742935)) (lf 991333) (lf 125353654517846)) (node (node (lf 647215) (lf 1130525562327777302) (lf 647215) (lf 647215)) (lf 11953832472922519257092) (lf 2105581) (lf 864785690750451752)) (node (node (lf 118759605043336) (lf 138002266783818) (lf 118759605043336) (lf 118759605043336)) (lf 5167996997) (lf 3473717) (lf 918828887755554860)) (node (node (lf 88859811120682653817520134) (lf 5682263784414951669772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 104576584825608357357961242) (lf 3383707) (lf 112162668904506))) (node (node (node (lf 4630683653) (lf 747672312786239496) (lf 4630683653) (lf 4630683653)) (node (lf 1126004373065261210) (lf 7305766428382346068006) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1958094) (lf 15301959780)) (node (node (lf 2214731785) (lf 16844668960) (lf 2214731785) (lf 2214731785)) (lf 98530627489893313900199942) (lf 3350935) (lf 1116994970222805032)) (node (node (lf 18143888236565) (lf 1130525565817438282) (lf 18143888236565) (lf 18143888236565)) (lf 5302214727) (lf 3342661) (lf 1026926274868150324)) (node (node (lf 58827831894059) (lf 792723703766220812) (lf 58827831894059) (lf 58827831894059)) (lf 15034212510) (lf 125353654517800) (lf 125357211287616))) (node (node (node (lf 1122439) (lf 137998104789004) (lf 1122439) (lf 1122439)) (node (lf 1432179320012849198) (lf 999903583229689918) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1859795) (lf 1026906483658653724)) (node (node (lf 14161207443) (lf 1130514568150859812) (lf 14161207443) (lf 14161207443)) (lf 5973286983) (lf 3293455) (lf 6040502312)) (node (node (lf 53330676293661) (lf 8191029983444245594120) (lf 53330676293661) (lf 53330676293661)) (lf 1728707) (lf 3342673) (lf 15301640244)) (node (node (lf 4228243499) (lf 999900282413105174) (lf 4228243499) (lf 4228243499)) (lf 7181492323) (lf 100064618528822) (lf 126457259802696))) (node (node (node (lf 352267) (lf 137998641741844) (lf 352267) (lf 352267)) (lf 1153027620231151792) (lf 141303956299961) (lf 105563585773596)) (node (node (lf 10256777044238822162438) (lf 138001460477994) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 972888033719779464) (lf 3293467) (lf 16643981352)) (node (node (lf 55528894308389) (lf 891787497708011528) (lf 55528894308389) (lf 55528894308389)) (lf 66526963769431) (lf 3391859) (lf 100061598629942)) (node (node (lf 1387172460461703204) (lf 855785094605422618) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 56631493189671) (lf 12886007872) (lf 123152416637014))))))
set_option maxRecDepth 524288 in
private def p19419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126c24a8165027200ac00b81a7012a025c0e888d10eca05fc415864985660fda0b2c20d0c92193424e87c30f321264128827d027a2d7c43e87ff11ee033c08a8841017e05840b28505161e03ea5afc499093a1f0c3cc825104fa192c22c849b15a208bc418842716bd2dce0f9864b092a1e4c32788a3031e223410688bd034e00ac09d8b7181662dbe21f88ce96db0b8c570c0a115c201aa57bc017008223d60a78138876712545b6808501ae03bc09c416584ae20641d883b315ee05923ffc49907a6224445e88f711ea0dcc1e587fe96db07cc12887c30f322dac41c8b691116192c3c981f30dfa08344538ad1036e22925b5c49d0932043c13e4b69893a1264083827c96cf0e341b44b65887e22820f9c1f30f6508e624e80a7047207925b1c49504ee09920f9c1f30f25148e0428495027604dc24e802b002e035c0c3823983a2053a0f9c1f30eca11ac37e848d0472148c2cf851908b2126c3b281ff02f22d860bf8b5f87e620aa2c3c5890b0d2d76457818f11312d6e0c788ac96b311ac0f882008f8709b43e187b28f3312543e1879896af229c457845d08a212544458227041a1f0c3ba4b5584ee22b23e1c79304a61f0a5a9c1f103fd2d460a9826a831f05440c74b4d810a12545a64b4f810a1254019803510d6220c5a6c0d7028e04e21dfc3bf10712c561a7843e95c701644848903162a2b8a5a5c49502ae085c1354b49818a2caa577c0d715dd2d1e0b8818695bb029c0558adc968b2d145a38859027e21725a3c145028221da5a2c8791146050c42f4b3d822a2cf2558c46b15612d0e059843e96830cdc21f4ab183e22ac259fc11508b62cf60878368967703e406980cf10ed2ce64828aa712052cde2c1850a966b141458bc583098912e625c8b16966701640508b0d01fd2ac60ff8ab104712cc62c784ce9513113c24b8a890af92cbe0258094965b163c2884b2b8106010404a4b29820a0522593c49d0082010c0a644bf8a92028425f84e0964b136c0504b0b961601b2591c0a10582136c590c5830a892c7e02d805d11e12c760b7819c96370a241bc82c6831f02140c74b19954e24e258bc4ef01f12c5606680d315de22a2589c069000603e2588cb0d014112ee25d80a0961f160c2774b0d89de160c26d44bb89761372585c00705812c2603e807f11512c1e2c684ea9607030c4604afd82fe1c1a579c059006e02fc575c06915cb0284570cae109812b8e1bc80fe91b7018c10a81a689fb15e427e483d91b620f416e88dc9247127424d8af315d607540f184b512452b5e1368160896b125413b821504c9078e57588e311f206cc57588e311f205ac02d84b50106078c24a8919121601fc0ee8afd15c609ac133820704ee066c285858315ae136c05a833701412b8e48581dd00fe016c24a815b12862b6c05084db0972142c572820715c52bf606188ce95c72b8c13244bb897613c407c4aeb896a2bcc0e889188a132bac28444ed8b1a142225ac4b501562c0a25ac873119e02ec03d849d12162bf458180af02b6055c0a98943114222e40a5814101a6016456d8af10142077447c81a7040e03e427684b509f204a40df869896072bcc5818495160d2bf65798b03092a2bf4583cae304cd2bf64398af3119e00ac57788b90282242c24e849b03b605c447c81dd00b600bc05d807b0166056c0ab831b128622844a08adb01a60e6c57e4b058b1e13e2581c49d093607620f1caf3092a029c13381e312312c061a383c495ff16342a044b18676017405084d709b612c425c85570a8a0d641d882be95fb04ac05084f90b1e1362579caf312452bc6069805915e12bee24a8267016a09b419b8af982c22bde0508ae10a012bd624a8085026d2b7e56f8141010621ca56bc45d08a20184031822515ad2bce24a891904ee099c05381e495e3135c26c84db096212d425c850109f213bc0b1812b076203ea577c15315852bb607c806909d62bae2c684c095d3140c573c58f09c52b8e13b8922952f021c54b44bd897a143a26fc50f014212f426f418f892a2b8a0c4c1890032063a572c16f03352b8e06d813a95c3163426b4adf827a04fc0a0888910e62b76024809495b70d0c1a08ad992762a9c4a04ad7892a02bc1354ad595a2238a569c06315a305c40d34acf845a1212566c06505160b3a565c01b159300bc0c345918b22125a563c45b158b0abc1b34ac3892a2b06042813a957f0d2c1e24ab19562148a55ec38f0905146e2ca851a95770aac1b34ab98a5e09ba55bc477095208ac2434ab582e600c2138c15f04e12ace07781489563167c28c4aaf840205d624b81750a3911f6233847c8b03160422745698b3e15a211fc495047d2ab62c4851c955710d4159832c95530e2c253848286270a4c1894aa7810e0d14149831a954b0bbc1708992848312541238240954712541204aa180ca0b3254fc547153b15e42784a9b892e15cc0bac5890b2d05ce0b9817508c92a66032834505992a5e1a3831a952b0d3c05a4a938952122a548c47509111ece24a87b28627021c1a28312877f213c1cd885087770efc05983ba951f125c13785930b2a14b2546c3a509220c2c1ce8a8b892e15a4544c59f0b212a1e24883a5039a2a1624b85170af61662541c491074a0c2c1d04a8188ce11bc23e4a7f86be0d840184a7d874612441d8835d073929ee1a983570fd9) (ReplayFast.packedGroup 6 0x16342808b9902e223d40c341af8172064407b823902a602cc0578057011a2dfc26884cf05aa160c2c784ef09b203f4050837903be249c497840705a106460aa80b3087e250a07bc239032205540a980b3015e02ac02b82070a1e23dc49688cd017e242403f81df11c6238401b816d172e2bcc03484c10b1a15042578ba1127e2a9c18d8939005e0a0c14681af002224cc1fd80f705ba0b0a5d0c0b3067e24e44a18b9d880e110a5cbc50f02aa081c0c888f711c606dc470450f8a1e2dbe0c88529816614a2287c0b30a1e2c4e21f8ada8a1f054c02b850f0a8216342608b13006e2dbc5cb88c496df2c4c01b850f0a821634260805716de22fc5cbc0bf036e01a25b7c50f0a8a160c26d80b300ae01fc0ef80a1017e2dba589c50f0a8a160c26d820702a6015c4718b9711b222ec03f81df017e0282287c207047202bc2878b1315a202cc055805700ce237c553831b11ba0a0c1468379107a0afa5cbc8e311a52c4e28782070472054c05980af0156069c017831b119224a4482807f03be2c2e0db8af295ab0de43d248e3815e2b42287c207047202bc02b850f1616238c1fd8b1b15aa101c56888dc95ab081c0578ad491c702cc05781af088605c44714b0b810208e40a980b31626110c040805707f62c6c2038927118e2c2c4814b13925e233c4858b0b83be2bca287c0af00ae069c0d6817107f62c6c12e81b711c5097620381b711b908e60c8815502a6063c02b8891111a226444f80bf1742224c03f81df0142135c26d858d0b0613042a2825d040e228411c850e95db0fec0d4450f8166015c221840707f6226c1738b0a84bb063c44a818f02aa227c5d081531132224c0ef888d017e015c03f80a109ba15e429380a704ba0c2613681ea8473063c0c88891015e2b440db888e832304845af815502a6063c055805708ba114424a8191044e2e94287888d1132227c05f81e117422bb45d182390142216c26b84d9006616342c784cd0966224c0b78309027204f404681bb0eed2bb60c788950a1f2e74287856f817e2302287cb9d174a063c0a9845d08a2064411381550166015c48b88c111f62ebc5cb44c980ae13242b7850f0336002c0028aec8993015c26484f316252e765ce8ba5031e054c22e84510322089c35e4baf8af21e1c5d5c50709e202ac02b849501f203f406683b102722ea609e8162973b029c0f581b1175609b45ce8ba9175b02cc21f890a9757029c05f80b91176192c42f4ba983c22e940aa80b300ae2e5c2bc852704b92e765d2815502a602cc0558057092a231405f88ff172e15e4278850701f205840668b9c974b054c0598ba5041a2e9e21f892e974b054c0c78ad7031e08e442d803302aa227c5d081531132078444680bf00ae2e8c05084d90b1e12cc26b858d0a021304266812116be029c055849500d2064c1848139027a0584046826d03920792184c18f111a02cc055802d019a035c18d801110ea22741848145011d08e60c78155113e2e840a9889903c2223405f80571746028426b858d0a0213045a68875006a01a40d8888f04720eca5d1c07f11252e861a08343113a2a9c44d4b9f83ba23fa5cec13d02712e6e19e80a095af24341068894847304f40c7888f111a2b5c11c4b99814e127424d81db11762b5c0f24b9783ba05bc03f84dd0a1a02840d183fb08862b6c4a14b51892a2d425cac0d300fe08d4106812916f62c3c27d4b9391722e4611a890a971f0c6c488453b8b0614ea2a4c52b0a912e3606388e503be23b45c5c27703d52e2619b8529887e23e227fc5290ade13fa5c3c4d901412e1647d823512192e0e09e8141076621a246dc17111b52d1e0278b46970308d40944b7f80ae02e45bf487b806600d443d8859076622025bfc08d00d62df658b84d096f7034c07c4b79846a07025bbc3a306ba0ec41cf4b75876220725b9c49502a6099a5b2c43f12312d8603f81c0826f021424e849503ca029c06381371586035c0a748f5810a127424a8017009e012c47a451d8a3a1624297827496bf1bf40b281c300ce045c116883108b2126c21784270fc220ac5abc2af07e12cee0ea8aef83b6031c0f54117831e1174228811715de088a597c057017e058407c8b0f0a0922d605381ea914b12642894877818e192a3d9c55f0a5613520e1c7b3038621dc08988ac8fff0a2c16647b3916a126445183d7079e208a34cc8a503a3031c0e881e48a270f5c1dd41c3915612740738149115a05941148699168a0ecc45280c7040e144c45787b30432222c0f28059167622a458481c909e2077c0b6857903851ece0b288ad04521bf44538b570362148e08488388a2722ac24e80e7029222b40b282290d322d141d988a5018e081c10a8217114e222c0f2805b02d62cec0e484f111522c242bc81dd0387144c0e143b38106031c0e88b2e82cb0ecc0b2881908b60da41c688230776201c1d888b683e70f1c1dd41658dfa07cc3d983b316e61e4c0c781650a461e660598b648c9707440f44523831e059424c849d0f861e64128827f0c962b0c01581a71122148c0d9888e82cb126424e87c30f32094413f864b041a0594561802b034e116424d87650a462d84468464d892e16142ca859282cb0834042864b093a12540b2814f0d3204e401581a710fa0514431416582aa029c106818f010a126424e87c30f32094413f864b08b2)) (q (ReplayFast.packedGroup 6 0x2db20cac89310b6223c56e816d032921a602b80fa907b050445f88bb02da072c0e0425981fa14a405380af02e2069c103830904b11ffe07b80fd16120cec02b8b430a52028426e85790a4e136c2c1854509d6029c05782c107f61e8e0d681e5040e09b412c4799803206a234cc4950f521e941cd868f86f22272325c0f71171187607b88a900ae18722a0c8bf01ee22a402b849d10ca052c0a08541121218760ac889316f606e42bfc25302c115061cd868e8a53077c4854525840e069a286c31b120913ee58b855a89d702cc5b2420f83be08d4006800f025e0c3c0e34209841e082454444df954e24fa262c379166512c626b80a081fb02cc21f80fc858708d43d340fd81fa055c16182dd91f2078449742c3818203f40ab82c311f2233c4978943121603dc45c807d00ae2b6c05084d90b1e144427c80b3014e02ac11a816f0382072456f8129025a00341cd8941154e0c5c18d893b063a0a3449a82dd096112de58c893e895f0f341db430d879a1eaa168c4df033903f607e8798858703f40ac8798857b08d43bb41af8b2a15fc22740fd81fa2dc20cfc16f046a06560e481c0832312543c382530f5103f607e819f0a52056c05f80f7016602ac02b8191035e0af428285070b0615e425b84c509de142c26e82c300d206540c988ab122e01f406980a100220d041418b8e858702fc02b8001000603ec16181951736245a161c0bf016602bc02b807105aa23ec48b81dd163a0de41fd82d1121d0af605f816102ce126424a8191040e099424e81af0502056c07b88ab122e04fc1e588810226244a11cc1c915b906be0c8820702b602fc5b18921035e235c12a84c50b0614141e68166835f03dc456807d017e015c5c188fd15e207745cd419181ee064445588ad04ee06ba0c8c0bf00ae034c5bd8b2f09d613c409e81410b1a15e40d784c10a1a09540c882770471095602b81b1006e01a211cc8690766235a0cfc0fd017e03dc02b819f047222bc48680d316f62cbc275813d0282163412a886b098201ac1d9803711b108e611c819f01fa03dc05982bd087e22e215ec1e10166015c5bd84ef0b06149412c843f172108e60cf80f701fa015c45388ed16f613bc2c1852511ca077c11a8258833f03f40cf85288373034c03e81d10251067e07b80bf016602bc02b849d09320834457823900fa034c0cf813d029606e40b0827f0a0a141c2c1857911fe12dc26284ef09ba077407d80a1058601ac00882d5057a0a0c16689268587029c01b864b11b1067e106823901ea095416140fd81ea125413680fd040e09940cf820d0372095411c82c3858600cc01b886b11b20ecc56b42c381ee22bc069807d01ea057405f80b3015e02ac02b849900d613042c684af00220a0c18d83bb12520f5c1438289124a249c17a82cc847305bc47f41b9892a081c132820d017e04f411c81630a0a160c26281b904ab0b5405980af05c60bb449387ff124908e607b8495040e099407a81f302b906e624e80f7029604f424a820704ca083445780f502ba0ebc05f805700d600dc0dc8ad683a313e42c7850303e6058a0cfc26d092a03f4103826501ee1274476825311d62acc07b88a70932125433e813f02be21f43d5811307ad03f613680bf01ee029c02b80fd035e229c03e8b7b09d613c42c68579099a13745c480a103a2234401b88e711d607945c681c9033e218a0e8c0f7114e01f413680bf014e239c1d981e510c60724019819e835f03dc05381af03d622aa0d7c05716f613c42bc850d116a06420cfc1410119064605988fb02de07740d183fb0886246207ec26d01ee12740a58191035e01f424e80f70296015c0d78b7b09d6163426084f10af214340cf81b109de160c27d80d3027a03f40958129073606e448b815b170906e60e888e111a6056c5ca88d8833f02fc0598057099201a40ee8005033e0fec221890a835f02fc07b81af0992077445441af81ee06c411c40fd827a02fc07b8057035e15e4278850716f603f40b188b3078e2a9c1dd88b106f222da0d7c0bf098e06e40d742398d3222aa0dcc4dd093a03dc0a580bf016602ac02b803903722a9c18b832b12620cec48081dd014106e601b81b8835f127407b814b0292015c033806900d606c40d781b991be074448841af809202cc0558aa7062e0c6c195883d01262b220c8c49d01ee052c09e80bf01ea02cc0558057114e01f40698b7b09d613c4277858d0af2160c26084dd09f604a4095819111e62a9c18b832b11e223bc171803900d5064603e845d08a20e6c47b815b044e23b43e18255061a028207bcb6f047205540598191035e2c4c07b41af893201fc04088bf16720de41ea83cd0c3903de5d680c101ee08e40a98057035e000c5a780f903be2c420d7c0c1032203dc11c8153016602bc0558057092a06bc09c802b005a033418d80f909e215e426e85470142077c0d48929125e0fec2038b1b124d06be0dc856f02a606e4287813d032203dc0908b5f00ae028426e82c30af206bc29381bb04be2432287c1df121906e60c881530166015c0dc80c1058602840ef8ba6899f0f341bc87a2858703dc11c8153031e015c22e845109ae136c26e858d0b0615e426084ef00d201ac07c80cf05862eac3c38223045a10be217881a8587217c5a68878837304f40908b5f00ae022405c81af039206e40e580a109ae) (ReplayFast.packedGroup 6 0x235e19d807d00ae235c05088dd83be23660f088e491af0d2419d84d909b6163c2c184f90a8a2344091823891a702c422e845104b2040c086822084b301f406680d5025e04ac11a825891a3026c03e800d051204bc11a8904917710fc3cf41c581422c3407d409b813603dc0e283c4916b01ac00382be915b087c135489f810e0c6a0e2c1c50136223e1a7879e90fb099c13b88fc838b03040e2487580c602d20e2c09b01ee2c040e2486f85da0d6241ac08706360a340118317093620d405a41c5813603dc0e28337078907160e2809b01ee21861e2879986960d3c49d41c7815207a20e2c09b038e21d4031886103be01f402b80a109b6160c2a284d90b1e144426b858d0aae08d404d80f7092a049c43783fb063a0c2c19187990be607141e281c901520d3c04c8872838f026c0e38875962a25020e3c86103be01f402b80a109b2163c28884d70b1a155c11a809b01ee21bc18581c7078a05bc1a788f890df0b8c0f9835890c3026c286890a8f870834264469983c2239a286c0f704b70d3c1e2409b8136096c4a144e181ee1254270826684b71a6404d850d0f3e01f411a80c103be246456d8057014213742bc852704be096c103826d00c6127424d81eb018e2b440ed81e68a1b026c3cf809b0a1a1a6403e82350f8520d606383348f87030447c81df08a22a9c22c841315b6015c05084dd0af2149c24a87b104be065c360479f924624ba34cc09b1215192e05481ea8a1b0e6c04d8940861b08d424c849507aa0c3446444df923e09dc488409b84ba026c21f41278672015c14481268473015c093c2e30581026e04d893f069a24e411c892d1212125407b826b05c6026c49f82890672015c26f812689c309dc49044df840e24fc19c80c100fa015c2a285470b0615e426d84f10142077447b821f16f606e211cc09b069a24e417182890672030403e80571212077c0aec0a109b6160c2a281278582048e1fd843a813710fc093809b07360d341a4893704721a6204dc25d0246077c26f839b024e01f402b81b901a6030419e80a109b2136c2c7858309f214442a28129087e0cf405680b101520d3449b82e302ba026c0e041238736241409180870692008c18d44df80c2049c09181df04ba10fc03e839b0182015c19e80a109b6160c2a284d90b1e144427c84d70b1a130403080ad01520d3449b82e302ba070404d8129095f000c035415d80ae05a4007816f05822bb4479409b827a126c0e4815d012a026c026832c82bb126c24a833110de022c3cf4127824a049c257815d113e03dc24a84df125a09ac133820704da2cbc466415d84ba05741cd84af024e049407b8495037224a41358267040e09b459788c882bb0e6c11a815d003a008c058850c895f12bc26f892d1696248226fc235121112be030815d073608e412ec349087d08e64948b4b123d057611a8123873603dc24d8905010e0d2418b831b051a0cd405a80c711f503de06080f681fb125456a40f781fa03dc0598239024622c45ce864a82472d0c0ae815b024612545d684eb125d0826003806a82bb03f40ae8b43016608e4491825c82bb2d0c07e823909be048c07b8b0900ae028449184dd0af215b426c858f0a2213e4584815d041204b42578235125d12be26e85790ada12bc45f4209814e13841044541892a13ae11a87a889c3233c4978adf046a0724097800b0381082645f825912120edc0af8b690f75074627080a08373227c1cd889c824708e407e80b310c2056c0ac812309d607445ce892f046a22840dc88ce83a305640ad823901ee2c2446381d1041113ae4818b9d1215097612e81df124e2e74497425d91fe240c5ce85288413226c481892701a62e02091c123168608e419c8ad8824721840ac815b04ba048c0cac529125d048e430815b02b2097409e80f71612015c05084d709b2136c2c6858f0b06140428884ef0a82233c09183a7024a04f40ac815b047213ac07b8b0900ae04fc0a0819510d22dec1ae83bb078e059c103848d106a24bc56c87c3086208220cac87510b60ecc0ca454181ee2c2402b80a109b6160c27784d70b1a140411c84eb11fe2ce445f88930a820ecc58588d284bb04f411c84eb01ee03f458480b308862e74463889b1206249c0a081df10da0ecc12e8af311b9137e059843f15b624e45d084de90c308e45a1883d92860e6c56c47ff924e24b4553839b12511fe659c839b121108e65a18923047118761bc87f8847308e45a1892e847308e430e43b9892a1ea411a889312120de41dc461d9686192a11cc0f716120cec02b8b430a52028426e85790ada136c2c184ef09ae16342808239107a22fc3ff861d095f12bc484483d847203dc584833b00ae2d0c29480a109b2163c28884f909d6029c11a8129001607040e481e88fff08e407b8b090676015c5a185290142136c2c184ef09ae16342ab8501016602ac45f82e30c3a24241cd83cd120a0d6418e831684b322fc09f887e847308e407b8b090676015c5a18529014213642c7851109f2096411a812f001a002c0e081c905c61ffa12cc13d01ee2c2419d8057168614a405084d70b1a130427588bf05c6050443283b311a600dc0354239827a03dc584833b00ae2d0c29480a109ba15e429384d90b1e1444275812504b220f443e8005006e21ec46988610472070243ec0f716120cec02b8b430a52))) (q (q (ReplayFast.packedGroup 6 0xd34494892d124e0a2427041e383c610fa161c49b010a020c043885d0662083c45941e383c6002c1a68337016202b406080f700ae125448188b100fe077c0c7813b0142226c06684db0b0613bc07c8525041a23c20f1c00b069e0d2416181e3116624fc0c7861d1139078e262834f066e02c405680c101ee015c24a81e3031e04ec01580cd03520fec09381910a8e077c2bc8909112613c425b41e380160cdc06088a903be078a262c00b069e0d2419b80ad018203dc24a854b11e62414459893f03c201fc262454b866e2374286c0c103c50b0e060800b01ee127424a82c3115e021457a813b003e035c187800b16ba22bc5a78b5f00ae0cdc1a4834f069a24a4496850d124d15160428af50276007c06b830f8a9602d2161c0c1087e0d3c1a68349066e02c405682c303be01fc02b80a109b6160c277830f0a8a149600580f700ae1254458818f0276226c01580cd0a4a03e22a2c00b01ee015c24a81e3116624fc0c7813b113a033425b430f858601fc0ef833700ae028426c858f09660d341a480ad0a8a01fc0058b5f01ee015c24a88b111e224dc09d816f061e033406b8011006a22122a2c00b069e0d2419b80ad01ee12540f188b3127e23cc262c18f0276227406684b5841a1312161c00b01ee127424a80c1058622a425a808515ea04ec06b854510ea152e063814e8a8b002c454818f1126125404280f70276035c43f803516be015c1a4834f069a241448489030a1b0c3c270c2e306f201ac15f83b995fe1302161c43f01820d241a688e5120624140f0833703c7048c0c8c057010212fc093400b8182002a083c1910f75026e55384128017002c19d83390586143456c400f846a08343b6400b8136003c005890f069a10fa007c00f0137248c04d800b020d003e21f809b0016003c4918107892a2e143d4400f86920d3c00782e30016026c07b8057092a041c1358207042a087c0f183b909be1fdc0df87a087730b8c03e80570142136c2c1854509de138449083b90d1d137e48b83791129078e15d8909120a224c1448ae306f213d42a482be801f003c0f184df0016026c2a0890c89bf242c007c00b001e137c293c1dd11cd137e07b8495020e099c1a484df077301f402b83b90141003e47d800b81ee003c00584b5866e0cec19c8ad9173a20d449b43b7879a1892005c3b704a2002c45d43b780160edc21f80f7078a250a1dbc07d00ae12d40ca80a10f3e13742bc856d01360eda25ac00b087d083e19186128017003c00584b5041e248c1a6891c841f002c107892289c30afc006828901fe2272107c00b001e12d41a789210016003c07b849504d6087c1a7809b00fa015c10784e1014213ac0df881889d712543d444e18692002c00780f7092a09ac10f805709b6160c27783b9113a034c25bc37901f50ee626d85830a8a0ee2107c49907aa22fc44983cd06f21fd2005c20f0f3e083c0ca807d00ae028426e85790ada002c04d8495076e13ac484834b12050ede24a87a9076e08d41e688be8017083c3cf800f041e065403e8057014213742bc852709b6160c2a284d90b1e144427c80a900c6026c4858235025e0034005823903820fec0e487a2841f026c24a834d020e083c49344af89320b761e6886c820f0d241a7807d00ae0b7408380a1062f23140ef88be85bb026c03e805709320f5408380a110220f3449681df1211041e09184db0b06151426c858f09f2049c11c88d11251003e07b800f066e0cec1e282c2801f003c08380f7078a0c5c24c83d505ba138218bc0f7092a099c13b88c285bb026c166400f801e248c08342cd879a2042007c107069a125407b826704ee2474083849501ee099c13b88eb020e01f400781dd092a03dc43e400f81ee1254135820700ae028426d85830a8a142c0918239001e068a0cfc3ad1511041e0cf810701ee223c1e2419f833e0cdc19d8339087e2b620cfc10701ee067c1e24209810e0c5a0cfc107069e0b740cf82e30f31067e1a7807d00ae028426c858f09f2135c2c684c1013612bc4854107820e067c161820911750b0e19e8339096d08260cf8107087e0b7449d807d00ae028404d849504120b3427584dd0af215b426c858f0a96026c03e82c2859b0b5403282830599082626c858f09f2135c2c684c1013601f402b820910e612be11a84af025d21ce26e85790ada13642c7854b013601f448483b70fa60f2459c890706220bd418f8900833f041c0cf8927069a1e7a190c32115110b0e48483b706a20c4459c419f820e015c04d819f066e01f416e80a1058612641ab886d87aa2042161c20909b2163c2a584f9066e02a4056809b00fa2b644858311046a0c7418f8323025a24d4439813d009a025a104c4d70b1a1304104420f8f5208d4481419f866e01f41a4834d126e23c40f080a109b2163c27c85110a96067c1078310833f078405480ad00fa0c7418f8323126221b40268903033e0262107c20f1205041e083843f0f3e041c21f849907aa026c24a8943119e242c1e682c28413015c1044107820e23b43cf833b00fa015c1a4892904b20ee6091812684b315142c184db173e0282083c2e3067601f402b88d705ba028426b84d90b1a163c26084f9077202c404d812101ee015c24e845d08a209640818221020e01ac0a4803710f50ee603e8057014213742bc856d01360ee245ac0571169) (ReplayFast.packedGroup 6 0x1e7c58a827f918a24b412cc39b095d083e1e38166825b003c096891883831264460891707360b72096cb43001e04b448841b989ba02820b0c00b108904b6096800f11cd04b600781610d32083c12d80c500b601f447d823502de099c26c858f09f214440e081c91656096409e812d0252034c0dc426786722c0c0504259818a12745948b2a841f126424e800f04fe126c198814b04b6127424d81d9093212541ea88fb046a0c3c1cd86790f3a1e9c3cb87130116057c42f41618016210c11a825b04b1003e0078161168622e20b0c161096a1e7a0b0c45d08a20584479820f044e22741068905092a0af2107c16100160c6c42741c385ee0d9a0b0c00f02c2117422882cd044e12d40e1828104ce0edc11a845908a2102c24d849511f222841068773041e0cb420d82f70ed1058622e8451059a089c25a81c30576058411a82c3097105864728893041a058225cc495107a1db21dfc00b077e150442142cd801e0564053849d09320b3408484b784fa07aa166c49907aa002c1df8851059a20ea25acb43001d104e08a8512876f029c057800b0932210c02083b5877601dc1cbc39707ad099e24e849b092a0cc40a583b5046a083c1db820d117a099c43143b7892a2234133885a876b22fc472886511260c8c0a0820d0cdd0c3e24a8871119a099e0a083230ced096624c83d5001612541df885110760f343d3420f892a1dd43b6830b0ed5070e00780b3087e1e7c00780b3087e250400780b3087e114422e81c3044e114422c8413092a23e4450893b172608341fe87728387003c059843f02b203f61da890a801f03f400788b90386083c3cf845d08a2089c24a823504b223cc44e820d0eed096615d845d08a2089c12c8266858715041cd81b9041a23da133c235092a1db41cd88611285083e007879f0386003c45c845d08a203f41138235041e096647c820d1141083e2288459082612543b988f907fa24ea0e1c00f121505863fc8786801f117422880fd044e002c24d800f038622bc4598839114e222c02f80c9041a05841a680b501060c3c1614161914e222c1068b151162143445b400f81fa058412c806505760d3455f845d08a2089c24d800f019202d4041833104ce24a43ff820f10d5099e24a82350bb217b42f985eb03720c2c10688f284b311742288227022e2c2458f843f162a0cdc133892911da249c496889905120de41cd877f0dbe065c16381bf04b1099e58a843f046a0cdc58f84eb03720edc06988f3126e24fc13384b4876f0cdc1cd81b911ee2334069820d018612ea007c45d08a2089c0058495108220dc42483bf001d058622e8451044e002c24d884311fe2414472889300be03241068161069a02d404185e30bc20c3e198830b0bb905864498b15120624241bc839b0efd03f60b080fd11720c3c3cf8941078a0ed60f189428637042448f430f81fa2c240b08281061e2afc08b879f046a2c7c19b80a911f2233c0b780c3014213642c784f90a2207040e48adf025203440828888861f0c3c494830d127d0c3e4a1839b0a821e7a140c00b10a503f608b82811146030c07e843e850310fc0b08117069e03f40df826703c6030c4664267818623220f1c235073613aa0dfc0c31189064600580c310750586485800b10860324454890500c2045c24c88bf018603f412d80b507aa24241cd83b6822f045c0ef81dd11d9045e46c88fe81fb0d3458f834f066e2c2405080fd0c9612641a7800b093a09f4291800b022e04244244117801608d408483bf09d503f626e85790ada13642c784f9066e23fc48288a91206242445f839b079a0ed41b888d3120d03de2bc84e68017030407e816101ee1254135821f042a064424a800b01ee03f41358067022d002e0058b5f061e22a40df843f1146222c24c8495069e0d3445b83d5099e22c20c8c0fd02c203dc24a826b042a099c24e849903220a0424a808501ee04ec066802b15ea04f407e826b043e081c133826d00c6015c27084c501520cdc03f8afb014212e4446416181fa1174228816103c6063c2b78b7316a209dc11241e3817e002c451416181fa03dc22e8451092a0584133826b04da081c0c88085031e2bd409d8225027a033413b85270989064624a80fd01ee099c0058b551155058607e89231682064424a808501ee04ec0668af5027a063c07e805704ce09ac1368207098a01fc05084d709b616342c1850109de058407c888c832312dc07e800b01ee1174228849504ce09ac13b8b5b044903f60f1890d03c6064412e830715b2021c07b84950a4a0c3c57a813b005a035c18d8319068e04f40058b5f122e225426f888111f603f401a807f05c606ec5bf87250126219a292c18f061d14361bc87808973015c25c41918322078c48c4191887e078c1a6890f03c6125405680f7096e04ec015850f01ae02c428681a907f60642287c50f11f514360f18911066e078c34c850c896f002c45541e383c61e7c0f184b701ee0c3c270c49d092a1512262c893165e22fa25bc0ad03c603dc24a830f0276035c25b44b9834e136c10384b8896f14a4060833700ae242c03f80a109ae163426080c100ae222401a82f300d5064617180c1066e015c0c88905110e01fc01a8ae0861f002c45c41e3801603dc24e84950182078c457808515ea04ec00f80d7061e002c5ae88af169e015c19b8349069e)) (q (ReplayFast.packedGroup 6 0x13404b425f846a097a272c28905ce0b04271c3b900d903fe02c837907aa2a7c07f44e1877201aa26fc041012d12ce0a880db02650a5e054843e811b0234259816284ab0a5c14a846482d705ac12a85090335137601982ed064a01ac26dcb7d011d13661d1824289af08d409444cf84d207d455144c582b62a5225cc3cf06b112de14282be896b035408144b39662140a258c34f088112be145849d86962a8224cc325011d125e0ff851b0a5a09ba246c3cf02c511761458aa088a30bc4038444f86f203fa148c29102c510ce145811688630a1416041d7869a02d20e9c1d70946074a20dca9b076d0a46148850488271344148c31b01d10a3e148828f08c90b4602d82d087db030443743d586822c6a03dc07b16fd08e619d823887a7124c558406d80ae01b2034c05700d101be02b806e80d7015c035407180ae01c21dfc48f08650e76248839c876f11a41f6412980fa04a20cdc05b033504ae03e812a825f01f409742c180ba0b02046c07b01190afe02e82be858f017416342c580ba0b120d1c05b0345067602d819c8343016c0d040ff80b203fa07dc05901f50c460408310811f01ec047420388d6080a100c46b04010816235820483ff11ac0ff43a189220e821cfc491073d0ed62c4858086df16242b942678b2a099a190c5830ac50c6e2c184e48633163425843178a6a14ca18ac5350a410c3e2b8856a861b15c42aa42dd8af615da169c57b0aa508f62cf823c859f14ac2b342cd8a56157a161c52b0a7d0af62bc8564857715e428340118b1e004213fc58f0a7109f62ce849684f7166c24b42678b26125a12cc599092d090e2cb8496847b15f422740118966004211dc0d301f3016407c422388d62d4a108c49116ed082e23a8abc8133020c04c41a780c6069a0f1c087062906fe04383188357018c0d541a980c606a20d6c0630359065624a823c8207018408140978106025a04ac083012901de02f807683231254121418f892a08ea09ac085026904ce04281328273021409c416580ca0b3a0b0c293153104ee261858f09c603a209bc07d01a204fc094412d8a3e048e2bd8516823710e4196411780ca0b4a083c52b0aa1003e2c684f68017002c007891e8143007c091400f8016246c00780a1001603f408d819100be048422e8451031e088c0b28499093a09ec042849b092a041c09b8ac30272029c0aa81a702e2075404c814f0222045c09688c2826f017c091c02b034d046e007819100be002c0c7849b026e029c03b813b169a048c08d413b89360cc209bc00f0322017c005818f010a127424d849515ea04ec06b814f0236031403b812385f60cb2005c0a112220284005850f001e05840878115022e01640918155025a21e446588cd019e0dcc09b412d89320f4c48981e3122d048e00780a10a1e045c02c8085092a04ec0668339024604b409bc0fb09e215e426e8136825b232c1b988a51199048e0508161022e003c24e8af5029e031424a80850276033401580810142143c0c7891900c605a405a81a7121e0d3c10384df01862cca08bc0a1022e003a005c00b02462cfc42441238016116c0918b3d109d048e00780a102c2043c0c781230d32045c09b812d019e220209bc08104cd04b626d858309de03e410688e6822f063c44a40a18142003c08b891b0016212403180c9025a069c015879f16862b0a08bc0a100c6003c0c7849d08ba114424c849b022e09f4111813715a22bba08bc00f0142018c0df81a700562b0c0aa818f022e029c08a80b3092a021409c849907aa0654464889d127a24fc0f1c3cb06e620020cac13d031e10fc0ca88a100b207ac13688cf067202040618af8837f045c0aec0c90259045e050800f0016213c08b8852825b08a40f541178102018c042849502d204b41fd8443035202cc015813a81fb002c42340a1801e03f4494800b1092064402f80c900ee0b5404088c502422d74476818f02461174228822702ca045c47f8431037e0ce405084d709b616342c1855709de246c19c800b109220cc246810f022a220c49580cf079e03e407d8359041608441b78320820f057408341c1819207aa0c8c043010a127424a8af682bb0c2c44b81910ef903f600780fd0192127424c815d096d064610688ea82bb2cfc07e412380b2016c44840fd831e002c420884f106e078410688530102016c00581910672028426d85830a16048c0d1816f1085003e07e88b3001e22e40b488b105120cfc45788a903be2c2417088a300ba030c0ae40fd838203f448641c181fa244400780fd02c20704485823504b2078c13f8281814e02a41e2427f8932078c03183b483c723ec0f1891684b3126c24a804300822c9c0238b45066619e433d830b0ced070607e843f069e070207ec25901fa0a04064849d093207ac209827c84b32c5407e412d8016210c0c8884d03be0ce402e828905c22c8a07ec0fd04fe24a207ec0fd127e0c3448240fd81fa003c1df80c903d609645a0816905760af4096425983be0c5c12c8908857b030c45f81e311990aee24c83d5092a01744818939118e08d41e685ee82d30d345ce412d9612028426c858f0a22135c2c68557093a126413e812d01922c24031849b087e07a405681c903b6010403b8b6b04520b540a481a7012e05a418e8b79117e24241e68358825b018c1148ad0801f003c455812d1252) (q (ReplayFast.packedGroup 6 0x4c40a6479d88de1e023ccc0b304d1140e15a85028ebb119c234875c8f2f0464308460d823218323bfc46d0d991df601180b1113d0ab615685928eef054406d813484e30944138477387c21dca3bac22b034e10323b9c47508111db655682048ed714640ff451d8a3a15da0d1c1a302391da61ab87e08e2706141fb46cd86fe13c2046c0bb0119176606085d88d9702fc0b144e38182138a12fc1df04bd1ac62308190893302f424c44dd817a13721eac05d07a901ee019807a878305541e046af82aa04d22ddc03b0b751a66117857282af055c456468f82b609a22ccc0410b3115c624a85708cf70d2c275467981ce0daa33bc1f50441121e24f836708aa121a337c171035519b6230840e896b118c11241a3896a047a0b7c16f03451936210864c8ccb11e41f084088cc7106421586cc8caf0bcc55246558c9a1f6c21586ca8c9b10b421486f48c6b038c56044df818a137a312c155026518861f480308c3709ac134824515450f061a383c08c0f181c30d866302fe199230dc17b02fa19b2303c6550cbe060432b4509853e14241ac411982320e3430341198232039c2cb460786ae18e22fcc37901f516ee0a280bb011d161601d80bb0b090ebe1f8838188be0daa08cc3810232019402f83af0c16262a1d7c119075e16ea1c0c2ed07010ebe08983ae8703019408c82e314c20ebc08989cc82330ebc1b285f90232018402f838d05c6252c1c0894c8bf3181c032805f0bf1181e1b283ae8c070c5410245eb88da11f21d7c11905e617ac032805f075e01844c9895907920dcc1e8861a8bd70b8c3014381879a0de430d42d182de0b4208cc1190702181c2f583d682d706c40b545eb89560b8c03285eb05e2294a303c3810c07019402f8aa487030e3408cc38102320d9430182e300be181c305c2d71311181e1c0811302310e0630182e3016202bc02f838107862662301c60b0232181c3018065022616d2305c1190c0e019402f81131315181e05880af00ca0e041de8a728c070d5c2d986350c060462302c44704010e061ab85b3070218d2301c60307030e0430d460386ca019402f82f313250466032805f023217e6179895082330b8c02f806102320e3402f860b12a5178e1f083f2882307843e1440d8822114c2064585828a177a049c43901260cd228dc5850a3607fa2efc413011d176e2da898a8b670e4c2d945d1807201ac150827f098516ee03285bb05c60bb44e645bb80ca017c4a882d7129d16d617182ed14c108ae23b822b0ae516ce30585b500ca018c02f8999149629cc17181b500ca017c2d985ba8b6b019402f85d10b7616d41be85b38b5e0bfc15583550b651746032806300c217442548ab7045e182c51d848714ca277c23a85da8ba31744030805f045a04722e8c06500be0c0c2e845db86ea177a24bc1ef092d174630180a500ca017c2e882df05e207ac4c345d18bc617e42e886050bb6181c1e781ef02fe14740ff46098a5a09d22f1c2ef0bb6065c30484750bc5180e032805f0606188405880af00ca018c30183bd1491180e05880af00c601843018375077a276a310c06500c6017c16f82f112ed1876142829e8c27130c13f829e8bbf18842ef81970b69182e05880af078517ce52683fd14ed17be21f84108a47093c29145eb814a07aa2f1c06500c617761f0840e8bb3131c2a382e3116917060fa8247032916e614282d9057d16c619585a1851a078a2cfc0d1028604aa2cec249094904be1cd812e8b370a6c23241a383ba068a2ccc0c500ed149612285248b2f018402f81188b2b0e3c55d459387c20fc21efc49f06690efe1ef83be8adf11ac2b745898c8210742e342798b1209e421584190b8109e62c485cb04f210b420e86410c160e6454945898b1211d42c7c6530b1b10ac2e54589849a163420f842b085216fc2c485b08b1b09e42b9824d0b8e108c216863d0c1e162621b858387c22d5a2b9c4a90726121a180c2af060109362fb85cf049a16a413c862d024a15cc04289fc8b030f6c2348a888adb009c0d342798ae208bc329856d04f210ac2d5457b84020c542c5847c84f309e4215841f0b7d09e62bd8279049615f621b84a48af7092c2afc08303b2074c21b855e8af30e241b3457783de08022b6c22f0ca615b421585ac8adf05d4111456d845e194c126856d0aee049421585b88adb072400a80270af615bc2bc81870ad915ee0e480a3010a07a44fd4579810602140e589bc8aef10ac2d045738376193a2b8c0ab010e09ac005456f839215522b6c08513d90936126814a8ad7108c2e3456781560094081456583b2158e05181ea89cb0cfc272455f802a009c0c6414b810602140a54555814607a22a9c04d013115460b881a88a97034c0e2454587ba0eda2a0c0b50a7f021455144e189c20afa271c33b05c6138c162453980660c8c0474535807e03a2008c0110985071602c81c48a67014c018452f87ce11e4232452b82a2036c081452984a2063a293caad0a5d149613081f5031d148e049814e8a43148435884230eb91486215841f0d5d147e25484a48267035c099451785560db2289c3670a23117c1f8450f8906114c1f9450d83de0c540ff450b855e0db2284c27f0ab1141e2c2847c8a0703cc1b544f987ca0f8c01844f781de0da2222c27d088a11f2278c64d08f913be00b818689d70a2c17a8aa089cf) (ReplayFast.packedGroup 6 0x1d3a1dbc211084e1ba21a8c4690302090c1b78aad040a07fc073844b076e0daa108c75506a2048433583a3092211a42c88569042220223a6c29d06d91d0e33584690ec61d341d8835d151a1d2433b83570e851d56335881a8e671ecc1ac472d8302111a383c4270d5906be23781ae8a3311cc400439f873e1462335c7070cd6024440e47078cd6108c3774471830211c235ac1ef08e60ed2238c4710e0d19ae33586a98122112439981211006204c10883a3061e09ec235875e876f0a741db466b88d21ccc09084490cd61c94354872c8cd71d541d1866b10320604077884707ba0a7435a83b68eab11a422482430b222ab42b487690eaa08443a7476983021eec3b482110f0211dc116842109120e643e747698f0e11dc116842109120e643e946a987461aa23a0c0ef07260da2399c24915651b36248848f0e511ad61b788428d532a2c108467785560e822cdc3490b36227a0ebc06503ad095612a81168c0b10ac35a4209868e08222cecae70a850e7e2b4839e8b270e642bbc22f152515d61168488832b09a40ca4531891e20c2297c34703c5147e0f783be89e30f841fa4449891e14c2223c2dd062a07fc224844709e10cc604180870661144e222818e8123024428982af05661d6c1aa83570e81144e42385128a2b0d9c24f85108a270e840488767095b10a421586a8894b10d407783ae892b0f241e78a0e891728341e68a6e888b07ec0fe8030877f11ac557435184922a8a16ec58b0889051e2c885691505048e1c9822f0915024616e809105660abc3ff81230fd20d443e9412388d6051c1aa82b30fc9024604881230ffe0efc423881a877f09241df4147892216442b48249028d0efe2358495055b12442c88569028f08440908ab28247048c555409181220abc159835508521f32048c14701221ffc1df82ad092b0d543f242ad891e0a6a048c43502460ccc2528147091e11ac1218587012211b415640918c4602440418435092912960488083086a0e8c3158495892a0fc20a3c76910320e8c298846b0486161c0a383550fe1051e23d8435028e12b429287930559125e254820a877f0dec40743a181de0e441b642dd85ba0acc15787ef06a61f6216ec823091e2044091846b049220041ae8aab0ffe1fbc12c827d0b220c2c16e83150ad20e841df8121103e0f841fa8179154607b40ff426184c219da24ac45f07ca0f8c3cf836a88fb05ec0ff42ad88fa0dec289425d834a080e207840b04030d345504173886a0ab20a3c4350b39048e0918aa7100e123c2358307028e05cc10483490ee61ffc24a4173849205ca0a3c80702460804124848f08d60c1c101827d0b220c542b4814714fa206c3c3846f0d99051e0a381bf05320a341b580e70aee1e020a3c249086a0acc0a383f702f21eec3c04201954e0924247846b060e080412e87730406125612c859105ba15a41df881514fa2012100c5250492123c2358495060e12b42528435037e0a64146852f1082096416e8605077e20ba091c807024614945538249091e11ac24a8307092e096416e82010a3e10d410481bf069200bc3ba8844840311ac247827d062a20943c6846f03de13c4100837b01ce10a428587d8892f0924101c7ff02e710d4159814707e105360b98186828f117c0a341238e661ef43fb814d091e11ac13e83150f761e34247846b0b2215a413e831504920c1c0fa81231546080c090844d074220420a6c7bd0fee1df44248497109a039c079876d04a2092418385150aea073c1df8089031e07ec0a687ff103e10d42c9484d90862ab43dd878c892f125c3c64849849207d4091818f04a21db455c48478726203a091c1f50492063c1248251024521161df881e8247039c0a780890246073a421c2490a2a073c044814e908312b425284350ffd14c624888188247048c298826e907b0e64548483982f61eea3d4c46f0f51182613386088ed30abc3b448079046206441c849108d60c1c403479388de1e4a403c27b061e29f4403483b86fe201a41cc3a310310a6e23687a8828f0acc1b584350efa11841f2829b1546227c06b80b3028e04d241bc0490129203e077836c8d4306040bf86a08fcf1f9c1d283a30fd91f9e40783a90fcd20d6077836a8ea30cac1b6469588f20fa4232468d8d1a203c1d386948d1b0e8c1d5868c8cd71d541d1875a828f021c2818031051a0cd40a3836a8cd319a433583a70ea119a61d183ab0cd11ffe3ff83a307521fa2419c46709e11ffe3f783a510211e861d1865a829b09240a687a08c0b119c1218aad06ce0dac1bd80e70c0a1ea233ccaad06de080c33c83b68ff3039c2bb47f78e6605ec377469782f61baa33cc29d0cf11a1e34b83a907561a1a3a3c3ad0cb91a5e3f583ad0d211a2634487ef075a1a5a344c3a907561a22333c6670e8e0eb4335466787520eac33347f588d614323edc457081d19de11486768f4f0e8c3d3469f83ea0642283c18102fe1a7a0d7c1ef035e141a351c1430651133e09a84cf047d11c60bf86a2847b07bc238823c8f87060428dc51b1501167624a859c8f7707bc0ff459b8532166a301c60304f91436286827c84e70c5c0af8247031e094413947a988d613c2297c49503ea14ba267c135099d1e9e0f7835d1511146e0f7851a8f4702a444f47a1810e29fc1b38369051a1e7e0768030829b021c14683650062))))) (q (q (q (ReplayFast.packedGroup 6 0xe62287c24b0c010e660518015004e01dc1cc81870a1d0936125854d0bf9092e04185ad049a10dc12581d88a9b171c2f2826d0a9e17d4129854c8a9f007405580ad014613fc2b880850322170c118846308ae05342c5454d84da007405580ad014613fc16386410462165a163c0a3003a02ac05684ff087e1032011c023058e15aa242c4570cd90b6e04281910d621f6a163c0ad0156007405184ff090a0b1c16d448588ea0b6a011c0230ad60f5623b80a3002a01dc1cc85748047008c16dc5bf0c8904660568441023108d611a85f68233009c0d5897880471bc408c83fb0d2e021c3248023132e0de42db84230c3d008e042899b0046259a163c0ad0bdd04663788118831705040b141198316046405680ab004a040c23c821f0bdd062e1fd8697010e020c0428955128e257c4ad839b06860a240c583110a9a153c59084fd058e0b042cf837105b6252c4ae836512ad062e043895b01060c8c4a341198ad6046423a80ad0ada17ba011c0d306f2008c1ea411988ea028c0418015004e0214115869f045a121424f84a103d607640c5811912fa0054013818d010a18fc2fb85cb0bae05fc4b0823512d516b604285ac8b870214123823e8b5b091411f41198106074c08c84230c7617340dd85f08233170c08c81bb0b5915ae2b5863c8de302b405583c48d4308d44c64697815a10fc4ca45bf882a10742df4649815a10fa321c38f0a2d18e621a83f087030acc1c086488a4703bc291462b886e0adc38941db83b6031c04b462387ca060c3244611891e20ca2ffc6ad0eae05f438245e78d421a5c397444b889607fa1dcc3b90149176657f85368bab03042ec40c5818a0c0a02ac03f00a916e61f085b3886a0acc1f845ab886e0fca289c2b306cd008601780270042006412485128523033c1484099808202622d3c05106cd165e52d83fd146106860f081a08b17285c0d98a2e8a3b162c28e86f5082a1bea2c5c42b083e1064378457b8af61cec0bd870a8af705fc0be8700829b01140a6451d8846107441344ff8ada02d226ac03700d512e606980fa892b0a0405a448d86ea0e12245c03300d50b0e16184d484e301140c68187086e0fc2114c0c30919089e24a848a83db0d14149811683330b7c25c4197851a14ba08cc08303a616aa058c37309fd02be1a185b8814b0cfc14482be80ab0a1416c829e8027004c08c83910c21008e2a38a9d01f5004e2cb80130baa008c311805501ce18e4031806101de169c052865108da15ec2f581ed03de162c2f383170452089c13885fe814b18e434c822d0bfe179c0af851c80ab18e4032806106fe19442d9837306e20f2c4e8402380c2017c08e4013832e18ac05880af07861154052806500c6018402f80550046007c009879705aa0e4455d8a4b13d2266453984f703c6025c09a8a79138e280c0408289067e00cc05c806b09822bfc58383190582066411d4197832e18e41bf8622832f01940318061023219442d9847708ea179c308838f0c461c6c32185c9032e1c3c4ec471b80ca018c1bc83730c8617240cb8a4680230044036470f86e2275a254c4070351048e25481228c9310d432446c1886e1b02386c46b0eb912ee02c84ba8bb30bb401c806a89c317641718a9d10d2003400184e08e130e9412143338106021c199470788aa115c0724099818a0262366c3e305520fc2232c40508c91b1623c840e8d830f940c183f28d531aa43e24131806204c411f41cd8376073235ec2a906be0daa24cc03d093113be01584ee89ff033c07d42998532078a26bc38d06d9097e06884d709fe097a2a5c3790a951aa63da82530f2907e623c81f908c919e601a806a8cd71af436082530d8918ce0bd822281bf037c2324221844207e60fb81f88c63056408e41f983f200c22d7c1190b5d18ae31c862b0762188a313ca7f006203b41b44621945e06d44c0454583e207bc3b74503832e1ce21ebc4ab07ad10961558abb06be0f5c24f832d152e0f421dbc45506cd0e5624f83d687070d7c1b7c2a506cd0d4625383d685bb11e420542ad88ea129c1ca8482835f129c1ca83d6812306bc048881d035e1aa2108c1ef055a1ea20fec4670efd06be335821108c607ec0fe81f505ba06bc3ac88210e621e2c0c086330c62146c1bd842506d20d9c1c187d4835f08442318351076e0dbc1ee848f05ba08440fa84690a061c2439381af06ba1c82281c1810a361e321dbc36f05ba1c1a1b7c66b104a0b76108846305ba0d461bd84f685bb0dbc10881f5076e0d4416e83a30f0a1f0c39442dd84220dbc1db835103ea07b423482dd062a07fc0c086cd0e190d461db836f0422118c33587370a62205c1d18350876f0dbc3b242ad86f60ab41b4438381e60a8c018436f883e19ac1b783dd091e08440fa846907061c3c39184730f4e1caa1c1c66b06de0f74247821103fa07ec0f6846308d2060433c8243074618a431387e70a0600c4152883486df19ac3a18752828f123c1d28146855b039c1df4211883e084214dc3e70c410846108866b10490846156821110760a6a156c21105360e0c1bf837b055a0edc1d1849108d20dbc24882490e3603bc33b8ab306d21c7c090835b028d0dbe1bd84690302090c556836f040a1514073874c8e1b1ea4386429b855a0edc10883a309221cb414d87248e5b11a439642ad876e09241d18469055a) (ReplayFast.packedGroup 6 0x1bc066885510ae0cdc10d89a7043e26c44dc834f069226dc4d9839b022a0a240dc8b2503a213f45908107025e04ac0b580a5062208dc1ff8401033d087e1a689b8833f0ddc0cf416b866e08ec1604157836a01c206ec19d036a0372050c24d014101be4dc82e7019a00ac037834d069e0d244d889b71366055c0d58207022a05ac4ce8379089e2a7c052416b80560b9c0ab81ab043e05ac4d6411585c604544a2415780de0d344d8834913660a241a789b705ce027c066802d002e007c012885907f60b841608543160a055c1198445025e0c24071899e82af01bc1fd834913660d3c4db834d13620b9c066819d134e077c4d6826b02ae081c07fc0ff133901be173801f004a00ac0ce80b5134e077c4d681a900de047a184c40308c90b9e0ee89a484732c5c02c821b05cd05a602c821b000e08e458b89b902d226c419d82e780ea269a11cc21b00ff0bcc0354007800e000c01b80f9134613d42a8854907f608e403f42db869a067400a810c858f02fc035422187f6088212ac2f902c1086e06189a083bb07744d3421385ae12da107c3fb058d06c64ce8411135905760d689ab02ba26a20cecb43137105b60848af282d7077c4d340df840e069a064c9b913520324037c0a9014e028c03780dd928a04344d4406f880e26c405b803705ce06dc03684c100de0cec03fc16d136101be4d080b70152029c5838aff006e0fec03f885902d626c417184e3047201bc00684c7057606740ef89ad1372100c20280dd133a0de407c89b7040e1a3c1e1826d041d037610f810301ba037a0cec057063105ae01b82f300de0fec26084ed02d626940b6c407137105ae0b681dd03620672064c213016e03244a289a102d6269412a89b1043606a212ac0c9128a02dc2708379136e088625889b8843700bc054811684270ce419d89b303da26c20b5c07f03ba06c40b58af30822081c19e89ab135a26dc0d0c2770d1d047e4d588db1345043602f80c90169042603f89a680eb01fc0ef8b2480e701cc08f810d135501ce084806106760ce44d889b31372021c14981ed02c201d423c840700e6088208fc945023e08644d281b5128a081c04e8337136a216408f821b0426085c4d6833b05e226c4038825509820fec27681a080eb0cdc043833b067a26c44db89b905262a8403a84c4851f0a3c29942d18612059a163c4411371045616f811484f303244d4424d843226aa125c2151355091617b8028847f01fc1684115936a04544d5423b93560424086894505ca26d211ac26f0a4e11f2099c36909ee04ca115c2d705c626420f2c3cf0792281a0e9c7c10f62094c3c841c38f1e1efc12987ae83771c6438882530e2906ce20381ac8233091c08c4191869a045a0a9c00d057d052e0a581b5036625ba0a5ca13036e25ca08cc24102a6063a055c0ab023225b2094c7a50f02094c3dc40d38d4e141c36140ab836e06cc4b8408581a6134426684d3161e003c15d823b0afe04a2014c04700ed00562c68014804f10fc3324023855e14442bc401d8712142a00ac015010a007430b83550c6d007600a808701060cbc55582ab0c7a10843074015804602b40148117015a00a40118aa1092e02ac1058083093e0e3c32484750912128401180ad003a028c00a8027045a07ac27f81d90816061c2e585cf08be074c0e181ba810b008c05680290ca62a84156811680f3115c23084088047008c0518653029608ac03c81eb0abd01e62e580850296028c0f281b700ae021c0418079002a009c0c38191142e287450d89bf142a06a410a833f05120b9c05c83fb14320b040ef84be8457021423b84a1159d021604285ca83a7028c0f581188323028c00a80270321021600e80ab015a028c27f814b002a009c13480850b8606460f2818702310216378814b003a02ac05680a309fe06d40c88269010e02140e989ef145628a41cd85ed0bf6094c2f041d38296007405580ad014613fc0da81910ace02141348057010e020c03c81d313ee27d44dd89cf13e60d0417380b906f2077c25f80a483a7159c0a580ab04d206d400e80ad014613fc04382351482275451f839b06f218620c8c0ab04d202145168a43046a27e20a5c22b04f202ac11580850b5a186c22b8698823306d40db8a108047052c08c80230b1211dc55483d5015a10f40c881cb886a0cc20c8c0270352064431783550c2906464bc83fd1329052e08c80230c92199208cc2c7029615540a58191010a072c13c85c3048209dc08c84570ae619020e5c56302950646051801500ee07ac2c98588829706440a580ab0146005403b82690b26194a0a5c191029602ac13c82628297072c0c880ab010602141348119048a052c2d1894912c605044b441cb8322009c0d380ab010a121430d41bb810625ec4a481cb12d90646011824b03760e642f285fd0322074c2fa82531305074e042823f05b6128c0e941918046191c24785fd0bca009c042864103560f4c12685f5032208fc2e98461094609241f985a50c5205e41d3850c849b093412983fd12e90f4e42583fd107d0e6601181bb0732191408cc0ad088604644ca4399815a10fc3b9424d810a25fc350896482330ff408c41d395a6178a0ddc24d0a1e0e6404185e904a606ec2e7843703a607642eb8179049e16a41e981250c5906ee129864f0376293a1ccc5f7010a08fc2e184a30942)) (q (ReplayFast.packedGroup 6 0x4c02740ff802603fa051c013014507e600981f8840f004c27c40e38026038a0f5c0130c4d0786009844483bf004c2a041dd8026131205ac013016900c6009803083af004c53f41d182fe0f6c0f7823d0ed506be24787e080c3004c041803114fe0dba02fc1a505b9004e00981af045e0182009c0130b8a16bc02f841f0b79004e009842b0c19004e00981af039f12ac1cb41c586760afa0dcca4507fa29b20d7c5c9085601840d7822d0ca106be0d7879682df1244384406582de279202fc06500be0e4418041af80c208c40d7801280c31e5c030805f072204720dbc37913d506d60b789e2836312cc130852a835710d415983ae834f0abc1c785150905068623b8ace833f11541c78ac4833b0f940b883f28337010c03b41938bce17fa0b6c4df02d7046c5a4416982d2107c32a41698c9a195421186ce808b01140b8816900ee02a42a8816b08ba05b20b5c04502d201dc14b8171008a069c0b58550831f0d1c14c418d848e063a0c5c46d0f3905de1c4836c82eb29fc1b5416f82de0de41b98a6882df29ac1ba8a6e82d315440b4817102db01140c683e104e105ae0b88665031905a60228171055e06320b3c3a90e8d057624987b482af0dcc25c410d821a19f20a4c4710d6605f457e413186e20dcc4f0412f88720cd2095c3490b41049e1c88516823f0a2c1b34115824a0e7c5ac410d8cfe094c33a410983c2077c51341078c4a0f42081c4730f2903fe07580f1006103ce1c4842481db0cec10940e58172122a057c371015d038e124813081c311ac22340df871a0f5a06ec46b0d69036e0fb8694809f013c55a40bb8176062a065c04d051a0cac15c40c988aa12d200fc01f05be08aa00fc01f05d20bc44c7401f803e29c2051c0f301da0a6a050c3910a15027e1828433060502760d2817681170e2c1a8407f85460d9a03cc38d09ed01ce04583ad150a073a01ec03d053e0b0c047406f870a15841908aff0a0a0afc04e816280db08a4574853480d3035c09a40638092025a012c24f0291007e11582ed1325001e21b83f6800b1154562400382ea20e2000c005040e00944d28001133a000c56989a30192269a002c025134a00044ce8003000a26b44d380c9023d00160018025134a0014000899d00da251400f809f016e001c11c8068804b077400f4005803e0b9c0368945000a01ba00fc06d003e032c001401f80c6007c000899d000602dc05480a300da251419e8025136e26944d581a1135a03742084063803e00044ce8003016e02a4051806d128a081c01289a501ba1322012c33b13620cf44db89b9080e009200fc01f00e62694031824b00dd01ce03980638212000c05b80a900da251402b831915d6130401c807108a2018c4d74073800602a405180dc80c70b8c4da84eb1361007e000899d000602dc0368945135a018c00f89a480c700044ce806d128a26840318ad3134605b4037c06d128a2b4c0db89a280c7018c4d2806d000a2512031c001133a26b400180b700da251400fc1b508210006000819d0206007c05089ac803f000c000819d020601cc10380a900c626941078003016e01b44a28057003e269a031c001033a0934081403785aa0582001c0031351007e03a8b3702dd000e036894500060fec00f8003002a06741fe89b903ae26c2001c9ab00062e2c036894500c626940da8061043606c200fc01f1349000e4dc801500da25140ce80b504360bcc1a68349136226cc09385490996000c03c84e5006e268c2a8806f134901e60368945036a06dc4d285511345000e00a806d128a0d244d9834d1362049c2a484cb069e26dc179821b00de2694202806b00da25140008859000600e401b89af13462b4c0b8828f040e087407f406f80da055c4a2406d80da0fec13c806e80db09e403689b102ba26941fe806f935201b44d889b9002a268402f819d00de07ac05a89b304da086c19d82e1069e0a244db82c1079a151c15d816680df0d24086405b86760b5c21840258696045c01781a8803f06b4002c9ab040e086410a899d02d226b2000c00113620cec10d801f00b6267400289a5004a26ac1038079135a01fc4db805900de06745c38b2d0442036c0c989a904ee098c4d3823316c207240f340db800a2694037823f134d01e602d899d000a2694106802580b6267403780cd0976007e03f89b7003e00940ce808113660d1c24a4005843600144cf80e301c2016c4ce806f019a00ac42c89b9061201e40d58207097501fe4dc805b133a00044d8837900de033410d81c500f300b404089b30692227a002c9a9000a269402d899d00fa00044d8806f019a086c19d89ab0a9612ec4db8207041a06844d64005805606a400089b10676016c0008121000a086c4ce807d1362016403780cd033a06e454e80db089e096c4db40058e0e01e4204845f01c9000602d899d000200144d289ab041a26b4103819d135209dc13440018002016c4ce83370436033403783451366020425d4001805a2a8400089a5000b00ac06f400180da251403f8a9d098e13cc25e800513520274000406d93520b6c4dc400585aa01bc0da806d000a066a03fc05b133a033407c400180b6267403780cd003e00940ce80b5021a02dc4a280f909762a7400084c700fd037e25489b881b700ac06f405b9372016c21f40a1842e26aa02dc0a1134a016c06d899f00fa) (ReplayFast.packedGroup 6 0x40e02d84150541034e08180d30e7e05ec38b409b8b36026a107c20f1005047e08f83be843b11ac301421b8712145a0a9c339063e0fb2098cb0715fe0de41a181530bf101960988064843308540df8578842f0d9c15480fe842b10dc1f2818307ed06fe22f862b03ad06ae07782b309ad013e02781be804f009c1f285b2804f009c07f81aa82d32d240b4410387d6040a0d3c599066905360aa83c48237053408d4187830e0eac3d0419f85620db204ec3e9013901860cf81a6803b0e4400e4049809201820e8c46b03a1084e1aa874a83ef043c1b6409d83ee0272102c3ad065107b635f84230f5905360f682fc820304040a641bf840a06fa106c469083505a60b4832c834718c40d141db841a207a0eac1db03a907fe53d81fe841f2dd4409420d902a0ec44024207904a206c1d8880883d70bbc0f5420585da0b8c52841eb85d607aa0ffc7cb06aa1f5a0fdc1fb12e507f651e83fd14cd07ee1718a3483d70bcc4c84001806a00cc00041bf930a0b5c4c341a98bb616d4305419d810e0cba009c0130701012e14083d08027072c15984350d7a0cd402580130c460254054889f1555066634983a71019061e32e83a70dc906160c283ab074619c20c2c673074e1e0a049c2b3012505f6041856482ef0e041598623030a004a0b9c59912e504ce07782470a7e04cc07f414d829a1a420b8c1cb0c4608cc289416983da0bfa0b3c247026707ec551811900d1040e28380d302fa1c0a070c46d0205014e0618052804f0f8c01340a380ae2baa008c0570021028631a813280a70cec0cc404f82c20cb200ec4f70742028c22a82f7081d002e0778024800b087c00281a900390016002800b003a11ec0118520800b0014005801d01e610ac20f802302d10016005842b003a067420f800508ce008c35c86f30cbe147c10881670b2209ec073835b0db215a418681770dce0a7418586a31505008e1c483950045002e0058765091e014c0c5866708561ab40fe86aa801710ac20c801d000a002c029818b009e061a005c053003a0abc1f083f502f205cc2158171003a0abc215800501421adc00586ec8143007421580a101ce119c070820506fe2ab4369816f0dbd062e21a823882e305cc0b84187855e1aec37c800b891e002a0b8c1710cb20e9432d4171875a0e9c36a400b88ce09f43d481ef062a0dec00581fe82cf1ea41bd81670a3d05a632f83ad0db1014e20f842b00a6107c215816902021baa0b4c0050316107c308882a82cf039c28b414d874e202a080c3a307561a2a03fc39106d20e4403f80fe81fb088c3dd877080bf059c36b83ab0cb1014e10e86ea809f19841d686da803b007402940458566129200ec0150852007402284370d820f842d586cd0c56075c11d8179095a017c28d842b047900762148219009e10a410c85b9003a03f2027c04f0201007600e82170fa103f607e846f085206bc215823d1065040621482190b72083c080411f81ce2d9a080c42901fa1c742148745085206bc233827d062a20e436840fd8852017a027c3e1002a0e3407e80790d9a178c027845503d605c410140fd871a0e5202fc0050c09011623d8168804f0a9c31c401d87520e8c21487c6801705e41034005843e002c0138053003a0abc1c48579040e00142318305008a04140878224804f087c005838d07c20054013805f01420abc2bc80f10202075a02fc43707c203f408f83ef168e0db2013c0150b061b34027802700be075c11d4101834a086a005c1870016014c10f8101021e0282080c187037e002c029821f008a0abc1c88101000a2b1c0a680a1020a0322103c3f508be0d9a0c3c21f0016014c1578186837f087c0058053055e0fd422f839106cd040621b818502020fc20cec48f0df9014e21486628017087c00582af00a6061e1c8830480a70f841fa8479008a1774109840a8017087c1f08479002a014c21b86c10b560fc436682b30406067402281bf001503f61f08479002a0fcc278849b056e0aa412e80fc80a7081c10f8053047e02cc1f78179086a128c1f0847909de2b2c10181a5168e061c025836d06f6112410a814f041a0924256420d88520832124c4670486161c2b785eb0f4908fe5658026842b149410a4207843e13c4154821f00a613c424d83e108f2005410181a5033b0f8415b80fc804f2a84013405f87c211e40ce805f069a1772029c21f0bc60f841f8805308f2061c5658206847703fc5b3404f802e0adc027823a840f0674101404f8d9a00541f8845f08b2114c02741a9855e0e82080c01503520404103423d8d8e0dfc36441a988c206a211dc01507f20fcc15b82068353114c0d482248473005436682b303560fc41f280fe835306740d442158122133a0fcc125028d03f60eb81f880870ac4182804306d9002e005821501f908061458200846f08cc1b48367054a03fa119c35f03ae03fc15a836c845f0fa411740a388be028c1b4422f88be0f9c07f8368823f11e410186c506be047a115c5a706d1013e027836a8443056c05a421f883e087a09cc0d7027104561d38114843f10ac37b421d86fe1b8a10dc47908161b14109c2cb087d083e109820f0d0508663ee84270da1085e1d287c884270e9c1d687c6841f0e94340420d841a0eb41d587c8841b1a141d4868082eb05d4191831f138505d653183251389004e0098174809f))) (q (q (ReplayFast.packedGroup 6 0xda201bc07b138200dc51d8a09068e16c45198a3900760c7454b82e9004e272c01f828305260a7c51a853b0ab6014a01dc037041228ea01bc07b138228e4183802713960f240428a0900de030c0b18505161e0c8405889d302a2023c519832b006e00ec0f1408f81860f240b185050642021c18380a705d200ec05a408d804e1d4426f408580f62704183800d14720f2419e813d09be0c741958a3305d202141ac855b064202260028386810b030c504400d92e60304006406f87960a0c1468293146628d416c837100dd01ee5048067804e272c023c145000100f61a58293113d003651c8a37004e272c4b9803505e20f2419e806b0982131c2658aff057a0b341ac831d0076003451980af062628d201dc3c9146e0d1451a83710709003651c83c912e60bc419e8027139600d403584cb059a08f2000c0a7000207240424001804e272c01d800d0002011c053807705f6282451c83cf01190006517808f12e6009c4e58001019e274c06889f1001a022403d82d503f60a2c0b28aa10a5611e40e3864b0362093c0a74001804e272c01d8001147200f401b806712e604ec072408f8392029c042c1e9145d019e00680a7048a00340008a39007a00dc01389cb007628d4033831d01d213a4167819714760dc41e4838480cf02f401389cb0076177a01bc2df006e28d201ec0bd004e272c01d8a370646177a000c0bd004e272c01d803d12e6000451b84130a71000601e8973001a02f401389cb007602240318a350276000201ec0bd004e272c504810b13a600f451b806700760a42033c087017a0f1c1e68a3b068e0f044f88355004e272c01d80a7011e02141108a30807b0c8c2c2400d804e272c01d8a3309ba12644b984d1063600341748a39007a03a2006ca33004e00344e5403d804e272c0678232801b1264268831b017a14d4006803c80c70bd40b04051815e167429a403386e20de41198a38805b175427d8152804f009c088802d146a00cc4e9803987a2056455f403381ea009c019897301be070451740338222019c08e402d805a28cc0888a3901de009c1e382d906ce036401989d306ea12342b08b07026212e410f8a3a8067009c0168111146628e416c80ef078e029c3bb8a0913e204144b98039017e01ac26184c704fe0aec30e80bb063a052a016c033022203bc05380a5005a0a341c18a3709ce2704191806300a225ca052ca35022228e416f805112e60304052816b0ab50296060811114720b7c19d8027078e035c1ac89c1063a02da028ca35022228e416f833b004e0f1c11f87cf070a0aac2b08aff014a0b1451b812b03f900ce0888a39051600cc4b982f7020a274c06d80c90f9d00ce02889c1006608ec031c11114720bc407284cb059a131c15d80b901de009c1e38359067a28ec357821113e101460888a3901de01444b980c105e2035c2ad8b1709aa01c450983b30c41014602880a705ee01da019c28b022228e40778027078e029c06680d513a600cc4e08063018e036c07d84f5059a035c014897281af03bc0538063022228e401383c701820bc40cd40c785aa0bdc4b980c10336156c58b80c700e100ce06b89f10516088c17b897300660504504422381aa274c06b89f1019a044451c8027078e036c07d8b0f0a0a084605d8a0883370c74195824906b100ce01982f303360c741918a37025628f20d1c2f7095d066e07280b909b50646061855b162e039426a89c114260ecc5174175869605541de416b92e62c5c07280711382031e06386208297018c4e040c790ee052a013c111018e009c08e40db86e6127451d4027804e029c0cd40c9814e0ba41788a3312e6014403b40c7822228e406382f1020a25ca063c1111472009c50483cf0fb102de07284cb059a02dc1b88a3b1412014c191852f146d02de07284c7057a031c1c28a37079214bc51d4027822228e40138a3505fa0c0c15781051412274c1e783750ff6108c37040278222009c0308489016e0eda013c0ef002a044407380a711d2036c01382af00c60c4c344830506ce00140ba810501921d2428f877a81b703bc0888a39016e0c1450483cf01b62a9c0b5832e81b7137c18981750fda107c3f540b781de044405382ab06c60a8c27382f7138202dc16a897301ca132c16684c7057a02f400a807f147223a447580db034628ec19e83c9070e0d6420f83270f1208443ab41118722044418e819082230d945198223022225cc01c85d5098609fc30e829f146a0a1c0b08a3684470bb4088897283230d945198191146a04440b08973146e0bb401c85d5063e0a1c309419186ca28cc05382d7050a03bc088806312e6270401c85d5064a184a063c2e50772039205bc191147900f6192803c814f029c4e080c7145d029e1408a3b14120f3419e8239016e08941ac855d0576058c12589cb1412029c1114225864a0894519424b850228ec50483cd067a08e405b803b028a092c51982250e66023a125c3250e661262124c339146d08fe1ba810513a508f61ac831d0b4108ee18e8323062628da11cc0a905aa08e451c82e905be28cc22e8a34847302a411c82eb09d628ca11cc2e1146908ce08589d2844b02a418e83230b4228da111c13d028201a44f8421f8d5e27c2101c475090506d600286a880cb01940da41cd87c211d45698202825b05ec0e6812d0c650006171800100d5) (ReplayFast.packedGroup 6 0x3ac07f80490339014e01d839105560e840048051093e068428e405187220aac1d08169066900ee01d82ab0722046a01dc2ab072210e4199823706ce118c22f845b08aa069404d832c801305c4004401f8566005c5558161003d00de1a98016802b005410d401780aa1f7c01b805100a6005c01d403780a60e4c01b403b80761b4202ac41d0da101463a280570f6e128c24d80590fba127c2be871d00a2015402c87dd086a1f3423587bb155a05bc01e40558946126c02c87dd093e15f438e84350f9a1f8423581af0ef21b440bd805500e607d402e844d007a0e945438147043a097c547405d894614a411a405988461b4202bc12300a501563f087450f3604b438e4053800a1f8a028c17b0da101360c181d480970dc40db40038f02000c3a7404780ca06e440240418922136200fc01f022606a201fc1bf042e0da2010c02101c500f601e881308461ba201ec005103600f403087d2807b1ba42178393007a00fc2538202807f0d5c408403d8dd2107440a403b88461f7201bc4770ae900d607088088067140c39e40318cae2b340f5402d86aa1b72009c171035600261c18013056610d40788008805309f410683150895005e00b85e2804f0abc10c401b839605da00bc1cd159610dc366401585560e241cb83df009620da008c57b0d4a1a740c086b8801f052437b873502f61d7a006c19302be034a004c335012a1e8c196400388d6000a000ca09002e28cc006801b13a6002400082011479000651a800103f60b7c0074001800228dc1448b171642030c01389cb038a004433c8972801300241e680c3004e272c282801502c5006e00483cd0186029c5178a3d00362c3c28282d08037009c4e580cf002e28cc00680090bf2080451a4017801a019c4e08009079a000451b802d02e5003600483cd0186000451b8341004e272c16a800d146600fc143831f0a11003600d8a3505aa019c4e08009079a009c4e580a705ee25cc00680c7002d006e16a8067138200241e680c3000228dc0538289006228cc0148a3906e207142a38b210576156c00d82288063000451b828900120f340618341063e00b41ac89730ab6004459081c480530b5403389c100120f3406180a705f605ac282855b0036058a00bc13d09cd00460198008801f042c51c400d806a0b1c59a86ca8013000451b8339001a28ec00780111462000451b8081004e272c0048973006a02fc08480288013004451880c30012042401840099476000451b8059001201744e98a35034628cc18f8016806328ec51e834f001a28e401389cb014e019c4e08083006204fc4f88155016900c60008a3701020c6428082288053015c57282c6803704f40cd84e6802f000451b8287004e272c01f829f0a7a03dc0748015827a04fc3bb89f0802328ec05380671382020c0ee8a3c801f28e416a82e905be28cc2578a34801b28ec0068011001e019c0fd85991381003e01389cb147600544b98035017e01ac260800f160e000451b800d146a0cfc02e808100ce270400d89d3019e03e418c801702aa056c4f88a3104ae04da00dca3b00ce27040ac80178106029c05a834f1479005600a8011014e00a200ac3bb1466000451b800d146a0cfc01389cb078e030c18f802d06b225cc2ac855d16620aec2dd89c1175205b2008c3bb004e272c0088a33007e0b540008a37001a28d4144833f078e030c18f83590ab62c8429d810280230b540008a37001a28d4144833f00ba009c4e580a705f625cc061803500d600540b584c115fe0b040fe81dd146201d4513400d800228dc0408027139619ec519803f050e030c19c831f001a0b5417c8973005a17542e883c70982003c0ba89f10846034409b80a3002206f4513400d86962a8414a80270cf60daa000c0271396282400080471381000601b801b027a005c504803714760f3419e8001146a030c18e800d006205841ac82f9032225ca01bc001007a28d200dca09018628ec01d83cd02c5000601389cb141201044f8807d006e006c00b831d000228cc04380a7009a02d40ad81091461013616b833b050a0174061803f06322c9429b8b210205010600d814d006f005c0008a3305ae0cec50480c3063a28ec01d83cd02c60d6409e855b03222c8401b89728037005c0008a3305ae0cec50480c3063a009c4e58347147600ec1e6816306b204f409f855713e204c43bb89d2802f282401389cb014e030c00d80b3068e28ec01d83cd02c604f409f809713e2005c09a401b8412282406180a714760f3401d8163027a025c00d81e280770004519800d0a0a2c5c2ea89730076095451a403b800228cc2828b170baa25cc5908a3b006f00cc0764031800228cc16a82d702c228d2000c027139600c44e08001028a2822018c00d0722029c1958553009a025c14680cb004e272c01b8973006a04f40068063146a021c17180c100d6130c57380e9019a1b040184037809a029c00682fb00ed003603d89c100760034519832b06250036006813d006e27c401389cb01a228e40368a08801b01ec4e0808d001900ee03d89c1001a010401d8a3b1472009c4e580a7146a0dc40288097063a0cac51980ed0bb20152028c03b147628e451a8371004e272c01b89f101a201ec4e0813d00a228cc19583c9025607f420683d10ff9003601d8a3b060e003201dc02700f627043a8818f004e)) (q (ReplayFast.packedGroup 6 0x7c3d584930a8a00f41ae8005004e1e34026806f0002146440e881f000e1602002c00300720024007800500ea0c0a002c0110072127c250807f004a0064006803f00120004030800f03b2031404b800b000a0eec181852b08c6007421d801b0232077a008c039093e128403f8025005e0064000800d001e02a4059807d010200dc0ec80a10016025a004c03900020034250849f001e005c00480ad015202cc03e80810592010c0018025002200ac0ec80370052139c560800a802f128424f801700fe000a00bc00300720b2c0068017001e08bc01f843f081500a601c800f0609008e087803a802f017401d400f80a200ea006c04f0075001e1d183a50fdd000e01a80070076003402681890006064c029800f002225b401a8a1f00ce0af4263804f144606cc05580c100d5004601d803505ee07da007c03b001a00d4001804d0326014c0c48a1f00ce0c8428280010606026408789bf140a27240a28228801b007c01380038066000c02680168007003c001803100760f1c01a804f004611ac00880e7007a0db41d18041053a099c556852d0052181c006827500e500a601480fc801f000c0198017009a003c073802d0022008a016c017009a00c2008c03b078e013c00886870846017a007c3c70006005c0168035009a062402983bb001e2d0c0f28a56805b00ec01a836906c2118c22a804f026a018c250807080070f1c048803b078e000c01a83bb009e01dc02a8226800700ec01a803d074612441e3804f00a60eec024802d00060e8c24883b114aa24541e7860880930f1c01a803d0776014c02583b100962954032804d031201cc510403b806a00ea023c24700e100fe250849f15a6012201cc061007100ee036803f005a00ec211804d105100fe20e802c80370154023807900f600fc2f94009822e10cc004401580360052006c01b0019020600d864a80ff006c0be407d80361e6203dc01b025101e600d81d280ef006c0dd407580360702039c01b01a500163a0800480e3006c0ca406f84160012036ca910009018e241800480c3129c002405d88fe001202dc4770009016623a800480af0e3c002405580360992029c01b03cd01462408004809f08b4002404d80c20012025c01b0f71012600d8b3a808b00d401dc0070073005c013403783c2063201ac393000900b600f86ef005a007c37780338002005a018c01b0312003c0f388d4804f013c3774023800a008c0138393002e001c3ad4027800a000415682130eb50096012807e80471d8420e86b2803f022c002401b8246001200ac1c3082e19aa009c005090611d4018400786a2001600d8049000a007c02580230026001c01d8053002a0e340b880550026008c003805d08d600d41ad803d03f200e200fc01b0046001404980550b1e01240028023004e00da00dc01b000200ca00dc005004610dc1aa80550566006c0d3801e8047011402a800500da008c01b40458026001400084350566079c0d3804c806b07c408f403386aa0152012c39106be075c07f819e8027001406f8013000201ba009c18b00c500261af8366800f001c002c00508460162003c01500b6009401d80570b1e012c235800704fa07d400481bf04e6004c0244007804a0054235804b007600cc0f780510072016c12c8243008a1fd416980e702f2006c02a803d006a0d7418583d9028e001c0a1829d0409011628f8032804b00e4039803d00a20d740128005024211a40a3804500a900d6248803500e20ed2039c07300f2118c12040738a4601ba012c039091e00f40498055074a0054235827b061e00940908a8300e30d740284025807a024c01c807100aa0e94247801508d609f418b805704de09440b78aad0b8200943fc803280e3037c049806f80aa01b61aa8048805311a4014406b85aa01c2033c2d50111005e1ab801680cb0df400b404f885a005a026c04f002d01160008017008a1932025c03d074e00ea01fc04b13ce0dcc53a40318062005a009c247086e0e34009803f04560132002c005105900d6002803480c700140ff405d800a057202dc0050a61016600286fe80af00143e24055800a1fca029c0050f690146002880880930014412403b800a1a6a01cc005106100ce0028794802b00143b34009886e091c0c185251675000607980090556211c004838f0aee16541af846306b6190c030803b05560054243883d000204cc028400181ce04e4000820f082a076a000c039077600f40198049035a0002024c265077601243358a5e8093099452f8a2502fe070a01cc03d092206141d186690202061c0e88198806705e4248821d0cde00061328a5f14020004086866b024a00ca00ac0090c860e3c155810f0609004610e851f0021002600a86770011005633b82ab0712086c02a8039042a005201cc2ab0af20d6c10d80e700920e2433b8107078e00f401d82d5039e0054132811b04620fec0da89ff14b2297400283870ac20c8457f8b070a0a016c52d803913ba282c29081ed02ae030c08a8162809319dc15580090712086c00a8579025e059c1b0804880130014346803b001210d401e849105560e441b3870d06b6090c4168767101220c43ca83dd01b9002601e849105560014346820700120e441b3835b065a0c1c1ce830f0e1a09ea004c391001100ee1c882ab0742002401d8189024e014c04e80558706) (q (ReplayFast.packedGroup 2 0x401a802306d100060008005006a004a000c0090002001402b806306ce08ac1b4805b0546027c05680b300fa00840348057000a018c02d80b308ae000402380028013001422a8007806a018a000c00d000207cc022800500de01340008055000e005403c400780ae089a000c001003e2002000c01f0eb6) (ReplayFast.packedGroup 0 0x50002016400340018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19419 : (runProg 6 (evenMask 217) (s19419,get4 s19419 0) p19419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h15 h28 h30 h40 h52 h56 h63 h64 h76 h80 h84 h85 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u56 (R u52 (R u40 Z2884 40) 52) 56)
  have u54 := (R u56 (R u52 (R u40 Z2890 40) 52) 56)
  have u24 := (R u56 (R u52 (R u40 Z2897 40) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s19419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7359 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2633,(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6128 u24 24),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1658 u80 80),Z3116,Z4991⟩,⟨⟨(R u76 Z522 76),(R Z6464 u85 85),(R u76 Z522 76),(R u76 Z522 76)⟩,(R Z1868 u116 116),Z3469,(R Z5193 u90 90)⟩,⟨⟨Z882,(R (R Z6829 u24 24) u28 28),Z882,Z882⟩,Z2250,Z3837,(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5848 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1389,(R Z7519 u24 24),Z1389,Z1389⟩,(R u56 (R u52 Z2678 52) 56),(R Z4602 u107 107)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z6232 u55 55),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,Z1735,(R u126 Z3203 126),(R Z5066 u84 84)⟩,⟨⟨Z599,(R Z6560 u28 28),Z599,Z599⟩,(R u40 Z1926 40),Z3570,(R Z5278 u107 107)⟩,⟨⟨Z942,(R Z6886 u80 80),Z942,Z942⟩,Z2320,(R Z4052 u84 84),(R (R Z5551 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5980,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1498 u85 85),Z7599,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),Z4704⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z6308 u24 24) u80 80),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,Z1788,Z3351,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z654,(R Z6672 u55 55),Z654,Z654⟩,(R u7 Z1992 7),Z3642,(R Z5352 u90 90)⟩,⟨⟨Z1044,(R Z6961 u28 28),Z1044,Z1044⟩,(R (R Z2451 u109 109) u127 127),(R Z4172 u84 84),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6048,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1580,(R Z7741 u28 28),Z1580,Z1580⟩,(R u121 Z2962 121),(R Z4916 u84 84)⟩,⟨⟨(R u65 Z430 65),Z6392,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u52 (R u40 Z1824 40) 52),Z3390,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z6765,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,(R u121 (R u106 Z2119 106) 121),Z3725,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z7258,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2535 121),(R Z4340 u109 109),(R (R (R Z5704 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1353,(R (R Z7413 u28 28) u80 80),Z1353,Z1353⟩,(R Z2660 u116 116),Z4494⟩,⟨⟨Z247,(R Z6168 u55 55),Z247,Z247⟩,(R u1 Z1672 1),(R (R Z3121 u116 116) u122 122),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u76 Z580 76),(R Z6484 u85 85),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1877,Z3498,Z5215⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6840 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u106 Z2279 106),Z3861,Z5488⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5856 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z1426 76),(R Z7569 u85 85),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u56 (R u52 Z2683 52) 56),(R Z4644 u109 109)⟩,⟨⟨(R u71 Z322 71),(R Z6248 u85 85),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u106 Z1746 106),(R u126 Z3303 126),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R Z620 u15 15),Z6580,(R Z620 u15 15),(R Z620 u15 15)⟩,(R Z1949 u54 54),Z3611,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z6890 u24 24),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u62 Z2362 62),(R (R Z4120 u63 63) u127 127),(R (R (R Z5565 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5996,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1536 126),Z7615,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2944 57),(R (R (R Z4717 u63 63) u117 117) u127 127)⟩,⟨⟨(R u71 Z366 71),(R Z6328 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1792,Z3357,(R Z5131 u84 84)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6720 u24 24),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R u71 Z2019 71),Z3651,(R Z5371 u90 90)⟩,⟨⟨Z1076,(R Z7084 u24 24),Z1076,Z1076⟩,(R u40 Z2459 40),(R (R (R Z4186 u63 63) u84 84) u127 127),Z5656⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6064 u28 28),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1604 u87 87) u127 127),Z7778,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6411 u28 28),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u40 Z1829 40),Z3420,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩,⟨⟨Z811,(R (R Z6782 u24 24) u80 80),Z811,Z811⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3733,Z5419⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z7287,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,(R u121 Z2548 121),(R (R Z4368 u63 63) u127 127),(R (R (R Z5731 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1361,(R Z7490 u24 24),Z1361,Z1361⟩,(R Z2664 u116 116),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z291,Z6184,Z291,Z291⟩,(R u65 Z1695 65),(R u62 (R u57 Z3130 57) 62),Z5036⟩,⟨⟨(R u76 Z587 76),(R Z6512 u24 24),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1893,Z3519,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z917,Z6859,Z917,Z917⟩,(R u106 (R u76 Z2283 76) 106),Z3873,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7588 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2738,(R Z4658 u117 117)⟩,⟨⟨(R u71 Z329 71),Z6268,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u106 Z1753 106),Z3318,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z631,Z6604,Z631,Z631⟩,(R (R Z1974 u104 104) u110 110),Z3617,(R Z5294 u117 117)⟩,⟨⟨Z973,Z6894,Z973,Z973⟩,Z2402,(R Z4144 u84 84),(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6020,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,(R Z7705 u24 24),Z1553,Z1553⟩,(R u121 Z2954 121),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u1 Z392 1),Z6352,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1816 u107 107),Z3375,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z742 71),Z6741,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u40 Z2041 40),Z3670,(R (R Z5390 u90 90) u109 109)⟩,⟨⟨Z1114,(R Z7195 u80 80),Z1114,Z1114⟩,(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z4266 u90 90),(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6092,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7799,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3033 57),(R Z4958 u109 109)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z6424,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,(R u40 Z1836 40),Z3427,(R Z5178 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z6807 u24 24),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2194,Z3763,Z5425⟩,⟨⟨(R u57 Z1242 57),(R Z7322 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2607 u116 116) u122 122),Z4400,(R (R (R Z5749 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,(R Z7513 u24 24),Z1375,Z1375⟩,(R u56 (R u52 Z2671 52) 56),(R (R Z4592 u107 107) u109 109)⟩,⟨⟨Z296,Z6200,Z296,Z296⟩,(R u65 Z1703 65),(R u126 Z3195 126),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z6532 u24 24) u55 55),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R (R Z1922 u109 109) u117 117),Z3563,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z935,Z6878,Z935,Z935⟩,(R u76 Z2288 76),Z3877,(R Z5517 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5968,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1470 u30 30),(R Z7593 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u126 Z2818 126),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u7 Z335 7),(R Z6292 u55 55),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1761,Z3322,(R Z5096 u84 84)⟩,⟨⟨(R Z650 u109 109),Z6644,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u40 (R u7 Z1981 7) 40),Z3633,(R Z5313 u90 90)⟩,⟨⟨Z1027,(R Z6900 u55 55),Z1027,Z1027⟩,(R (R Z2427 u15 15) u63 63),(R (R Z4160 u84 84) u109 109),(R (R (R Z5624 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1574 u15 15),(R Z7733 u28 28),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u121 Z2958 121),(R Z4910 u84 84)⟩,⟨⟨(R u65 Z422 65),Z6368,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1820,Z3384,(R Z5142 u84 84)⟩,⟨⟨(R u71 Z749 71),Z6757,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u40 Z2052 40),Z3690,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨(R Z1126 u85 85),Z7223,(R Z1126 u85 85),(R Z1126 u85 85)⟩,Z2507,Z4316,(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z6112 u80 80),Z194,Z194⟩,⟨Z1650,Z7837,Z1650,Z1650⟩,(R u121 Z3059 121),(R Z4971 u109 109)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z6448 u55 55),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,Z1853,Z3443,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨Z864,(R Z6817 u55 55),Z864,Z864⟩,Z2207,Z3823,(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R u121 Z1277 121),Z7329,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2612 u116 116) u122 122),Z4422,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1312 u28 28),Z7392,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2652,(R Z4478 u107 107)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6136,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1659,(R (R Z3118 u116 116) u122 122),(R Z4994 u109 109)⟩,⟨⟨(R Z545 u107 107),(R Z6468 u85 85),(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R Z1869 u104 104) u116 116),Z3470,(R Z5195 u90 90)⟩,⟨⟨Z897,(R Z6830 u24 24),Z897,Z897⟩,Z2259,Z3854,(R Z5481 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1390,(R (R Z7521 u24 24) u55 55),Z1390,Z1390⟩,(R u56 (R u52 Z2679 52) 56),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u71 Z318 71),(R Z6236 u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u106 Z1740 106),(R u126 Z3208 126),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z606,(R (R Z6568 u28 28) u55 55),Z606,Z606⟩,(R u40 Z1928 40),Z3589,(R Z5283 u107 107)⟩,⟨⟨Z943,Z6887,Z943,Z943⟩,(R u62 Z2351 62),Z4104,(R Z5552 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5984 u85 85),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1499 u85 85),Z7602,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z6312 u28 28) u80 80),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,Z1789,Z3352,(R Z5121 u84 84)⟩,⟨⟨Z657,(R Z6708 u55 55),Z657,Z657⟩,(R u7 Z1995 7),Z3644,(R Z5361 u90 90)⟩,⟨⟨Z1046,(R Z6993 u28 28),Z1046,Z1046⟩,(R (R Z2452 u107 107) u127 127),(R (R Z4176 u84 84) u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1600 u87 87),(R Z7742 u28 28),(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u121 Z2963 121),(R Z4921 u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z6400 u55 55),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u40 Z1825 40),Z3413,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z6768 u24 24),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,(R u106 Z2171 106),Z3727,(R (R Z5413 u90 90) u117 117)⟩,⟨⟨Z1222,Z7261,Z1222,Z1222⟩,(R u121 Z2541 121),(R Z4356 u117 117),(R (R Z5707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5817 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1355,(R (R Z7444 u28 28) u80 80),Z1355,Z1355⟩,(R Z2661 u116 116),Z4496⟩,⟨⟨Z267,Z6172,Z267,Z267⟩,(R u65 Z1689 65),(R (R Z3123 u116 116) u122 122),(R Z5030 u109 109)⟩,⟨⟨(R u76 Z581 76),(R (R Z6492 u55 55) u85 85),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1879,Z3501,Z5216⟩,⟨⟨(R Z913 u84 84),(R Z6841 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u106 Z2280 106),Z3864,(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1427,(R Z7572 u85 85),Z1427,Z1427⟩,(R u56 (R u52 Z2684 52) 56),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u71 Z324 71),(R Z6252 u24 24),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u106 Z1749 106),(R u126 Z3306 126),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R Z621 u15 15),Z6588,(R Z621 u15 15),(R Z621 u15 15)⟩,Z1957,Z3613,(R Z5290 u109 109)⟩,⟨⟨(R Z967 u84 84),(R Z6891 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u62 Z2364 62),(R Z4124 u84 84),(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6001,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1541 126),Z7627,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2946 57),(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6336 u80 80),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,Z1797,Z3359,(R Z5132 u84 84)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6731,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R u71 Z2021 71),Z3663,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨⟨Z1082,(R Z7097 u28 28),Z1082,Z1082⟩,Z2461,(R (R (R Z4188 u63 63) u84 84) u127 127),Z5661⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6068,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),Z7779,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4945 u90 90)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z6412 u28 28),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,(R u52 (R u40 Z1830 40) 52),Z3422,(R Z5172 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6794 u85 85),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3739,Z5420⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z7289 u55 55),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2560,Z4380,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1370,(R Z7491 u28 28),Z1370,Z1370⟩,Z2665,(R Z4524 u109 109)⟩,⟨⟨Z293,(R Z6188 u85 85),Z293,Z293⟩,(R u65 Z1698 65),(R u62 (R u57 Z3131 57) 62),Z5037⟩,⟨⟨(R u76 Z588 76),(R Z6520 u24 24),(R u76 Z588 76),(R u76 Z588 76)⟩,(R Z1919 u109 109),Z3522,(R Z5227 u109 109)⟩,⟨⟨Z919,Z6865,Z919,Z919⟩,(R u106 (R u76 Z2284 76) 106),Z3874,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5918,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1447,(R Z7589 u28 28),Z1447,Z1447⟩,(R (R Z2740 u54 54) u55 55),(R Z4660 u117 117)⟩,⟨⟨(R u71 Z331 71),Z6272,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u106 Z1755 106),Z3319,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩,⟨⟨Z646,Z6620,Z646,Z646⟩,(R Z1975 u110 110),Z3619,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u52 Z974 52),Z6895,(R u52 Z974 52),(R u52 Z974 52)⟩,Z2412,(R Z4146 u84 84),(R (R (R Z5583 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6028 u55 55),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1554,(R Z7714 u24 24),Z1554,Z1554⟩,(R u121 Z2955 121),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z6356 u85 85),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1817 u107 107),Z3376,(R (R Z5139 u84 84) u107 107)⟩,⟨⟨(R u71 Z745 71),Z6745,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u56 (R u40 Z2042 40) 56),Z3675,(R (R Z5395 u90 90) u109 109)⟩,⟨⟨(R Z1123 u85 85),(R Z7217 u28 28),(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R (R Z2503 u80 80) u110 110),(R Z4308 u90 90),(R (R (R Z5686 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6100 u55 55),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z7827,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,(R u57 Z3034 57),Z4959⟩,⟨⟨(R u106 Z484 106),Z6428,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u52 (R u40 Z1837 40) 52),Z3428,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z6808 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2196,Z3778,Z5426⟩,⟨⟨(R u57 Z1248 57),Z7323,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2608 u116 116) u122 122),(R Z4408 u117 117),(R (R Z5752 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1377,(R Z7515 u24 24),Z1377,Z1377⟩,(R u56 (R u52 Z2672 52) 56),(R Z4594 u107 107)⟩,⟨⟨Z297,Z6208,Z297,Z297⟩,(R u65 Z1704 65),(R u126 Z3197 126),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z6536 u28 28),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R (R Z1923 u109 109) u117 117),Z3564,(R Z5249 u107 107)⟩,⟨⟨Z938,(R Z6882 u55 55),Z938,Z938⟩,Z2310,Z3878,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5972 u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1495 u85 85),(R Z7594 u28 28),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z4680 u117 117)⟩,⟨⟨(R u7 Z336 7),(R Z6296 u80 80),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1765,Z3324,(R Z5097 u84 84)⟩,⟨⟨(R Z651 u109 109),(R Z6652 u55 55),(R Z651 u109 109),(R Z651 u109 109)⟩,(R u40 (R u7 Z1984 7) 40),Z3635,(R Z5321 u90 90)⟩,⟨⟨Z1032,Z6919,Z1032,Z1032⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z4162 u84 84),(R (R (R Z5631 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1577 u15 15) u63 63),(R Z7734 u28 28),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,(R u121 Z2959 121),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R u65 Z424 65),Z6372,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u52 Z1821 52),Z3385,(R Z5143 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6758,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2083,Z3691,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z1127 u85 85),Z7224,(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R u57 Z2509 57),Z4322,Z5696⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6116,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1654,Z3071,(R Z4975 u117 117)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z6452 u24 24) u85 85),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,Z1859,Z3445,(R Z5185 u84 84)⟩,⟨⟨Z875,(R (R Z6818 u24 24) u85 85),Z875,Z875⟩,Z2242,Z3830,Z5462⟩,⟨⟨(R u121 Z1279 121),(R (R Z7332 u24 24) u85 85),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2613,(R Z4440 u109 109),(R Z5796 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7400 u24 24) u80 80),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2657,Z4486⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6144,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u1 Z1663 1),(R (R Z3119 u116 116) u122 122),Z4995⟩,⟨⟨(R u76 Z574 76),(R Z6472 u85 85),(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1870 u104 104) u116 116),Z3471,(R Z5201 u90 90)⟩,⟨⟨Z909,(R Z6831 u24 24),Z909,Z909⟩,(R (R Z2264 u12 12) u42 42),Z3859,(R (R Z5484 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5852 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1391,(R Z7528 u28 28),Z1391,Z1391⟩,(R u52 Z2680 52),(R Z4624 u109 109)⟩,⟨⟨(R u71 Z319 71),Z6240,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u106 Z1743 106),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z609,Z6572,Z609,Z609⟩,(R u40 Z1937 40),Z3609,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨⟨Z958,Z6888,Z958,Z958⟩,(R u62 Z2356 62),Z4116,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5988 u24 24),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u126 Z1530 126),(R Z7604 u55 55),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2938 57),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u71 Z361 71),(R Z6316 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1790,Z3353,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨Z663,Z6713,Z663,Z663⟩,(R u71 Z2016 71),Z3645,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩,⟨⟨Z1047,(R Z6995 u28 28),Z1047,Z1047⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z4182 u84 84),(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6056 u85 85),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z7751 u28 28),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R (R u121 Z2964 121) u122 122),Z4931⟩,⟨⟨Z436,(R Z6404 u85 85),Z436,Z436⟩,Z1827,Z3415,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨(R Z782 u15 15),Z6772,(R Z782 u15 15),(R Z782 u15 15)⟩,(R u106 Z2177 106),Z3729,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z7262,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R u121 Z2542 121),Z4364,(R (R (R Z5724 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5818 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1358,(R Z7457 u80 80),Z1358,Z1358⟩,(R Z2662 u116 116),Z4506⟩,⟨⟨Z268,(R Z6176 u80 80),Z268,Z268⟩,(R u65 Z1692 65),Z3124,(R Z5034 u109 109)⟩,⟨⟨(R u76 Z582 76),(R Z6500 u24 24),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1885,Z3503,(R Z5218 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6849,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u106 (R u76 Z2281 76) 106),Z3866,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5862 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z1430 76),(R Z7575 u85 85),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u56 (R u52 Z2685 52) 56),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u71 Z326 71),(R Z6256 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1750,(R (R Z3315 u120 120) u127 127),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R Z623 u15 15),Z6592,(R Z623 u15 15),(R Z623 u15 15)⟩,(R (R Z1971 u104 104) u110 110),Z3615,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6892,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u62 Z2368 62),(R Z4136 u84 84),Z5575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6004,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1542 126),(R Z7631 u55 55),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2947 57),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z387,(R Z6340 u80 80),Z387,Z387⟩,(R Z1813 u107 107),Z3372,(R Z5133 u84 84)⟩,⟨⟨(R Z703 u110 110),(R Z6733 u80 80),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u71 Z2022 71),Z3665,(R (R Z5388 u90 90) u107 107)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z7145,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,(R u40 Z2463 40),Z4232,(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,Z6076,Z164,Z164⟩,⟨Z1606,(R Z7781 u55 55),Z1606,Z1606⟩,(R u57 Z3021 57),(R Z4946 u90 90)⟩,⟨⟨(R u106 Z473 106),Z6416,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u40 Z1831 40),Z3424,(R (R Z5174 u84 84) u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z6795 u24 24),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3754,(R Z5423 u109 109)⟩,⟨⟨Z1235,(R Z7309 u24 24),Z1235,Z1235⟩,(R Z2585 u54 54),(R Z4392 u109 109),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1372,(R (R Z7501 u24 24) u85 85),Z1372,Z1372⟩,(R u56 (R u52 Z2667 52) 56),Z4536⟩,⟨⟨Z294,(R Z6192 u24 24),Z294,Z294⟩,(R u65 Z1700 65),(R u126 (R u121 Z3157 121) 126),Z5040⟩,⟨⟨(R u76 Z592 76),(R Z6521 u24 24),(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1920 u117 117),Z3530,(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z922,(R Z6868 u55 55),Z922,Z922⟩,Z2285,Z3875,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5950 u55 55),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1461,(R Z7590 u28 28),Z1461,Z1461⟩,(R u126 Z2815 126),Z4666⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z6280,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,(R u106 Z1756 106),Z3320,(R Z5090 u84 84)⟩,⟨⟨(R Z647 u109 109),(R Z6628 u55 55),(R Z647 u109 109),(R Z647 u109 109)⟩,(R (R Z1976 u104 104) u110 110),Z3620,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u52 Z980 52),Z6897,(R u52 Z980 52),(R u52 Z980 52)⟩,(R Z2423 u15 15),(R (R Z4154 u84 84) u107 107),(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z6029,Z88,Z88⟩,⟨Z1555,(R Z7727 u24 24),Z1555,Z1555⟩,(R u121 Z2956 121),(R Z4904 u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z6359 u24 24),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1818,Z3380,(R (R Z5140 u84 84) u109 109)⟩,⟨⟨(R u71 Z746 71),Z6748,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u56 (R u40 Z2044 40) 56),Z3677,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127)⟩,⟨⟨(R Z1124 u85 85),Z7218,(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z5689 u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6104,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z7829 u55 55),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z3046 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z493,Z6436,Z493,Z493⟩,Z1846,Z3430,(R Z5181 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6809,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2198,Z3805,(R Z5427 u117 117)⟩,⟨⟨(R u121 Z1274 121),Z7325,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2610 u116 116) u122 122),Z4416,(R (R Z5789 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5842 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,(R Z7516 u24 24),Z1381,Z1381⟩,(R u56 (R u52 Z2673 52) 56),(R Z4595 u107 107)⟩,⟨⟨(R u7 Z306 7),Z6212,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1712,(R u126 Z3199 126),(R Z5058 u84 84)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z6544 u28 28),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z1924,Z3566,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z940,Z6884,Z940,Z940⟩,Z2316,Z3879,(R Z5534 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5976,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1496,(R (R Z7596 u28 28) u55 55),Z1496,Z1496⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),Z4688⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z6300 u80 80),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,Z1770,Z3326,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z652,Z6660,Z652,Z652⟩,(R u40 (R u7 Z1986 7) 40),Z3637,(R Z5335 u90 90)⟩,⟨⟨Z1034,(R Z6921 u24 24),Z1034,Z1034⟩,(R (R Z2449 u107 107) u109 109),(R Z4166 u84 84),(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z7737 u28 28),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,(R u121 Z2960 121),(R Z4914 u84 84)⟩,⟨⟨(R u65 Z427 65),Z6376,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1822,Z3386,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z754 u80 80),Z6760,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u57 Z2095 57),Z3692,(R Z5406 u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z7248 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2512 57),Z4328,(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6120,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1655 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z6456 u28 28) u85 85),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,(R (R Z1865 u104 104) u116 116),Z3446,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127)⟩,⟨⟨Z877,(R Z6820 u85 85),Z877,Z877⟩,Z2247,Z3833,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7333 u28 28) u85 85),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u52 Z2623 52),Z4464,(R Z5797 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1341,(R Z7408 u80 80),Z1341,Z1341⟩,Z2658,Z4490⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6148,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u1 Z1666 1),(R Z3120 u122 122),Z5006⟩,⟨⟨(R u76 Z575 76),(R Z6480 u85 85),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1871,Z3472,(R (R (R Z5207 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6832 u24 24),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2268 u12 12) u42 42),Z3860,(R (R (R Z5487 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1393,(R (R Z7568 u28 28) u85 85),Z1393,Z1393⟩,(R u52 Z2681 52),(R Z4642 u109 109)⟩,⟨⟨(R u71 Z320 71),Z6244,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1744,(R u126 Z3302 126),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z618,Z6576,Z618,Z618⟩,(R u40 Z1939 40),Z3610,(R Z5285 u109 109)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6889 u85 85),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u62 Z2358 62),(R (R Z4118 u63 63) u127 127),(R Z5559 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5992 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u126 Z1535 126),Z7614,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2941 57),(R Z4716 u117 117)⟩,⟨⟨(R u71 Z363 71),(R Z6324 u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1791,Z3355,(R (R Z5129 u84 84) u107 107)⟩,⟨⟨Z683,Z6714,Z683,Z683⟩,(R u71 Z2018 71),Z3647,(R Z5366 u90 90)⟩,⟨⟨Z1049,Z7031,Z1049,Z1049⟩,Z2454,(R Z4184 u84 84),(R Z5655 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z6060 u24 24),Z141,Z141⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z7753 u28 28) u55 55),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4941 u90 90)⟩,⟨⟨Z440,(R Z6408 u24 24),Z440,Z440⟩,(R u52 Z1828 52),Z3417,(R (R Z5166 u84 84) u109 109)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z6778 u55 55),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3732,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z7277 u55 55),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,(R u121 Z2547 121),(R (R Z4366 u63 63) u127 127),(R Z5730 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5821 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1360,(R Z7458 u80 80),Z1360,Z1360⟩,(R Z2663 u116 116),Z4508⟩,⟨⟨Z269,Z6180,Z269,Z269⟩,(R u65 Z1694 65),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨(R u76 Z586 76),(R Z6508 u24 24),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1888,Z3505,Z5220⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6856,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u106 Z2282 106),Z3868,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5868 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z1439 76),(R (R Z7578 u24 24) u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u52 Z2686 52),Z4656⟩,⟨⟨(R u71 Z327 71),Z6260,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u106 Z1752 106),Z3317,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R Z625 u15 15),(R Z6600 u55 55),(R Z625 u15 15),(R Z625 u15 15)⟩,(R (R Z1972 u104 104) u110 110),Z3616,Z5292⟩,⟨⟨(R Z969 u87 87),Z6893,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2401,(R Z4142 u84 84),(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6008,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1546 126),(R (R Z7634 u24 24) u85 85),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2948 57),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z6348 u55 55) u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1815 u107 107),Z3373,(R Z5136 u84 84)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6740,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R u71 Z2023 71),Z3666,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127)⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z7175,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,(R u40 Z2472 40),(R (R Z4252 u63 63) u127 127),(R (R (R Z5679 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6080,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z7791,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z3022 57),Z4955⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z6420,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,(R u52 (R u40 Z1835 40) 52),Z3425,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6796 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2193,Z3756,Z5424⟩,⟨⟨(R u57 Z1239 57),(R Z7320 u85 85),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2605,Z4393,(R (R Z5737 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5833 u109 109) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1373,(R (R Z7512 u24 24) u28 28),Z1373,Z1373⟩,(R u52 Z2670 52),Z4548⟩,⟨⟨Z295,(R Z6196 u28 28),Z295,Z295⟩,(R u65 Z1701 65),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z6524 u24 24),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R (R Z1921 u109 109) u117 117),Z3531,Z5241⟩,⟨⟨Z926,Z6871,Z926,Z926⟩,(R u76 Z2286 76),Z3876,(R Z5513 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5964,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1464,(R Z7591 u28 28),Z1464,Z1464⟩,(R u126 Z2816 126),Z4668⟩,⟨⟨Z334,Z6284,Z334,Z334⟩,(R u106 Z1758 106),Z3321,(R Z5095 u84 84)⟩,⟨⟨(R Z649 u109 109),Z6632,(R Z649 u109 109),(R Z649 u109 109)⟩,Z1977,Z3632,(R Z5308 u117 117)⟩,⟨⟨(R u52 Z986 52),Z6898,(R u52 Z986 52),(R u52 Z986 52)⟩,(R (R Z2425 u15 15) u63 63),(R (R Z4156 u84 84) u107 107),(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6031,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1564,(R (R Z7729 u24 24) u55 55),Z1564,Z1564⟩,(R u121 Z2957 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z6364 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u40 Z1819 40),Z3382,(R Z5141 u84 84)⟩,⟨⟨(R u71 Z748 71),Z6756,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u56 (R u40 Z2047 40) 56),Z3689,(R Z5397 u90 90)⟩,⟨⟨(R Z1125 u85 85),Z7220,(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z4312 u63 63) u90 90) u127 127),Z5691⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6108,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1637,(R Z7831 u55 55),Z1637,Z1637⟩,(R u121 Z3048 121),Z4968⟩,⟨⟨Z509,Z6440,Z509,Z509⟩,Z1848,Z3441,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z859 u85 85),Z6811,(R Z859 u85 85),(R Z859 u85 85)⟩,Z2200,Z3806,(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u121 Z1276 121),Z7326,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2611 u122 122),(R (R Z4420 u63 63) u127 127),(R (R (R Z5792 u107 107) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5846 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,(R Z7518 u24 24),Z1384,Z1384⟩,(R u56 (R u52 Z2677 52) 56),(R Z4600 u107 107)⟩,⟨⟨(R u7 Z316 7),Z6224,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1734 u42 42),(R u126 Z3201 126),(R Z5060 u84 84)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6548 u28 28),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u40 Z1925 40),Z3568,(R Z5259 u107 107)⟩,⟨⟨Z941,Z6885,Z941,Z941⟩,Z2318,Z3881,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5977,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1497 u85 85),Z7598,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z6304 u80 80) u85 85),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1787,Z3328,(R Z5113 u84 84)⟩,⟨⟨Z653,Z6664,Z653,Z653⟩,(R u7 Z1990 7),Z3641,(R Z5346 u90 90)⟩,⟨⟨Z1038,(R Z6948 u24 24),Z1038,Z1038⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z4168 u84 84),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6044 u80 80),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z7738 u28 28),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R u121 Z2961 121),(R Z4915 u84 84)⟩,⟨⟨(R u65 Z428 65),Z6380,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u40 Z1823 40),Z3388,(R (R (R Z5157 u84 84) u107 107) u109 109)⟩,⟨⟨Z774,Z6761,Z774,Z774⟩,(R u121 (R u106 Z2117 106) 121),Z3696,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R Z7254 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2518 57),(R Z4334 u107 107),(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6124 u85 85),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1656 u80 80),Z3104,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z519 u15 15),(R Z6460 u85 85),(R Z519 u15 15),(R Z519 u15 15)⟩,(R Z1866 u104 104),Z3447,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨Z879,(R Z6822 u85 85),Z879,Z879⟩,Z2248,Z3835,(R (R Z5473 u107 107) u109 109)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z7353 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2629,(R (R Z4466 u63 63) u127 127),(R (R Z5798 u107 107) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19419 ok19419)
