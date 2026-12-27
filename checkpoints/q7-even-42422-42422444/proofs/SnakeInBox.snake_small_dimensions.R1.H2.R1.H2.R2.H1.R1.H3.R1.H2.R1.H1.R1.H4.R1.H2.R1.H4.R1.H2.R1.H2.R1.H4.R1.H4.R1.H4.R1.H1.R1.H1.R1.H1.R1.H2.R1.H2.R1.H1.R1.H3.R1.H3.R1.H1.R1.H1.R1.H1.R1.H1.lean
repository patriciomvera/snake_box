import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035913685262712860) (lf 936849887898239002) (lf 57349)) (node (lf 100617059360931) (lf 900822184887795752) (lf 100617059360931) (lf 100617059360931)) (node (lf 15906513101) (lf 9150503900445091135552) (lf 15906513101) (lf 15906513101)) (node (lf 2023651) (lf 16846225584) (lf 2023651) (lf 2023651))) (node (node (lf 221195) (lf 1116992772475125814) (lf 936838888352776228) (lf 221195)) (node (lf 3959857203) (lf 900814490588217388) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 8412724220483030745172) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 7453178234893030866952) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 16643981319) (lf 15570698328) (lf 12013707411)) (node (lf 1432179870104240174) (lf 1008918473160097844) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 53332690018337) (lf 1103463281961631756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 738667307118805004) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 8265042150715703230492) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276964814980) (lf 119858981978166) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 136904835915977) (lf 16845766688) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 7674593213570546450452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597573) (lf 136348502523944) (lf 127554489204768) (lf 1597573)) (node (lf 58827831877675) (lf 13422362664) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1026926275271098432) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 1103492972131467326) (lf 2007269) (lf 2007269))) (node (node (lf 112710479126669) (lf 12482723851) (lf 909818390100131878) (lf 112710479126669)) (node (lf 34638307581975) (lf 8486484153190006341676) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830104774) (lf 1026940568922259546) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260681) (lf 7674593206973476683784) (lf 3260681) (lf 3260681))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 127557308973136) (lf 14295474325)) (node (lf 1581121) (lf 123152416636980) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1130534357749841932) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 76971719786508) (lf 3473723) (lf 3473723))) (node (node (lf 1297071879269613584) (lf 9150566931048665137180) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 48933703852103) (lf 8265006138411358617658) (lf 48933703852103) (lf 48933703852103)) (node (lf 893035) (lf 1130507971080994852) (lf 893035) (lf 893035)) (node (lf 3457387) (lf 891797393312530454) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 936857579513495584) (lf 1409392645)) (node (lf 130304007577765) (lf 15033172008) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465225) (lf 8265123239698251857992) (lf 5436465225) (lf 5436465225)) (node (lf 206716307144792) (lf 1130534361642156102) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1071961172301299754) (lf 1302673)) (node (lf 1107989974220161190) (lf 918834384642424884) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 15033253984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 127555697967112) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 85769020932124) (lf 1044949476047454278) (lf 1269787)) (node (lf 1597507) (lf 8412553067204515938358) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105700) (lf 137999849668630) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3211591) (lf 909828289194442764) (lf 3211591) (lf 3211591))) (node (node (lf 1017911383462019235) (lf 136349911810076) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 1130517866820010022) (lf 7449960527) (lf 7449960527)) (node (lf 3375481) (lf 11811880982) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 136347495333899) (lf 909817289648717860) (lf 319495)) (node (lf 11879702695) (lf 11543150636) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 1008918473831350348) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056381) (lf 138004683096174) (lf 2056381) (lf 2056381))) (node (node (lf 5435957261) (lf 125353654567012) (lf 909831590145245246) (lf 5435957261)) (node (lf 1126004373065261210) (lf 900825483422728244) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832738461) (lf 1130488177992351752) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 666609712812425228) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 7527109337371195686940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369609411) (lf 8265060179407863906358) (lf 15369609411) (lf 15369609411)) (node (lf 135805324288199) (lf 137999044395034) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 81369766215700) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 119852807651368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 123157785346106) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 138003608223786) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 792723704705744922) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 855768597501820954) (lf 548869)) (node (lf 819750800901554310) (lf 102261695397928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906480269) (lf 954868681233039424) (lf 15906480269) (lf 15906480269)) (node (lf 2056403) (lf 138001998348358) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 864793392365174842) (lf 855780697364217894) (lf 1269899)) (node (lf 12282388643) (lf 8265060173910305767468) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650685304852) (lf 123159530176596) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260675) (lf 101164196823048) (lf 3260675) (lf 3260675))) (node (node (lf 945853788618653843) (lf 774704900767809564) (lf 909831590682116158) (lf 945853788618653843)) (node (lf 106115691405487) (lf 1008922871206674484) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315872) (lf 1130488178260787212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 6125012663782550487052) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873428) (lf 109961632350236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630151012419) (lf 9150593966940080570422) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108541542600) (lf 138001460477984) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162467) (lf 127555161194516) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597575) (lf 94567328546860) (lf 108863462883360) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 1117004865827602472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 126456722931776) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 1130517868430622782) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 12885426187) (lf 936839987864404006) (lf 112711552966797)) (node (lf 11437512784544503578646) (lf 9150593961442522431532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 9150621008329054142554) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 101166882029576) (lf 3195149) (lf 3195149))) (node (node (lf 1252030384766599174) (lf 8043555121041219354652) (lf 7674737351848366751806) (lf 1252030384766599174)) (node (lf 106115691421881) (lf 1117018059967332404) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024035) (lf 1130494775867523092) (lf 6913024035) (lf 6913024035)) (node (lf 3244351) (lf 1044925282898968588) (lf 3244351) (lf 3244351))) (node (node (lf 10625756967207516209168) (lf 1008892085552283676) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1477229061658451976) (lf 9150449853951027707962) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 893029) (lf 134705745002532) (lf 893029) (lf 893029)) (node (lf 3342703) (lf 111055640723478) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 109960223064116) (lf 127556905418784) (lf 10000343173)) (node (lf 1062952877965025444) (lf 15301640232) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510223437) (lf 9150593976835685220424) (lf 6510223437) (lf 6510223437)) (node (lf 1121531563521933496) (lf 138004280197194) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433739) (lf 1008926172627337306) (lf 111056580591658) (lf 1433739)) (node (lf 16711688377) (lf 1026920777309929524) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 1117018059967381604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 855758701897170952) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 7379517370382741323804) (lf 8191291228506517274698) (lf 50031738707987)) (node (lf 1630403) (lf 7379562420672666271798) (lf 1630403) (lf 1630403)) (node (lf 15369789605) (lf 138001460477974) (lf 15369789605) (lf 15369789605)) (node (lf 3457353) (lf 7453340366678639755276) (lf 3457353) (lf 3457353))) (node (node (lf 24741763391493) (lf 918828887084204072) (lf 24741763391493) (lf 24741763391493)) (node (lf 58829040083011) (lf 954865382698156090) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076833871) (lf 138004279902246) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473785) (lf 12348751894) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 425995) (lf 891809494249029668) (lf 1630343)) (node (lf 16040452263) (lf 8412535047308448284716) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 9150611993433217990732) (lf 5704933395) (lf 5704933395)) (node (lf 2007277) (lf 630578720528236552) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 15301640199) (lf 936857585956028486) (lf 9731940489)) (node (lf 12685107373) (lf 1008911876090232884) (lf 12685107373) (lf 12685107373)) (node (lf 192420978090062) (lf 137997836435464) (lf 192420978090062) (lf 192420978090062)) (node (lf 3162407) (lf 792714907673067532) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 8412553052910864777244) (lf 1286173) (lf 1286173)) (node (lf 13758963845) (lf 112162400469046) (lf 13758963845) (lf 13758963845)) (node (lf 127008828350631) (lf 1130512368456482842) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227993) (lf 7010456383720266088468) (lf 3227993) (lf 3227993))) (node (node (lf 30239321546787) (lf 136347495333928) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 1035930175990972474) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 12349472891) (lf 1007699) (lf 1007699)) (node (lf 774704907143184412) (lf 7453232287984164061210) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286739) (lf 9328558120) (lf 909811793030365210) (lf 286739)) (node (lf 8486322024707295297670) (lf 981890277923356712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8412697187890150195264) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 138002669437008) (lf 1728691) (lf 1728691))) (node (node (lf 24740957888517) (lf 981886982408585274) (lf 127555161341990) (lf 24740957888517)) (node (lf 837769598262853778) (lf 9150503889449974857772) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 126458065109076) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 74772696530952) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 864776894657396764) (lf 909835988728627270) (lf 46732801187861)) (node (lf 105015911309487) (lf 1008926169741606964) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490641) (lf 138000521592844) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 7453178237092054122508) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 125356540198966) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030211084331) (lf 138003608223776) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506533) (lf 7674755343157132083220) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 918828891312324652) (lf 108863999754272) (lf 1335443)) (node (lf 59926403964965) (lf 1026937269984591912) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 7822338331533634011208) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 134705745215550) (lf 16712130743) (lf 16712130743))) (node (node (lf 7527046286980976582794) (lf 954875280517398604) (lf 108863462883370) (lf 7527046286980976582794)) (node (lf 105015777091751) (lf 9150611975841031946284) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 136354072559706) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 936845488643768328) (lf 3162383) (lf 3162383))) (node (node (lf 1252030384766599174) (lf 819740897712701468) (lf 1044946176975650878) (lf 1252030384766599174)) (node (lf 141300197744817) (lf 868404) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 1130512368053829652) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 101164465340428) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035271) (lf 8043681238323460374586) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693613) (lf 96768164323366) (lf 7315693613) (lf 7315693613)) (node (lf 3457393) (lf 909817289648668694) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 119856096297012) (lf 15569977376) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 16643981352) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 13422641224) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007675) (lf 1130525566220091472) (lf 1007675) (lf 1007675))) (node (node (lf 1695879) (lf 14630871130) (lf 15569977386) (lf 1695879)) (node (lf 32439015923739) (lf 864793387331960884) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 136354877866086) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 1044946173351772168) (lf 3244315) (lf 3244315))) (node (node (lf 10404369013426299748362) (lf 8264961085922410414108) (lf 1071967769371279434) (lf 10404369013426299748362)) (node (lf 13624729795) (lf 105565330604086) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 138003608223766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375437) (lf 7674755338759085572108) (lf 3375437) (lf 3375437))) (node (node (lf 55528088969221) (lf 1116987273641295912) (lf 55528088969221) (lf 55528088969221)) (node (lf 99739700883462732043010058) (lf 8412697184591615311930) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040706222) (lf 138001460477994) (lf 16040706222) (lf 16040706222)) (node (lf 3219847) (lf 936859778536783894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 918834388602028086) (lf 127555161325604) (lf 9740205138888510980100)) (node (lf 106114751766673) (lf 102266124582956) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 1117004865827848268) (lf 14698586323) (lf 14698586323)) (node (lf 1810621) (lf 693629111150755848) (lf 1810621) (lf 1810621))) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 936859784979284042) (lf 14026940553)) (node (lf 12684992669) (lf 12885426228) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195679) (lf 909801899371872264) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 7453151215494289850380) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 7379562406379015110684) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674957) (lf 8486457137089800208438) (lf 15369674957) (lf 15369674957)) (node (lf 135805189808295) (lf 1130517866014703642) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 1044919785877618708) (lf 3440987) (lf 3440987))) (node (node (lf 30239724199971) (lf 900819985864507432) (lf 30239724199971) (lf 30239724199971)) (node (lf 12249124497688531386380) (lf 7527172407557188288576) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 679987) (lf 138002266718282) (lf 679987) (lf 679987)) (node (lf 819740903416971292) (lf 936833390257455130) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1106053) (lf 125353386082344) (lf 127554354970656) (lf 1106053)) (node (lf 162730472685576) (lf 105560230330408) (lf 162730472685576) (lf 162730472685576)) (node (lf 6375989323) (lf 8412724209487914467392) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 138004682702958) (lf 958565) (lf 958565))) (node (node (lf 81000833945388945089052676) (lf 102263641948218) (lf 7453340380972290916390) (lf 81000833945388945089052676)) (node (lf 11363716796102272647188) (lf 954857686116761644) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14899888326) (lf 8486511200076538052698) (lf 14899888326) (lf 14899888326)) (node (lf 3383707) (lf 7453223270889304653832) (lf 3383707) (lf 3383707))) (node (node (lf 10537312403) (lf 1008892084880736284) (lf 127556906319946) (lf 10537312403)) (node (lf 864796144299327646) (lf 1117012562409111604) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1153045214564942032) (lf 1130514566540247052) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 101164465258508) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732817) (lf 8265123215508996046876) (lf 35736342732817) (lf 35736342732817)) (node (lf 15503777987) (lf 7379562422871689527354) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609034) (lf 96768030105636) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457383) (lf 1044949472692011028) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 1026915279751708683) (lf 15570763808) (lf 1089541)) (node (lf 1351139264859291660) (lf 1008926169741606952) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 1130517868967493702) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 112159515033676) (lf 111063023042602) (lf 647215)) (node (lf 9076653869361651925158) (lf 1116987273641803820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696389844703002650) (lf 1035951066711900256) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293455) (lf 855785093397463048) (lf 3293455) (lf 3293455))) (node (node (lf 1507476) (lf 981870486713958428) (lf 1044946177512521798) (lf 1507476)) (node (lf 1153027620231151800) (lf 7527109351664846848054) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1035953273856082082) (lf 1130534358286712852) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 891809492638416908) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 9150620974244193681436) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 7822338323837052616762) (lf 14027399305) (lf 14027399305)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 11811504150) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1351813) (lf 126452897726516) (lf 792724804888477732) (lf 1351813)) (node (lf 7449468971) (lf 1008900880973856812) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 954875278302806092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 208915397509228) (lf 138004682096728) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 12349472856) (lf 7600842271574581133446)) (node (lf 103916399648923) (lf 1008908577555300404) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 137999850315814) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 127552476348424) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558611) (lf 9150404801462079504412) (lf 1044957173300052048) (lf 102814874558611)) (node (lf 15235375299) (lf 8265042165009354391606) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 137999044313114) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 1071984264059142156) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 105557411659816) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 119859250413626) (lf 113813212455107) (lf 113813212455107)) (node (lf 24696963180) (lf 111058929401898) (lf 24696963180) (lf 24696963180)) (node (lf 3441021) (lf 855768595756744730) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13490069641) (lf 1035927978913873974) (lf 7453340379872779288612) (lf 13490069641)) (node (lf 105564995960976) (lf 105564659515436) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728707) (lf 8412697198885266473044) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 74772696449032) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 136348770959466) (lf 1071967773800644682) (lf 1812111379)) (node (lf 35738356244527) (lf 1008916274136809524) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 1130525561388253192) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 1044916486805815308) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305586188) (lf 864776897476165660) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026937276964864194) (lf 8265123229802647207990) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 9076870068535266164902) (lf 1130534358689366042) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211615) (lf 936830091722489876) (lf 3211615) (lf 3211615))) (node (node (lf 88859811084653856798556166) (lf 1035927976698888232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 109964048269376) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007267) (lf 11812167768) (lf 2007267) (lf 2007267)) (node (lf 954848891969896476) (lf 909823892087455770) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 90117) (lf 85769020735495) (lf 101165405241370) (lf 90117)) (node (lf 127005338427555) (lf 954865381221548072) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027432077) (lf 112163071557696) (lf 14027432077) (lf 14027432077)) (node (lf 2023635) (lf 138004682637422) (lf 2023635) (lf 2023635))) (node (node (lf 352267) (lf 12214919222) (lf 1071984265669754916) (lf 352267)) (node (lf 3557187603) (lf 9150485875051465343020) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 8486511196778003169364) (lf 48933972369429) (lf 48933972369429)) (node (lf 3219847) (lf 693629115311538184) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 16644104312) (lf 130853695766616) (lf 14161191059)) (node (lf 1432179870104207406) (lf 112157300195380) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 53332689952801) (lf 666609718919331852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326251) (lf 96766418665484) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 8412616103305648078876) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276964864132) (lf 8412724203990356328502) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 136904835899593) (lf 12349038624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 909808493555695636) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138823) (lf 136348770959400) (lf 111055640805408) (lf 1138823)) (node (lf 58827831894059) (lf 1008918473160097832) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 9150611986836148224064) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 909831586588475454) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 12483387450) (lf 8191264187117543702566) (lf 112711552868493)) (node (lf 65425170161703) (lf 981879283881033772) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 9150612001129799385178) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 1044926382142177288) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 10469310492) (lf 1071971072872398928) (lf 14295408773)) (node (lf 21475369022) (lf 1117015860944044084) (lf 21475369022) (lf 21475369022)) (node (lf 7181475939) (lf 137998641578004) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 127552744325132) (lf 3506491) (lf 3506491))) (node (node (lf 1297089471455658000) (lf 119857237147676) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 44535120453641) (lf 8412580091001303466042) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 1130512369127571492) (lf 7315742821) (lf 7315742821)) (node (lf 3506539) (lf 909811792090447894) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 100064618266676) (lf 108857557303328) (lf 2483134469)) (node (lf 103915728511117) (lf 1035953265466703912) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223439) (lf 981894677043822664) (lf 6510223439) (lf 6510223439)) (node (lf 141303956185273) (lf 1130517869235929162) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433745) (lf 14227767303) (lf 909835981346619434) (lf 1433745)) (node (lf 12953526455) (lf 954863182198259764) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 136354475212896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7305766411889671651336) (lf 3211543) (lf 3211543))) (node (node (lf 32437539397651) (lf 1116978477548339228) (lf 999907975236354118) (lf 32437539397651)) (node (lf 5033746499) (lf 837769593363054646) (lf 5033746499) (lf 5033746499)) (node (lf 1603345246266892324) (lf 16844668950) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3227975) (lf 936849886958714892) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 94561490010152) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 8265096210403906191418) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960495) (lf 1130525563401519142) (lf 7449960495) (lf 7449960495)) (node (lf 3408249) (lf 15570698262) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 136348770959412) (lf 127554355019812) (lf 581639)) (node (lf 12819243183) (lf 7379517379178834346028) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 9150593979034708475980) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 5460866824533992112136) (lf 2105581) (lf 2105581))) (node (node (lf 2214731785) (lf 1117018059967332359) (lf 104465416519742) (lf 2214731785)) (node (lf 1126003273486450842) (lf 918839882200645684) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 137997836353544) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 6051198665889813790732) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539944263818) (lf 7822257242551085383708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369674947) (lf 8412634131997808754742) (lf 15369674947) (lf 15369674947)) (node (lf 128108608413863) (lf 138000521707546) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 6125012668180596998164) (lf 3490133) (lf 3490133))) (node (node (lf 125355399856260) (lf 123151745187880) (lf 125355399856260) (lf 125355399856260)) (node (lf 981897982156300426) (lf 1026922976736215098) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 16846225450) (lf 974931) (lf 974931)) (node (lf 9329000455) (lf 7453223280784909303834) (lf 9329000455) (lf 9329000455))))) (node (node (node (node (lf 155659) (lf 10469212171) (lf 891797394520850458) (lf 155659)) (node (lf 1035923583015338118) (lf 1116994970222805032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 9150539929242110165056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 111063023394890) (lf 2056371) (lf 2056371))) (node (node (lf 1663115) (lf 918836587893719098) (lf 891809494383247398) (lf 1663115)) (node (lf 12282388627) (lf 8412634126500250615852) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650886656020) (lf 1026937270387376212) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3285391) (lf 891787497707929608) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 85765396955164) (lf 936853188446388286) (lf 1220629)) (node (lf 106115691405471) (lf 1026937269984591924) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457250336) (lf 137998104789004) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375413) (lf 693631311247785996) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873420) (lf 918820093004709916) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027628456416746422278) (lf 123157516910646) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1117020816129425608) (lf 138001997414432) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 909828289731313684) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 819749699241558060) (lf 111062486171680) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 13690830888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 1116998268758081600) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 104461457096766) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 954873081225707592) (lf 1044949473899970598) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 123156845821996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346960968) (lf 126458467762266) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244301) (lf 855780695350951944) (lf 3244301) (lf 3244301))) (node (node (lf 152833659912198) (lf 8412490002516081475612) (lf 891817185730150462) (lf 152833659912198)) (node (lf 106115691421873) (lf 15301640244) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181459523) (lf 137998641741844) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 7453232280287582666764) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 9150593952646429409308) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 105565599039546) (lf 14027399367) (lf 14027399367)) (node (lf 893005) (lf 127554355683364) (lf 893005) (lf 893005)) (node (lf 3375473) (lf 5905842198) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074084997) (lf 112159246352436) (lf 1071967769371164704) (lf 11074084997)) (node (lf 1062946280693858444) (lf 15435874344) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223433) (lf 123158724870216) (lf 6510223433) (lf 6510223433)) (node (lf 2056315) (lf 1130534361910591562) (lf 2056315) (lf 2056315))) (node (node (lf 1695883) (lf 119856096428122) (lf 999910174259494954) (lf 1695883)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 15301689444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326231) (lf 7674737322161552801800) (lf 3326231) (lf 3326231))) (node (node (lf 10404224881745549475850) (lf 7527091322972686172188) (lf 1044949476315889738) (lf 10404224881745549475850)) (node (lf 1663171) (lf 7527136373262611120182) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 138001997414422) (lf 15906709733) (lf 15906709733)) (node (lf 3195211) (lf 855760900920426508) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 1008900880973791272) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 9150539925943575281722) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 1130534359494672422) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 15570763798) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 1138740) (lf 909823892758544420) (lf 1122313)) (node (lf 16040583343) (lf 819749697295401004) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 125358016593996) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 1044912088490803208) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 15301927012) (lf 108863463030854) (lf 11879456909)) (node (lf 12685107357) (lf 1026926274868150324) (lf 12685107357) (lf 12685107357)) (node (lf 192420910940238) (lf 138000521560072) (lf 192420910940238) (lf 192420910940238)) (node (lf 3211559) (lf 828743704692031500) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 837755299711893532) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674953) (lf 8043735279319965663286) (lf 15369674953) (lf 15369674953)) (node (lf 135805726941383) (lf 909811794976522266) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342681) (lf 7453178241490100633620) (lf 3342681) (lf 3342681))) (node (node (lf 56627600613411) (lf 426024) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921869) (lf 126456320278586) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 16845832368) (lf 1007667) (lf 1007667)) (node (lf 85770967089180) (lf 747682206444732442) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 548883) (lf 102263909990440) (lf 1044946174559731738) (lf 548883)) (node (lf 22542605918217) (lf 1008911876090232872) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 981890278997311552) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 138003608961118) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217674757) (lf 981886982677020730) (lf 1071953479478394918) (lf 42334217674757)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967005383) (lf 14227947604) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 127552475889672) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 900805692213231644) (lf 936857586492899398) (lf 46732801122309)) (node (lf 105015911309471) (lf 1026940568519524404) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564942032) (lf 138001058463756) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 7674539165976971395084) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 954848890023739420) (lf 14966579355) (lf 14966579355)) (node (lf 13490512067) (lf 126456051843126) (lf 13490512067) (lf 13490512067)) (node (lf 59930564976683) (lf 138004682096672) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 909808494495481876) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 111063023042592) (lf 1597587)) (node (lf 59926403964941) (lf 116555346772008) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714439) (lf 918844282260521032) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 138004280098878) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980775231620) (lf 981896878281670732) (lf 111062486171690) (lf 7527046286980775231620)) (node (lf 135802505339063) (lf 125355869110316) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905947) (lf 1026943867457142880) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 96766150770696) (lf 3211535) (lf 3211535))) (node (node (lf 12416360585) (lf 837755296490618908) (lf 8781560010671462629438) (lf 12416360585)) (node (lf 106115557171377) (lf 16643981364) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 1130514567077117972) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 909804095509184524) (lf 3408193) (lf 3408193))) (node (node (lf 3422871587) (lf 9150611967044938924060) (lf 3422871587) (lf 3422871587)) (node (lf 114912455614601) (lf 8265042167208377647162) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 138000521805862) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 127554354970646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 123154631229492) (lf 127558247759904) (lf 1155205)) (node (lf 1433647) (lf 819749693805723692) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 136352864600136) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056411) (lf 134705745363024) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 123154631311456) (lf 108864000622662) (lf 1433759)) (node (lf 11585104751532957909034) (lf 900822184887795764) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853197) (lf 16643981418) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 936823495189987336) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 8412535038512355262492) (lf 1071984268219891786) (lf 87421711769747)) (node (lf 14161600707) (lf 7527172402059630149686) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 16443572246) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 8781559983183671934988) (lf 3391821) (lf 3391821))) (node (node (lf 29140078338053) (lf 11543085096) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291179273090748661770) (lf 8486484160886587736122) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 138001997414442) (lf 131407076245678) (lf 131407076245678)) (node (lf 3375485) (lf 130857453862934) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605864921497911300) (lf 918834388870463542) (lf 909828290805055524) (lf 79791760605864921497911300)) (node (lf 864788446912544912) (lf 8412580083304722071596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 13691076684) (lf 14295916739) (lf 14295916739)) (node (lf 9445858999802391134396) (lf 738665108095549448) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14027202705) (lf 15436144742) (lf 111062486286410) (lf 14027202705)) (node (lf 864795044787617948) (lf 918844280247222324) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101321423) (lf 909801899774525448) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 7674512144379207122956) (lf 3408169) (lf 3408169))) (node (node (lf 1279039888305635348) (lf 8043645193033766928412) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295867525) (lf 954863183674900534) (lf 14295867525) (lf 14295867525)) (node (lf 9076870068535266394310) (lf 137999044771866) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 81366679289876) (lf 3473755) (lf 3473755))) (node (node (lf 56628540137507) (lf 954863182198259752) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495254455082893324) (lf 8412616123096857378880) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 111830139851395718072385586) (lf 114361021456464) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 837755301926486044) (lf 84668301262874) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138821) (lf 125353654517800) (lf 96768163627040) (lf 1138821)) (node (lf 162730472669192) (lf 1116998268757737512) (lf 162730472669192) (lf 162730472669192)) (node (lf 7449731147) (lf 1008911876761583680) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 891817187676307518) (lf 958549) (lf 958549))) (node (node (lf 81000834017446539126980612) (lf 102263910383674) (lf 7453376409769309945894) (lf 81000834017446539126980612)) (node (lf 1387172460461588500) (lf 9150539918246993887276) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16510599378) (lf 1008926170412744794) (lf 16510599378) (lf 16510599378)) (node (lf 3178761) (lf 1044925282630533128) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 1026906483658653724) (lf 1071967774337515594) (lf 14295408787)) (node (lf 864796144299262110) (lf 14630469684) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668560) (lf 1130517865075179532) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 855760899175350284) (lf 3359035) (lf 3359035))) (node (node (lf 53328528777233) (lf 8412697168098940895260) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503843527) (lf 7527136375461634375738) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609002) (lf 138000521789476) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359083) (lf 1071984264596013076) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 909831583300042784) (lf 872488965)) (node (lf 1351139264859242508) (lf 119853881704488) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 44535523156041) (lf 954873079279550536) (lf 44535523156041) (lf 44535523156041)) (node (lf 1693419988264583256) (lf 1130525565549002822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9961593105863934033926) (lf 13690830859) (lf 114361557975082) (lf 9961593105863934033926)) (node (lf 1107989974287311026) (lf 11543593004) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12765696389844702937114) (lf 9150621011627589025888) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326223) (lf 891813890416492552) (lf 3326223) (lf 3326223))) (node (node (lf 12349243528) (lf 1008892084880834588) (lf 8781560015069509140550) (lf 12349243528)) (node (lf 1153027620231151792) (lf 7822257256844736544822) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 137999044263958) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 909823891147931660) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 15638012041) (lf 8265060181606887161914) (lf 15638012041) (lf 15638012041)) (node (lf 130307430383788) (lf 909818392046288934) (lf 130307430383788) (lf 130307430383788)) (node (lf 3391859) (lf 111055640805398) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 9329000500) (lf 7453232293481722200100) (lf 1105927)) (node (lf 4228243495) (lf 1026915279751774252) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 116561923440716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105595) (lf 138004280361054) (lf 2105595) (lf 2105595))) (node (node (lf 1187857) (lf 15033171979) (lf 15570763952) (lf 1187857)) (node (lf 105015911276699) (lf 1026922976333217844) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304989) (lf 138002266234954) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 1071984263790706696) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603027) (lf 100066027552796) (lf 1071984268622544976) (lf 120407060603027)) (node (lf 14295834819) (lf 9150485880549023481910) (lf 14295834819) (lf 14295834819)) (node (lf 128108608643271) (lf 1130493676758532122) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 693635708220522516) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 109955995041832) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 8412724206189379584058) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317522370640) (lf 138002265882666) (lf 202317522370640) (lf 202317522370640)) (node (lf 3473789) (lf 909811792090497050) (lf 3473789) (lf 3473789)))) (node (node (node (lf 900799099506311300) (lf 100064618692662) (lf 1044939578160955428) (lf 900799099506311300)) (node (lf 105564995944592) (lf 7527172396562072010796) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 8486484175180238897236) (lf 1728659) (lf 1728659)) (node (lf 141303889002688) (lf 6051225685288554807304) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812127763) (lf 1106026) (lf 114361021169744) (lf 1812127763)) (node (lf 35738356211759) (lf 1026930672914726964) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926708908190) (lf 134705744773128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284611940484) (lf 8412697182392592056374) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 9076870067985174806694) (lf 137999715434528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 81369766297620) (lf 3277151) (lf 3277151))) (node (node (lf 88859811120682653817520134) (lf 1116992771199516712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 8265060184905422045248) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 138003608895582) (lf 2007251) (lf 2007251)) (node (lf 954848892238331932) (lf 96767358730266) (lf 954848892238331932) (lf 954848892238331932)))))) (node (node (node (node (node (lf 155653) (lf 85771235967004) (lf 127555698114586) (lf 155653)) (node (lf 127005875298467) (lf 1008908577555300392) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 8265096213702441074752) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 134702926594110) (lf 2023603) (lf 2023603))) (node (node (lf 614411) (lf 12214951990) (lf 909818389160345638) (lf 614411)) (node (lf 3959873587) (lf 109962706092076) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650886656082) (lf 1008922871877861460) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3227907) (lf 1044919785072312328) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 16643981323) (lf 130857454403694) (lf 12013756563)) (node (lf 1432179320012849198) (lf 1117004865827602484) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332287299617) (lf 1130484879725854732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 909804095509020684) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 8486403079600620503068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 8486511180285328752694) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 16845832224) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490145) (lf 909823891684802580) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204359) (lf 1105960) (lf 5905924128) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1026932871938015272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 125357211287616) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 1130514569895690302) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 1026926277485690944) (lf 1044946175365038118) (lf 95118293049477)) (node (lf 65425170161687) (lf 119858310889516) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769429) (lf 125358956118106) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 96766150393864) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 774704901304713244) (lf 15570763864) (lf 117108525670533)) (node (lf 175926223028256) (lf 15033172020) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 1130488178797658132) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7674584201973245181964) (lf 3522875) (lf 3522875))) (node (node (lf 1297089473536073756) (lf 8412724189696705167388) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 48933166964745) (lf 8486367067296275890234) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742797) (lf 1130514568150859812) (lf 7315742797) (lf 7315742797)) (node (lf 3211631) (lf 84668301131798) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483200005) (lf 100064886702132) (lf 127556636950560) (lf 2483200005)) (node (lf 130304007577741) (lf 125351439925288) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 119860189937736) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410315284712) (lf 138002265997386) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1695889) (lf 14228185172) (lf 127556636950570) (lf 1695889)) (node (lf 136902151184567) (lf 981884780365135924) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 1035953265735155812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 7453340364479616499720) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 10469408796) (lf 127556637098054) (lf 50029725442067)) (node (lf 5570617411) (lf 9150422830154240180278) (lf 5570617411) (lf 5570617411)) (node (lf 15638241507) (lf 16845766678) (lf 15638241507) (lf 15638241507)) (node (lf 3260743) (lf 101164465717260) (lf 3260743) (lf 3260743))) (node (node (lf 29139809902627) (lf 819749693805658152) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829174317131) (lf 8412670162993851039802) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449927759) (lf 134705745018918) (lf 7449927759) (lf 7449927759)) (node (lf 3424633) (lf 130853695766550) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 425991) (lf 101166882258980) (lf 1122439)) (node (lf 16040468655) (lf 7527091331768779194412) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 123158993305676) (lf 6107603027) (lf 6107603027)) (node (lf 2105565) (lf 792710509358055432) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 1117018059967332363) (lf 127556100948030) (lf 5435957257)) (node (lf 1126004372998078618) (lf 954868679756480564) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034767) (lf 1130493675550572552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277089) (lf 6124985642184786214924) (lf 3277089) (lf 3277089))) (node (node (lf 8043618171440365453450) (lf 8043618171436002656284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295867593) (lf 918834386655871030) (lf 14295867593) (lf 14295867593)) (node (lf 131407143526599) (lf 138001058578458) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 693635709294297108) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642884) (lf 125351036878888) (lf 125355869642884) (lf 125355869642884)) (node (lf 981896882577490058) (lf 9150611983537613340730) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 138004682096682) (lf 974899) (lf 974899)) (node (lf 85770966990876) (lf 738675007189975066) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 286731) (lf 10470121500) (lf 1044943975536443418) (lf 286731)) (node (lf 1035927981061849222) (lf 12482723880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 116561118134336) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 134703731900490) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 954865384644313146) (lf 909823892892762150) (lf 1155085)) (node (lf 12550824099) (lf 8486421102795223040044) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 125358553464916) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 909801896485847048) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 819740897712603164) (lf 104465953390654) (lf 29139004465171)) (node (lf 106115691372719) (lf 1117009263874179124) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401054597152) (lf 1130494775330652172) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 792718206208000012) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 112160655638556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1026920777712959542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093896) (lf 138002265882656) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 7453340371076686266388) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 819749699509993516) (lf 11811880992) (lf 1335435)) (node (lf 1417261) (lf 981901273039798312) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 12885770304) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 138001460691006) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 13422878792) (lf 127554489614374) (lf 7526974222789667537028)) (node (lf 105015777091763) (lf 8486529189186280128556) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549304248956297300) (lf 1117012562409242714) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3260685) (lf 891809492369981448) (lf 3260685) (lf 3260685))) (node (node (lf 1252030384766599174) (lf 774704904928591900) (lf 1044943977952362558) (lf 1252030384766599174)) (node (lf 106115691389105) (lf 15435874356) (lf 106115691389105) (lf 106115691389105)) (node (lf 106993846205060452603936802) (lf 138000521658388) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3309887) (lf 747674509863337996) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 123155772080156) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 7527172404258653405242) (lf 15638012103) (lf 15638012103)) (node (lf 892973) (lf 1130534359360454692) (lf 892973) (lf 892973)) (node (lf 3408241) (lf 90162772344854) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122437) (lf 112159514787892) (lf 114355115524128) (lf 1122437)) (node (lf 1062952877965025420) (lf 136347495776296) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436416017) (lf 125357748158536) (lf 5436416017) (lf 5436416017)) (node (lf 1007723) (lf 134704133767248) (lf 1007723) (lf 1007723))) (node (node (lf 1302663) (lf 14630838362) (lf 127556905418794) (lf 1302663)) (node (lf 1531963) (lf 100062672109620) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 136354743648356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162395) (lf 1044943974328483848) (lf 3162395) (lf 3162395))) (node (node (lf 10404368996933625331722) (lf 7822239228152575868956) (lf 999910174259609674) (lf 10404368996933625331722)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 138002265882646) (lf 15638241445) (lf 15638241445)) (node (lf 3244363) (lf 7453376395475658784780) (lf 3244363) (lf 3244363))) (node (node (lf 29139809902597) (lf 1026915279751708712) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979639883) (lf 116560715481146) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 16845766698) (lf 16040902862) (lf 16040902862)) (node (lf 3539321) (lf 909831583300042774) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 837769590141796359) (lf 936845490522816548) (lf 40134926016521)) (node (lf 1071961176731410598) (lf 100067101294636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107586579) (lf 1035940071595622476) (lf 6107586579) (lf 6107586579)) (node (lf 1941725) (lf 5682263782215928414216) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 15301640203) (lf 999907980739330118) (lf 14026940557)) (node (lf 12953559213) (lf 1035933474257109044) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 138001058430984) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 7010429357724455305228) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 9150422815860589019164) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295834757) (lf 8265096208204882935862) (lf 14295834757) (lf 14295834757)) (node (lf 135805726941351) (lf 909811795379175450) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7674539170375017906196) (lf 3359067) (lf 3359067))) (node (node (lf 30239724216359) (lf 837769590141796392) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 12483117114) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 138001461411902) (lf 811091) (lf 811091)) (node (lf 85771235524636) (lf 96767358353434) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548899) (lf 116557292929064) (lf 127553684307994) (lf 548899)) (node (lf 162730472685604) (lf 1026926274868150312) (lf 162730472685604) (lf 162730472685604)) (node (lf 7449747535) (lf 9150566950839874437184) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 16443572408) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 1026922978950807610) (lf 909828290939273254) (lf 42334217805837)) (node (lf 1387172460461703204) (lf 8265096202707324796972) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716423) (lf 136353669906516) (lf 16577716423) (lf 16577716423)) (node (lf 3482023) (lf 792723703497785352) (lf 3482023) (lf 3482023))) (node (node (lf 10182836931262867980292) (lf 954848888546983964) (lf 127556637884486) (lf 10182836931262867980292)) (node (lf 7084410014100092207262) (lf 1035947767908483124) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709958095056) (lf 1130507969470382092) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522869) (lf 693631314334793740) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 9150539909450900865052) (lf 14966841503) (lf 14966841503)) (node (lf 13893181639) (lf 12214681654) (lf 13893181639) (lf 13893181639)) (node (lf 61030076801067) (lf 1130494776941264932) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 8191264177221939052564) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 981879286095626284) (lf 114361557975072) (lf 1597603)) (node (lf 1351104630041640972) (lf 1117009263874179112) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 9150503904843137646664) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 1130534361105285182) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 1008918476045942860) (lf 11811881002) (lf 385041)) (node (lf 135802102669479) (lf 1035922479409578028) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 9150612004428334268512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 127555161096200) (lf 3244303) (lf 3244303))) (node (node (lf 12349243528) (lf 864776894657495068) (lf 936853182003937342) (lf 12349243528)) (node (lf 141300197695665) (lf 7084387493895012302902) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1130525562193559572) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 76971719868428) (lf 3440961) (lf 3440961))) (node (node (lf 6644097059) (lf 125354795368476) (lf 6644097059) (lf 6644097059)) (node (lf 128106595147913) (lf 8412616119798322495546) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676941) (lf 138001058676774) (lf 15906676941) (lf 15906676941)) (node (lf 3506545) (lf 96768163627030) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074183301) (lf 125353386082356) (lf 130857453862944) (lf 11074183301)) (node (lf 3154468903) (lf 864785690750517292) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 8265096220299510841420) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056379) (lf 138004280246352) (lf 2056379) (lf 2056379))) (node (node (lf 1695903) (lf 1117015862219309152) (lf 111063023878218) (lf 1695903)) (node (lf 11585104751532957909018) (lf 954865381221548084) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 137999045009434) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 1044949471886704648) (lf 3293467) (lf 3293467))) (node (node (lf 102815008792731) (lf 8486322014807327686684) (lf 999913472794493008) (lf 102815008792731)) (node (lf 15235342531) (lf 7822320307239519846454) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 16846225430) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 1044949472155140108) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 100059182432296) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 981886980462428218) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 111058526748714) (lf 131407076245678) (lf 131407076245678)) (node (lf 3391869) (lf 747682203089240090) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205152083120300038) (lf 981884783653765174) (lf 936849888569327652) (lf 9740205152083120300038)) (node (lf 105564995961004) (lf 864785693569187884) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 136353133035596) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 96766150230024) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 15435874315) (lf 999910179762585674) (lf 1204243)) (node (lf 1564735) (lf 954873077803057204) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130514566271811592) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 666609716570521612) (lf 3457321) (lf 3457321))) (node (node (lf 1279039888305635340) (lf 8265006121918684200988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369609349) (lf 9150539923744552026166) (lf 15369609349) (lf 15369609349)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 855765297221861396) (lf 3490139) (lf 3490139))) (node (node (lf 56628540203047) (lf 1008906378532012072) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254455284244492) (lf 900825485704495168) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 2023669) (lf 138002669371472) (lf 2023669) (lf 2023669)) (node (lf 900805696441352220) (lf 127553683931162) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1204357) (lf 126452897726504) (lf 909818389160312864) (lf 1204357)) (node (lf 32438747504683) (lf 12885426216) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 9150593972437638709312) (lf 6375989319) (lf 6375989319)) (node (lf 958517) (lf 1130512370872401982) (lf 958517) (lf 958517))) (node (node (lf 81000834017453136398098442) (lf 1116994971498381370) (lf 1044943976341749798) (lf 81000834017453136398098442)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 16510501062) (lf 9150593986731289870426) (lf 16510501062) (lf 16510501062)) (node (lf 3211529) (lf 792724803009429512) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 1035913683047612444) (lf 114361558040656) (lf 117108525670547)) (node (lf 864796144030826654) (lf 1026943867054456884) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589652176) (lf 1130525561656688652) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391803) (lf 909804095509102604) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 8486484144393913319452) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 7822284280641524072506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288167125515646877738) (lf 134702523777060) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391851) (lf 84664543035414) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 104459510726688) (lf 1409359877)) (node (lf 103915728511141) (lf 1117012562409111592) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 9150539933640156676168) (lf 53331750412365) (lf 53331750412365)) (node (lf 206716307161204) (lf 134705745281094) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187979) (lf 1008922874092453972) (lf 15570763818) (lf 1187979)) (node (lf 1107986675685277862) (lf 136350985551916) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765696388194831515674) (lf 126458870415456) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 909828288926007304) (lf 3178773) (lf 3178773))) (node (node (lf 1507464) (lf 1026906483658752028) (lf 936857580050448454) (lf 1507464)) (node (lf 1153027620231119024) (lf 8043618185729653817398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603345246266892386) (lf 16844587030) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3457347) (lf 96766419206156) (lf 3457347) (lf 3457347))) (node (node (lf 12013854883) (lf 1116978477548781596) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 918836585679126586) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 909818392448942118) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 108863462883350) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 136347495333895) (lf 855774093314965540) (lf 73735)) (node (lf 7449468967) (lf 94565113954348) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 981896876067078220) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056429) (lf 1130534363252768862) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 15033524320) (lf 130854233178222) (lf 1140957193)) (node (lf 1126004373065261234) (lf 1116994970222805044) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832804045) (lf 1130480481410842632) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 666609712141336588) (lf 3522845) (lf 3522845))) (node (node (lf 120409073885339) (lf 7084387479601361141788) (lf 127558247759960) (lf 120409073885339)) (node (lf 15369576643) (lf 109963377180726) (lf 15369576643) (lf 15369576643)) (node (lf 131407277777095) (lf 1130494776270176282) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 81366008119316) (lf 3391829) (lf 3391829))) (node (node (lf 94569074278532) (lf 112155286732840) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1008908578226700346) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696946768) (lf 138002668585002) (lf 24696946768) (lf 24696946768)) (node (lf 3506557) (lf 936833390257373210) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138699) (lf 100064887128118) (lf 1044943976207532068) (lf 1138699)) (node (lf 1466419) (lf 7822320301741961707564) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 981901274113589332) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 693629112224530440) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 868363) (lf 127557308907600) (lf 5570256915)) (node (lf 34638576148527) (lf 1117002666804314164) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 138004279656456) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 693631310174011404) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 105563585773596) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878649868420) (lf 981884781439172662) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 136904835916005) (lf 137999849668640) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952419553286) (lf 12214255656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980237) (lf 8412634137495366893632) (lf 13758980237) (lf 13758980237)) (node (lf 2007219) (lf 16443572400) (lf 2007219) (lf 2007219)) (node (lf 981870490002604060) (lf 127555161243674) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 286725) (lf 1116978478555529244) (lf 7453340374375221149722) (lf 286725)) (node (lf 127005875364007) (lf 1035930175722176552) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 8412670166292385923136) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 138001461477438) (lf 2056419) (lf 2056419))) (node (node (lf 1155211) (lf 864793392096739386) (lf 101166882275366) (lf 1155211)) (node (lf 12550856883) (lf 7822338316140471222316) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623764) (lf 9150593983432754987092) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3252619) (lf 96766150311944) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 16644137080) (lf 891817192172601406) (lf 14161240211)) (node (lf 106115691405495) (lf 13690830900) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 137998104707084) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457325) (lf 76971719704588) (lf 3457325) (lf 3457325))) (node (node (lf 990878240020267148) (lf 9150485866255372320796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630151028807) (lf 1008906379203444790) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093924) (lf 104461859536928) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 96766956077076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 327691) (lf 104465416306720) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 112157300195368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 936853183950094398) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 12886007872) (lf 8781559997477323096102) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 1008900881645305900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1035947768177016922) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 909801896485928968) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 6715389547731715719196) (lf 130857454469230) (lf 954848892909928580)) (node (lf 21475368992) (lf 1035953265466703924) (lf 21475368992) (lf 21475368992)) (node (lf 6913024067) (lf 137998641659924) (lf 6913024067) (lf 6913024067)) (node (lf 3162431) (lf 738667310608580620) (lf 3162431) (lf 3162431))) (node (node (lf 1297089473536073744) (lf 8486511165991677591580) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 48933703852041) (lf 864793390150582330) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 1130525563267301412) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 127553683800086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 102263909990452) (lf 936859778536783904) (lf 9463472261)) (node (lf 846773498580074636) (lf 1117018059967332392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 1008916274808094792) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315284664) (lf 1130525565817438282) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302667) (lf 14227767307) (lf 936859778536783914) (lf 1302667)) (node (lf 16711622839) (lf 1008906378532012084) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 126459138850916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 7674701293364533772296) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 6863008536317934354460) (lf 1071984267951456326) (lf 50031738724379)) (node (lf 11880144581317376917571) (lf 102266795671606) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 15906676963) (lf 16845832214) (lf 15906676963) (lf 15906676963)) (node (lf 3342663) (lf 127555697999884) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 864785690750451752) (lf 29140078370853) (lf 29140078370853)) (node (lf 50032947060803) (lf 8486457139288823463994) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449927727) (lf 127554489901094) (lf 7449927727) (lf 7449927727)) (node (lf 3449251) (lf 111063023042582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 1105972) (lf 855780697230000164) (lf 1368199)) (node (lf 12819226791) (lf 8264961094718503436332) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 1026932872340865100) (lf 5704933443) (lf 5704933443)) (node (lf 2105533) (lf 7453115184498247565320) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 909835988191756358) (lf 5436088337)) (node (lf 12953559227) (lf 981890277923356724) (lf 12953559227) (lf 12953559227)) (node (lf 1576312652513886286) (lf 1130494775062216712) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195173) (lf 666609713483513868) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539877081226) (lf 8264979100320919928860) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609417) (lf 9150503894947532996662) (lf 15369609417) (lf 15369609417)) (node (lf 131407143526567) (lf 1130507970409906202) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178841) (lf 792718206744870932) (lf 3178841) (lf 3178841))) (node (node (lf 1368103) (lf 126450682724392) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 125356808634426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 12349472885) (lf 1007715) (lf 1007715)) (node (lf 85771235426332) (lf 792724804217389082) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 548875) (lf 94567328481320) (lf 7674755346455666966554) (lf 548875)) (node (lf 1035927981531652230) (lf 954868679756480552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 8265123235300205346880) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 138002266783818) (lf 1859763) (lf 1859763))) (node (node (lf 24740152582149) (lf 954865384912748602) (lf 96768164036646) (lf 24740152582149)) (node (lf 12550824083) (lf 918828889097732140) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 1035944469642133588) (lf 14832803989) (lf 14832803989)) (node (lf 3318163) (lf 936823494652723208) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465157) (lf 837755296490520604) (lf 127556101013566) (lf 29139004465157)) (node (lf 106115691372703) (lf 14227767348) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212113) (lf 137998104870924) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 7010456379322219577356) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651824268) (lf 8412670146501176623132) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12027736546106405347334) (lf 9150611981338590085174) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136355080077512) (lf 138002668584992) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457381) (lf 7674737328758622568468) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 837764098019508268) (lf 15570698272) (lf 1597579)) (node (lf 24741897609229) (lf 1008922871206674472) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 136352327729216) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 1130525565012131902) (lf 2040055) (lf 2040055))) (node (node (lf 7527046280383705464964) (lf 13422362635) (lf 1071984265803972646) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 1026915280154820652) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297288) (lf 14630600794) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3293453) (lf 909823890879496200) (lf 3293453) (lf 3293453))) (node (node (lf 152835740327942) (lf 94568469331996) (lf 7674755366246876266558) (lf 152835740327942)) (node (lf 141300197744825) (lf 136347495776308) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 1130507970007253012) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 1044926382410612748) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 8486529180390187106332) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 7822320309438543102010) (lf 13490512009) (lf 13490512009)) (node (lf 7315693645) (lf 137999849701414) (lf 7315693645) (lf 7315693645)) (node (lf 3441009) (lf 96768029392918) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 116557561364532) (lf 127557308121120) (lf 10000375941)) (node (lf 1062952877763625100) (lf 868392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 101553310987325458780586000) (lf 126457259802696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 114357464399952) (lf 1007707) (lf 1007707))) (node (node (lf 1433735) (lf 14630469643) (lf 1071967769371164714) (lf 1433735)) (node (lf 34638576050203) (lf 12214255668) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 15435907174) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7674755336560062316552) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426366930954) (lf 8043600157037493141532) (lf 127556905533514) (lf 10404369013426366930954)) (node (lf 1859779) (lf 8412580088802280210486) (lf 1859779) (lf 1859779)) (node (lf 15906676901) (lf 138002668584982) (lf 15906676901) (lf 15906676901)) (node (lf 3260747) (lf 1044943974596919308) (lf 3260747) (lf 3260747))) (node (node (lf 55528894308389) (lf 94565113888808) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 8265123232001670463546) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902830) (lf 16845832234) (lf 16040902830) (lf 16040902830)) (node (lf 3187075) (lf 127556636950550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 837769595577647158) (lf 96768029818916) (lf 9740061023700435124228)) (node (lf 106114751783085) (lf 837764095804915756) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 126457528238156) (lf 1745107) (lf 1745107)) (node (lf 1941693) (lf 7453151213295266594824) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 15301959780) (lf 127556637818950) (lf 11879456905)) (node (lf 12953559197) (lf 1116998268757737524) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1130507969201946632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 7305577262904345001996) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 102265050841116) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576581) (lf 8412670160794827784246) (lf 15369576581) (lf 15369576581)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 693635712381304852) (lf 3391835) (lf 3391835))) (node (node (lf 56628540153895) (lf 864791188308672552) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254455284244554) (lf 136351925076026) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 811059) (lf 138001998282822) (lf 811059) (lf 811059)) (node (lf 819740903148535836) (lf 909811792090578970) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297000) (lf 96768029392928) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 1035933474257109032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5302214727) (lf 119859653066816) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 16846225592) (lf 991349) (lf 991349))) (node (node (lf 80999653353768227677749252) (lf 102261695397895) (lf 127555698212902) (lf 80999653353768227677749252)) (node (lf 1387172460461703188) (lf 8412670155297269645356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 135254830104774) (lf 8412724223781565628506) (lf 135254830104774) (lf 135254830104774)) (node (lf 3514795) (lf 7305649318299359805448) (lf 3514795) (lf 3514795))) (node (node (lf 10182981046450943836164) (lf 981870486713860124) (lf 936859785516154954) (lf 10182981046450943836164)) (node (lf 864796144299327662) (lf 119853881704500) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140752589668572) (lf 1130512367516958732) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359031) (lf 76968632778764) (lf 3359031) (lf 3359031))) (node (node (lf 122058542669978) (lf 116558702215196) (lf 122058542669978) (lf 122058542669978)) (node (lf 15503794375) (lf 136351656640566) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 137999715483684) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 8781559987581718446100) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 1008900883859898412) (lf 12348751904) (lf 7158066364012550996100)) (node (lf 1351139264859291684) (lf 14227767336) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8781650092566125297862) (lf 112163608428616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 1130514570432561222) (lf 2023607) (lf 2023607))) (node (node (lf 647185) (lf 1026932874287022156) (lf 15570698282) (lf 647185)) (node (lf 855785096552530086) (lf 126455380754476) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765696389844703002698) (lf 125359358771296) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260687) (lf 1071953477465128968) (lf 3260687) (lf 3260687))) (node (node (lf 1212552) (lf 900805692213329948) (lf 1071984267414585406) (lf 1212552)) (node (lf 869299194305118384) (lf 7379535399074901999670) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504007331) (lf 138004279754772) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 855780695619387404) (lf 3506497) (lf 3506497))) (node (node (lf 11208532131) (lf 1035913683316555804) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 109963645616186) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 1130507971215212582) (lf 15906676909) (lf 15906676909)) (node (lf 3539313) (lf 909818389160312854) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1220741) (lf 125351036878859) (lf 747687700915863588) (lf 1220741)) (node (lf 4228243499) (lf 918828887084269612) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 8486457149184428113996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007725) (lf 1130534362313244752) (lf 1007725) (lf 1007725))) (node (node (lf 1695919) (lf 15033171975) (lf 114361558761552) (lf 1695919)) (node (lf 11585104749883086422042) (lf 981886979388424244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 134701181263908) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8781587002582412951560) (lf 3375389) (lf 3375389))) (node (node (lf 120407194837147) (lf 819740901202378780) (lf 127557308186704) (lf 120407194837147)) (node (lf 14161633475) (lf 8043681236124437119030) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 138004682096662) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 127552744783884) (lf 3490125) (lf 3490125))) (node (node (lf 88255274378863047984037892) (lf 102258474123304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522370640) (lf 134703730999338) (lf 202317522370640) (lf 202317522370640)) (node (lf 3416479) (lf 84665214173210) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490004101) (lf 1026920779659116598) (lf 127555698196516) (lf 13490004101)) (node (lf 97318457409680) (lf 9150449846254446313516) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 8265123246295321624660) (lf 1794259) (lf 1794259)) (node (lf 17249018049) (lf 909801896485765128) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 15436177510) (lf 127556906254410) (lf 1543675923)) (node (lf 35738356244535) (lf 981894675969933364) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 1130517864806744072) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 8191020978444014092300) (lf 3522857) (lf 3522857))) (node (node (lf 1279038238836817932) (lf 8412580074508629049372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369674885) (lf 116560447045686) (lf 15369674885) (lf 15369674885)) (node (lf 9076843046387410583718) (lf 138004279803930) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 909808493555613716) (lf 3539291) (lf 3539291))) (node (node (lf 88858040197222780681601030) (lf 1026920777309929512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432139) (lf 9150485886046581620800) (lf 14027432139) (lf 14027432139)) (node (lf 2056437) (lf 11812118616) (lf 2056437) (lf 2056437)) (node (lf 900805696709787676) (lf 891809493577941018) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1335429) (lf 9329000488) (lf 91265370996768) (lf 1335429)) (node (lf 58827026571307) (lf 954873077803057192) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 123158187999296) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 909831586185822270) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 12483354682) (lf 7674755353052736733222) (lf 95118293082253)) (node (lf 34638307680295) (lf 8265123224305089069100) (lf 34638307680295) (lf 34638307680295)) (node (lf 16510599366) (lf 123159932829786) (lf 16510599366) (lf 16510599366)) (node (lf 3227913) (lf 7453232278088559411208) (lf 3227913) (lf 3227913))) (node (node (lf 10537312389) (lf 85769020833820) (lf 999913478834339920) (lf 10537312389)) (node (lf 860289795624386718) (lf 1035951066443415604) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859683) (lf 134705744805900) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 936825693675978764) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293649) (lf 981870487788011548) (lf 53330676293649) (lf 53330676293649)) (node (lf 1646665) (lf 8043645209526441345082) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 138001058660388) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 738675003700232214) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 11543830572) (lf 909835981346619424) (lf 2483101701)) (node (lf 97318390243469) (lf 14630469672) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 116561655005256) (lf 53331750412361) (lf 53331750412361)) (node (lf 1693419988264583256) (lf 138004280164422) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 116557561544788) (lf 909831583300042794) (lf 1187975)) (node (lf 1107989974287311014) (lf 900819985864507444) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610379350171) (lf 1117015860944126048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 936849886690279432) (lf 3195157) (lf 3195157))) (node (node (lf 12349243528) (lf 1035913683047710748) (lf 8191291226307494019142) (lf 12349243528)) (node (lf 1153027620096901296) (lf 8264979114614571089974) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13134604257418382426148) (lf 137999715434518) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162439) (lf 127555161128972) (lf 3162439) (lf 3162439))) (node (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747592) (lf 112162668904506) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960551) (lf 1130514568285077542) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 111062486171670) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 136348502523956) (lf 891802890870800420) (lf 188423)) (node (lf 7449600047) (lf 1116987273641361452) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 119860458373196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 134706148212846) (lf 2056413) (lf 2056413))) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 891817191635730494) (lf 2214731789)) (node (lf 9224227824150620029082) (lf 12482723892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 137997836271624) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 5682263784414951669772) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 7379535384781250838556) (lf 130857453863000) (lf 6862900449933387776138)) (node (lf 14295867587) (lf 7822338321638029361206) (lf 14295867587) (lf 14295867587)) (node (lf 131407277777063) (lf 84670247419930) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 909808493555531796) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642914) (lf 116553870114856) (lf 125355869642914) (lf 125355869642914)) (node (lf 8043708269824413548682) (lf 9150593969139103825978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 16845045802) (lf 1007735) (lf 1007735)) (node (lf 3539325) (lf 84668301180954) (lf 3539325) (lf 3539325)))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 1044946175230820388) (lf 106507)) (node (lf 3691421747) (lf 8265042159511796252716) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 119860995244116) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 792718205939564552) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 1138794) (lf 122057602613336) (lf 10403094675)) (node (lf 11732417495893935570990) (lf 13422362676) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690018385) (lf 1130534357481406472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 76967961608204) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 7822320292945868685340) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696379524) (lf 9150566945342316298294) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 128108608659657) (lf 16844668960) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342687) (lf 7453232284685629177876) (lf 3342687) (lf 3342687))) (node (node (lf 88859811120685952352403462) (lf 864793387331960872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832771277) (lf 918839884214009920) (lf 14832771277) (lf 14832771277)) (node (lf 2056439) (lf 15570698363) (lf 2056439) (lf 2056439)) (node (lf 1008892087766876188) (lf 909828290133966874) (lf 1008892087766876188) (lf 1008892087766876188)))))))
set_option maxRecDepth 524288 in
private def p39569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec34886baa4f31ad405d52778f7e1d0a93ac1b103f149ce2aa9270a443021c3299220a4e30d0c1c8526f8ca6106c20f926d9be247446f74d9ba3a238ea3a7c74f1b3637aa92dc06f000a04a28d3c04b234d366e925826700ce198432f86550ca60ac418f8209018e03540ca8191006a06dc0c583e71b02358c6888d9b1b9a37ec6f8816d096a08bc494474f84ce019c3a781b724b549ae93380baa4d31efc36252678d8a1efc35a526581761ad4343c6870d8a04c2931c5971a99498604080831ac1497e02881dca4bb1f3c360474f8e9e099c033925b84120ac46f541d1839e29820e4c1c903a2073452d525980be48da92bc05f007e038c03792518176487690e869aa423099c03382b104111d3e330865d010e092470c8653003e00d490880c101aa065405780ab07ce0fa40b48dcd006248bc0418d451ac637ec6f880fb084212d42cb83d50e9e0532913c7a70da5484633082670cb619549134e198cc2197490892510492088c9248e18a4ab0eac1be525386420682924c655065a48961588316844749446d68223249218242ff8dcb244a084c67f8e6100ca011c03d83b5093948969288dad1b9606b40308223010e492432a8e0304c63794041825524a6489418f831b053a0cb40fb86ed0f7e484c35a80d9081a02ea912cde504aa020c0308655032a397490b80bb0d6a1a1c376921f053a4892929c2231b26038c0738cff1cae011c8c85225a44a0c5a345c6ef0d161b1c09452518446484411f8e02a49f0c8414e8316a44f0c7c18d82b1067d1ba691386e8a487099c15e467f8cfe1b0409546838f9e1ba2111c223018e493a111cd212422492c6c980df04c601fc330865f1bca490c92780cd032a064472e8d571af2062c0b680fb00be485c91980bb04aa372c104829d02521b0c34186cf0296088c4df524fa422492c1318655249d490e908924b04c61954921924fa44a0c6a921cd212422364c018922f1af205b46f286610cba093c0db8dcb04aa018401a80df00fe194c06a819507ce39746ab8e4b242e03ec25a9242a49b1f44367524b8cc219741265249a422195406080c3063609c470152478f9e1cfa922c6870e860e2a921c14d01761b3c920c7d10d6548469088e188e9f1b4c3d3874ea47f1b7c0d1523381f6017c91947af8cc2196c32a87aea47b195418d80d9064210340d080bb243a1b7a91dc6550ca648e60448162a437486c0b680871a41484e30585ff00ce0af490952118caa4844701832d06360304139523781f648d605d92338d6a48c634386c5025548be0c891fea45b1b1c3d386eea45704a403792298d82489e3e7869a8d7f1f4435f5225865a3862911c0e71cad48861fd83e2a363022c8d8468f8d1e1bc23ced1d1094107963eb879c83bf077c00f81e4a43f06c40fb521d8f9e1ac290dc16902d605b469c8d212433013c05552178ca6107420c92159c82474472552138caa0334067831ea423098c701520f8caa4836060920b81860c7a904c06704ce481e0db8208a40b019c13381b704151ec62ec86958d2a1ec23d7c0c301de0cfc18d46938f8a1a4c3d785d8a407008401a81dca40301348c847d38fa619628ffc6550ca647f60448166a3f70e1424e43198c1217fc24e43178632034c18b51f98c6e0b0c14482ba8d330b5438d86990f8218f28f0d1e10e3547de0de81bf0c25028617784e101411a5e34b87caa3eb189c31d51f3828e05ca8f8c7c30e1b1f5c38651e58f8a1a4c39a83228a17196428591e50fa90b16318861f0cee0b1432351ef837600da398c6990e6147b634c8731064947ae39887178fc21c5a8f4c1ef2151479e3ae91e58fae1e028f1c62308de137c0908490a3c31f8438551df852e46ce32c91b30e1d1ef63de85f28ebf1f1c3af476d8eda1f8436b51dd8eea1e1c39151db8fc21db2170c65505c1476636c91d78f8e1c3a050c0a103151e0e177867288c3141c3e287c70f05115e22b80c508c1475600e803306f5474e0dc91cca3a3022c215835107cd473e33a858e85c7195417482e2a39b195417151cb8182031427d51c98c5e1922393c7cf0e4d471e1768672a38b0e8476651c380d218cc1ce51c18e8a46fe3d386c6a37b0e742b0c55b0ac2184a8ddc0cb01a200da8dcc5a9236f18642a191b58cb21e348d9c7c70fb106ee0dc81bb0c251266319849900d210ac1ce51b1885a0f9a8d7c62f0c8946b621a80d8a357136420551a98c02183424d4ba98c5a192253bca7705d22ea28d3c065077a01ea8d2c42708bd468e32a8beca3430194077807aa33f01941dd807aa33b09942e9449f893e180c24c519b8cb6197c28e51998a22143c3395197884e117c06084fa99f333d425a8cf8a32b126c24c86332325463e045834b231d464e212806907560d241ce519180ca03c41dc807aa31f0fdc21183dea31b196419187d50fae1cca8c5c4e105e219ca8c4c4e10ce5461e32783cb0b4a461625b91838cb21db48c0c7e10fa545fe30b863d0a7e45f63e1878b8fae1e2a8bdc64f0b6645e611b91778cb21c1c3d987daa2eb18242fd85b922e7136433951718c9e0f2c25e516f820e05828b6c60d0c0615dc2b98269041145ae30b84a90c8118fe30b86290c7d11ce2398475006d45a62d685dca2cf194414282f705a545962d583eea2c716b411b516183de085231dc6170c75318e223844b18c5) (ReplayFast.packedGroup 6 0x30406986610cba093c6bd9357a4a609ca2e4c2550362020c35b86ef017607fc2a985c90baa4d5a9acc23f04f54d5e90b8e5ca5bf195413192dea6ab03ec04182cf0542052c99792690da14d4e9738ba6a483005c05d92410d014d463be8700a69f0f9c6f847478e5e1d1a9a6c25301d636bc12b8db726970cb413c5349881a4a846e5934784ca17429a2c72d0efa1b529a1c6b301754d066e682cf1bd9489632a9224a67f17dc193533d82d205b43468d12a67705a40d05339a5560682908c1b724214cde02a92c4a66b0b3c0a5533380ba037404b807126634aa4355532f81f604a2996c2cf04494ca632a9328a657019c980532983224c96131831aa647020c11241638112198432f86530caa098413980c101d6058c98bd1ff01fe063a984c0890cc2197c3298655003a01540289308a623198432e824e8e1f1c3c3e38735064d4afe52782a519b201ac09a865517da2cc430585ff257e0b040f382810c3a4c5c52782a519b201ac09a865517da0b0c598860b0bfe4afc16086610cba070c0e38abb0492093c0758698a57f192c17a82b103224a6c95f821304c636ca09ac60b0bfe04d496382baa59b4b342ea471d8fae1c7297bc05d01c6068409492eda4d21b8a975c7a70dfd4a1e060827899b333646b151a38a9a078a66cccd925d23364152860b0bfe4bda6adc69b0f9e1b040974cd999b217fc32a860904c60c6c0ca849a99b3336434c92ea9a4b1c043be86ae99b335cc32f865b01e635c46ac851d0a0a330266ac0db04f123ee6ad87a581d608fc139469984c209e2346c08701d608fc94345f78f8a1cd2152c6610cbe33541528189137e34942fb8609166204442488c92854b293c34c91a319aa4c441528b9485fb1c0400b877d0d190a96044865b0cc24b9c97682f5067623ec32982fd11fa0a9499180d301aa064c6a88cd91a82083c98082090aa6350c69f803503562cc40e383e7044e353437d84190ba21f443d28d5699b30a9499180c101a6022432d866125ce4bb417a833b11f6197c329865503de333c9928165031e4ca469f8cd90426011c66f53298cb6198497392ed05ea0cec993c23f04ed4c960608d23011200740a98cd9137e05c4683823f01554c8e15280890cb6198497392ed05ea0cec47d865f0ca619540b191ff031e00c400e80eb264235040f78ccf23da336669f8b310426073c66f8ccb1aaa15fc03d42a58cb6198497392ed05ea0cec19c88fb05420a9498391ff00623364990c26104113366330865f0112194c32a8163031e192c66c82c9166247b46698d95038e2aec0548c730b564c7e31e931d8cb21f0c3eb87d4a637068498cd2310dc54c5e14a8215262b1c4437ac7b30de94c4e2b184a0a623335434c91a311f64b9c97682f5149e198432f86530cb619545ca82fd195e23fc47e833b1ab234f41508d7d04c2083c98082090aa635fc6bd8031006a06ac59881c702ca059c55d8227031e035405486fb07ce174463987d11b1a364c1e187a58f4a172a987c11119254c362ff86090941487605d921d00e14c2e00e80472613063c0b24cd599aa03fc8ff930783264a462ff86090935335634c92e725da34ec0858d6505922e5466a91a30d320a141528b3119a64a4414b53058cc2196c0998338a60717446ab46978d2e1d8a980c261240d1a6634c91a29bd7198432f80d3018237ac13952ff8caa0cb418b46998d322e5297cd2310df947b604486530caa059c0b186610cbe00c400e80ff03ba37ae11f818e8edf1f5c3b74699850a192c6f58cd30c2e18a434c4deba3da30b432a82c91c0e35940c8831f04c637aa8f6c64b25f20a148f652fd82524bee93486fca5f3192c566828123db1cc416a471ba3da1c6a97bc2c305751f163e387c4a5eb1ae405d52f385860ce23aec7d70eb94bc630e8281052d4bbe1f38e24a5cf0c8497391a2a5db19549738ba6a5d735746b3860b0bfe195469d82c105424b9c5a152e9865a3592973cb9505ee30b2398c3230e621c6a972c5530b994b8e1408294a5c3389420d8e34a5bf064418f52dd81fe059a96cc0890ca6195496c52db8112194c32a803b007a345469792d981fe05ec0b252d784d64b5621485d0a5a735842cb8d6e8f5f03043d74cf999f23382968c4350ba14b3e21480d8a53f107420c929ea59b15bc25052cb81d249fa964c26b0ba14b1e07f922ea58b06dc0ee52198182031c90c52c3a5864b14682816b1a114b160b8816d1a494b0e6938d5902de342a95fc655257d4a6e30e929aa583195416482c7062d4afe18f82c306354a6e140929aa57b089c95dc0bb24821bea37cc7cf0df14ae694a803b00dd4ade3298ddb23a2374a95ac65307c64a541f492b380760262958c1b10aaa07fa957c7bf0dd94ab60948d42a5571b8c954c7bf0d3d4a9e0418daea54b017c09552a38b2e36fa950c6530836107c94fcdbf23a236e294ec05f24c94a6e14a91e105a94a663f0871aa52f035418f52958ca6022c8e883e31a2e0fec71c52938c3a0a54948d1f10c794a3e6df85551c6d4a363e886a8a517194c6ae8d6f0aaa47446b451818be619648c087b8a51316fc657528780a202aa93ac08300c206c493a82270dd64a163e886faa507018493a528182da02ec04c86b10f9e1a9a93fc087008e02aa93ec6610cbe011c024818ca443108c910527b8836107c71b46918e8e)) (q (ReplayFast.packedGroup 6 0x1b1c3d386b70dde4dbc47d4d5582da025a47dc0d501a637340d88255017607fc93785530baa380a10fc32103fa198432f818b043e23ec04086610cbe07f40c5805d11f64cbc36087cf0d361b1c3d386ef242e084c36287bf0da203ec0b48d55029a052c25a92cd1bf606549a052cd81a61e946d38d97032a4d546d0521781c60354069805d0d1601bc12a825d000e07ec2a985d51bc923ee07181fd11f61a2c12a8d6091f707f4069821311f5355602e8d550f4e1b1c0974d5581c61a8490b8d5491f723ec6b152178cc2197c0fe818b01aa031c329879d007e034c90b4d558cc2197c0fe818b01a6017403782131aaa485e6d287a51be1355606a80c70ca61e7210fc6610cbe07f40c5816901c60354063805d0ca6357404080fb265e1b1c36287a70f7e1adc368814b029a087c6df879d87fa0f8a10fc0810c1617fc25a8dc3032a0b046db92e705f20f3405d41fd83fa4c4c0c980d501a64d8439f9217043d1cfe32985ff0c12020c042879d1bb5087e0c9819100ba087c6e88d7f01c64d6c06a80d30bfe182412f92cd1bc9087e984873f1aaa064402e821f000a4b6c094825724d5087e984873f1aaa064406a80d3019a031c02e86530caa087c0b28031006603d41f381290d8e1e9c35b87450176095c12c820b1c4a38d42a9856f24e23872984c0dd2611087e10f8d270322087c9b3805d26b74d6c05d536784ae37b210fc19303220354069805d0bfe182410f930926b602ec12b8259259a38d29adc73f1aaa01749b486b4a613050495f80d501a6038c0728d8f1a1648849b38d8c843f05a40a092bf00ba023406e9371045a087c11780bb0d621f3c36f935b036e4c240ee537181ba1cfc6aa805d012e1aac9b4c7bf0d8a04ba9b0c73f1aaa064c0c880c101a6031c02e86530caa38bc6c88de101c6020c12b936901761ac435a87cf0f7e1a9c36f86c526c204a419080f5000a03dc6fd81651a6a09cc0b492d9045a025c68e536983260354069865326ba391c8e88e3b083e174472e535d81aa034c20b841b1c76397472dc56f0ba91cfe39f8193053a07f46e18de102824afc06a80d3019a031c32982091cb600d42e483e71cba165c723473f83fa1cfc989cdaf03fa050495f80d501a648ac6df8597253f17446e5525b8ca64a7a39fc0d501a61cfc90bc4210ba2485a39fcd550322496c39f87430e8a1f3c3df87a70d4e1ad436393131ba24d7412c8e350b9238ca989d25b0e861efc35a805d26d235fc07193131bc602142e480bb26db097c6f25369a4b61d0c3df86b502824afc06a80d300ba020c12b80bb01c64c4c9b3c59726e14d9606a80c70ca6356c6d2525ba4b64c4e14e819301aa034c06680c70ca617fc3048209041e00d41f393131c91496e14e8141257e034c066805d24b6165c1078de30aa6158c9388dd2a40f034c0669206a4b70a7406980cd00ba083c2a992711c7e39042b18e609c7f15bc2e48e3e9aab07f40a092bf1a82350c9158d4d0b2e35546ab522b81aa031c6f5c6531ab70d2c1f34d558b923552354c32104f1172606a80d30abe17520fec141257e064c0c880c700ba194c30585ff0caa079c16086a903fa34f46a48d5101c6096c9b285c926ce37ac05d8d070d621acc01d87cf0fa21a9c3408d4303624da40b28169012e08845a345c99a8a07f60fe85c91a4f038c6c045c983fa1aa40a092bf03260354069805d1b9a17243d393748d170174693877d0de207dc0088007245507f6354819300ba4db46ad825b0d1607f4693877d0de2487c6f04d2780ba1a8c364925a8d174db46ad825b0d52017407180dd1a164b646938d7f01ee1a2c90f41fda6da356c12d86a901aa034c02e937d0f4e1adc37781f703fa00342a980bb0baa4dfe2109216a6fb1aa49ba4d5b8d52064402e92db1b12038c6ad806ea6db034c060936d04f14dee3298b80a6f336348e88d8aa6eb1b1c9b9c05d025d4db610993750d520174190936d04b64dcc6cb81931bc2035406080d304ee174411f8de51a1e108403f80bb06061adc9bbc7a70e554dd606080d301c603746bd93271a154dce12d86a902824afc0c980d501a601742e487a70e560c0a9b8c5d11b254d86063805d0ca619549b0536d8d52050495f81930322035406980c700ba194c32a8d8901c637442e487a70d8e1b949b0c129034203d49b046a982824afc0c9819101aa034c063805d0ca64db415086a91b1238bc0f681ef01c6374404185d11c6a10842cb80bb1c4a1ad48e883e70f7e38741a0874307214dbe06080d304f14db60c892531bd6341c01d81931aa24d940c88d4904b634f4071805d01a64d9c05d86b30fa21a0435887cf0dbe1a6c3538141257e030406386530caa01bc0f4936902ca05a40d0809706424dae1168272a6d334f406a80c70ca600cc07a80ff07ce005c6918d4d079205c404c4deb832635449b281911a92096c69e80e300ba4d9c05d86b10f9e1b7c34d92d91a4600f403782131a7e37ac34653678106350a9b2c653083210746a691d11a951aa60c8805d05424b6c6c480e300de1a6c34e87cf0fa21ac436086a926ba4d8e12a8dd0a6c305a40b2535d832201749ae935f9a5e03dc095535d8322362407181931c5e0354063805d0ca6195496c80ff1a2a059403f816901761064209841d256a3892929cded054235126f5c1691a7e34f49298deaa6b7) (q (ReplayFast.packedGroup 6 0xe342a9934d841e09cc14e832105fd4d260fe933da57e4c4e9698d7887af165c1eb53098182031c9894d6183fa358402e9308a63335fc0fe8d6100ba343c0b693099a864cbc92982f703414c0e12b936ca5df0354063865307ee0f8a96bc4e325730e1498652b5853a0822953d31b070a07f402e841f0822366c6bc8de51c32395c9108e351a420b3c6c98d5702da494a94fd2491a8d481e0f492071bda1d3c2e48e00a40f0354069920724de1744701528b8b2e2fb293dc257059e004c00a8151079e08aa903c1fd24c2373412b805d01761ad43df86c503fa358c0f48dcd059e0174330865d1b02351407d812924a60a740b4816b02da34b468892070492486292dc691071d48ce8e88e46a42f37440fe926101aa031c02e8653007e06bc00b82270682165c9774d9ba4f6390420b8e4a8de31ac405d45959c0215746f744b38966097412f8db68967372c12d8e348547366c723429f8ca6192c32a82cf17b20c145f684b5096616542c88dbf19b60a8c14f91808d47165c5ea41e983d2350c0f480d501a64c0c0f486a31aa207f469d86532456353425a86b98b2e32ba351c1e903fa182c2ff8655032a0b046a48d3b1a821a8c6a182cf0d7207bc5a346b983d2350498d81fd1a7606546a48d43059e48cc040825b1a7a038c02e86550de21ae45f546f19aae194c30385ff0caa08ac5f486fb0af61f448e886b31a9a106c05d46b98ca6181c2ff8d570af6165c8e88d4c8d4707a46a081951a9234f430585ff05820354069921725ce19fc981923303fa34ec040825b01c6035402e925b0de21df435c86a301760f3420a841f2572353292dc25b0caa07dc17b8a0ca42f07a46a0923303fa34ec04081951a92096c69e80e301aa034c02e8653242e07e42a985d51aae15546a591d11a9a106c05d86b30fa21bec6a182cf0b2e08aa919c1b11a85485e0f481fd1a7635040ca8d4904b61bb43df87291a8635ce167830083db194c20d841f26f107a60f481ed1ae6182c2ff82f5058207f46ac82a10caa35fc6cac2cf168d35ce0f48d731b1135d62cb8dd09ae707a406080d31b0a4d2c6c04d29832a36223ddc7d70f7617ca47dc1b1059e1a7e11682248cff194c32a937b05ee2f6210fc653182d07b66be81e9843e34a40f481ed0cfe0a7497f8db48cff087c69481e9032a370c92d92a703fa357407180d501a6017499786c70f4e1adc05d8daf04b24a7a0f6cd29043e36cc0f4c19501c607f406a80c700ba194c47d867f1ae61b8c37287bf0f4e1a1434f86c50d6e35d403781ed03d2358c6fd808101f602ec00b841906824d3a6bac05d000a04aa6b9c67f11f60654071805d034e06840b48d730d821b1c3e787a70d361adc6ba806f007200ec6fd85030182031c68893131be935d60ca80e303fa01740f68d631bf6020428180bb1bea49bc96b8e029ae7038c0d3819503fa01746898d750a0235ca689c0fb025519fe47d829d032a038c0fe805d25fe359470980fb1a26367c33f8d549a2707f46b2808101c60354063805d267a373c0d0923304aa1b9405d87a70826106420e86ad256a383a47dc1fd11f6358c6b2832d242d23ee071805d010203ec99792f70d821b1c0b4816d0f9e1e9c90b869b0d6e1bbc6aa88fb065a344a6aac05d042600fc0374d139a261a346cf4d29843e038c0fe805d1a5235546b38ded01f64cbc97b86c102d205b43e78e2d1a2a1a6c038868d007e36826aacd551a52182c2ff82c1043e07f406a80d30ca6181c6ca92bf1ac217446bc92d30b2e4744945857b17253656071825b01aa034c02e8653010203ec99792f70d8e1b143d387bf0d6e1ca405d82ff0ba20b3c0a38de516fb17045be4d559a5207f410f805d1aba36dc99786c50f7e1ca46d78257059e0bfa694c1fd043e01746aa8d5d1b6e020407d93191a1a4c240b4816b1a5248641168daf04ae0b3c9a4868d1b2a06bc97c8224a69307f46ae8db71b5e0b3c330865b0caa0cec5d5531b81aa034c2e8530983fa357402e9308a63307f46ae805d02da4c2692992cd859e36ba929c0fb01024c226aac1fd01c601741508d6701f635540b4931a9aab0a84929421f8caa0c8410f829d062e355415092cd24a738b498c803b007e34546d0868d24a54c660fe8d6701f6038c02e80710cff19fc34d52b383623742716c39f1c5a4acc7144e2d874e38b2959c1fd1ace03ec04080e301aa030402e812b0d821f3c35386df2632068c27e845907d2100c9598d14a6330304063816b02da34bc68a804f2627100c05652cd83fa195414e83170542359c07d80e300ba05a4966931903454b36330865f03fa062c32a829d062e0a846b380fb00ba04ac36087cf0d364b34716839f09fa035406085051c52100c22c52cd8cc2197c0fe818b02d2195414e83170542359c0cb84e301c60174038803f259a494a6aac3210caa087c14e831703fa01746ae8db7010203ec17b8d5502d24c260a59231a4621b426aac1fd1aba0304063865f0cb619544b7816b02da06746948d0d17c2013c05684030a39087e19080e303fa0304069805d043e485c6ae8081265e1b0436387cf0f4e1a9c35b930901764c4c6ca803f1b6636d4139934d045a3554686531383fa3574040832101c603040698db30d1a09cc686822d00763552984d3491b65485e0fe80c101a6485c13c8d62a42f038c02e8081265e) (ReplayFast.packedGroup 6 0x6546d18145240e07f493080c100ba194c05d86b10d661f3c3e8869b0d9e1bec3a5921b0d3e474494f80fb02a20b3c6c48e251c5a0f5c0048070a53f35246a6927b07ad1a7e70e82cf0d3d36b698d80d301aa07a40a19217032a368c69a8daca42f07a490b931b01a603540a18da31c320964903922ba492373a90bd31b03d2481c0a1922b03fa065c9248e1903fa498402e80bb0d661f443a581450ca6373c94f91d1242e004c07d83d71a994a7e0a18e08a517194c32a9263859e2f6290dcd931c6a486c167822d02a2004411246bb8d7602ea929c2cf1a57195494542ff9aa212d46a64145828607a406a80d30ca60bfc0ca81451b4634ac71f81ed23a2396c918d2e1059e48c4927cd5708363532918c05d24a507b60ca814303fa498402e8d4b03da03ec9184e3f9ba6396c69a4da39b46095c12c8e1d1cb638d26d1cdd11ba6396c9814d2b828a0bfc0ca814303fa07a493080d501a6017432980bb0d661f4436786fb03da474472d8d231a56052c00880fb0456498c6ab4d2b85fe051469186b50f7e1b140ca8149059e4d92691c6b50f7e1b1435887cf0dbe06546958dd083db352c6e98e1d01f64cd20a2cd23263605140f68d92828b050c69a80b9028a051c0b4920703fa498406a816b02da368c20a841b252a35346998d190d1a48646d2822d035e089437e87bf0d8a4d826d1c16d028e195490a8d21081e0f341e18e571a7f100c5de4d35a56e106c6f24d2385fe065469a8d231a634c0c9b84d2385fe34d40a381690286481c0fe92610182031c02e865301761acc35a87d10f7e1b3c37d874b0d8a36b434f91d11a46364c6948d8d24f6165c1e9822907d2025411680b11a15348e0a2814702d2481c0fe926102d605b49b08d231a0e1a3469f469f82d2362c0b5816d1a62345c34692190d3e368a6d6c1fd03d2498402e80bb0d6a1efc362814301a603346e98d43265e0a7410785631bc534d60a181e901aa034c71f85d485ff050c0fe81e924c2017432a82ff2456065c94f8e1904b202ec35886b50f9e1efc36f86c51a6a36b46a8924f1b2136b60f4814305fe07f40cb929f1c32096491592610ca612d46d691d124b235326d6c14303fa498492c8d4a9a6b07f40f49261028648ac02e82ff032e4a7c70c825901761acc3e886fb0ca605a40a38dad1a6a38ea6d6c14702d207f40f49261240e050c915805d05fe065c94f8e1904b202ec35a87bf0d8a1acc3e886fb0ca612d495391d11b1a05ac0b68d331a321a346d69218a54f05149b08d4aa53f481c0f481fd032e49240a180d501a6396c704522b81aa034c32985d126fe38ec9ae92329a6b36448e8816b02da391c69a8d1d0b2e48641168228a42b194c90a4d2f8ca6387471791d1096a389217fd2b7096a37820a1d2ef05fe4c6c3298655028634bc5ea92b9032a374471a922b0b2e3892697c14305fe0174697929f032a494c6a4529fa54e4c6c0fe926100ba4a7c9b680baa53f4d3c697d31b028a34bc0ca936d2631050e0a182ff254e4c6c0fe926100ba4da494f80bb26ea4ae294fc2ff240e07f40f492610d661f44367814d01f64a7c6a4536982860bfc953931b03fa498402e814926d202ec9b69375832a4dc66e882591c694db60fe80d5018e194c0cb8e1904b2378425a8d5b1bb54da617f86b50f7e1b149a7819526cb4d846a4534f8d6a1efc36286b10f9e1b7c90381e903fa017432a8197249236149a7924f8342493c997534f81aa031c3298d51096a356c6a64143828634bc0ca92b8a63334bc90381e924924a9c90bc1fd24c2017405d86b50f7e1b149b08d469a5f05a417f92a72636481c0fe926100ba374471a8d8904b205ac0b680bb1a5e3454359868d24321f446d0822d0d021bec90b4dad845a07f49308225045206bc6d6859726c90bfe17f92efa636035406386531ab64d2217fc1fd24c24a9c02e931b260602ec35a87bf0d8a1ac43e786df05fe34ac17f81fd24c24a9c02e931b260602ec35987d10df61b3c90380c101a60b3c0a58011044a358611682769a5735846bf42ff83fa4984953805d26364c0c05d86b30fa21bec36780c1018e05a49b482ff258634ac1678151002208941168053015534ae6bf816b1a550bfe9b4816925de07f493092a700ba4c6c98180bb0d6e1e9c39586b30fa21bec36792070182031c9b682cf05fe054498c80130022015c112822d01564d3c1d18d1aa6db05a497781fd24c24a9c02e931b260602ec35887cf0d36481c6ee8d7f074605b4687868d1b2e00fc038536983fa498498d9303254e017405d86b30fa21bec0a392070d6a1efc35b87a70e560bfc98c814502d21b149b4936d025634f29b6c16b26c2348a9b4c1fd24c24d8469fcd431a0e34fc90c869f835e1a7a9b0c05d02554c660b68d7f1af606bc1178224a613140c5f042ff83d24c0c06080d3019a06dc17f52ef83fa4984953805d26364c0c05d86b50f7e1b1435887cf0dbe4bbc9a493611afe4c646b0816902d634ac0279308a6c34c6c977934903fa4984953805d260602ec35987d10df60b3c9b48225045a4d829b4d31b25de4d2416781fd03d24984953805d260602ec35b87a70e56481c06080d3019a06ac98182ff84120a7435482fea6c3481c9adc0c101a609da9a7c1fd03d24984953805d26364c0c05d86b70f4e1cac35a87bf0e86481c06080d3019a)))) (q (q (ReplayFast.packedGroup 6 0x19549a3857b1b1a364c6be8597269d356e1a280e5028a109c9c08e4324a6377269ac4151a274db490a43458ca605141a2842d0c97022c6ad43c3811637aa1a2cd35059e0514040814300ba0d1432583c31c6e01a46a680fb02561b143df86d10296344c6c6816d1a3237c4043826126e938b61348e5a9a27353417a860b0bfe19546df82c111330a845a343c3828a34d41a286530286103427d82cf0caa106c20783c3079a2ef444c889b1a264db472b845501b209847014d138caa103417a860b0bfe344c9a38d571b960a841608b429a270bd4330860b0bfe196c32a82c125ce0cec5d3464b870a105c2088d9b1c8638b496a43459a6a095c040805d01761ad43df86c5068a494c6898d4c868b0d1469a82570102017405d86b50f7e1b140a285911cb24db43254e5980ba344c6ab4e4584c21742325c1450b2234d412b808100ba02ec35a87bf0d8a0b3c9bc81e91aae192c66dc5950b99192e132864a83d302040f4464b8b220bd40a1860b0bfe19542e88e4100d24dd41608d57054221ba2c8c431086a39021a2cd3504ae020402e80bb0d6a1efc3a186b30fa20b3c0a284e30c9639649298cdb0b220d141c54591874a39121a2c6fb010200541a2822b0b2246129c1c0c525cb035c13b4e59828a4b9472c8e4b26f710d49b64e599a6a095c040805d01761ad43df87430d661f4437d86cf24f64e1c1348e58a5cb4e146f88d3504ae020402e80bb0d6a1efc3a186b30fa21bec36782f5028a49ec9bd9381270609b49728390a70f34d412b808100ba02ec35a87bf0e861acc3e886fb0d9e051493d937b27054e160a29385053e392a9c2cd3504ae020402e80bb0d6a1efc3a186b30fa21bec367814524f64dec9c182651cb30e2c1d28e58a70701749c0838b07220e942a985d51cb14e0621384351cad4dee02e937aa6e3022c329842d1ab534d60a2936926e24e0420f8d34a7034dc412f808100ba02ec35a87bf0d8a4df66898d429bbf0d0c02e838b074a377a9bdc3a307154de602e8d131a814dd632f86530cb610c427d80d901e6147217ec25f05f94dc60a293691bc94db613485d0a6d30a7c6e6536585421a2a9a4c25b1b650bf60408daf03d2350a14fc435268d07a607d82a1253905160a281e926924da414f8e131c5d0a7e17e8081059e0a7a17ec0dd01ca0bf214fcdfb0ca647449b28e5d1c76107c12c805d01761ad43df874326da019c35b87a70e56050c13081fd1ca20a7c92f8553041e0a74182429f84c2022c329834107ce031414f536d9cba38ec20f805d1b8615541c7536983d237829b2c65323a238ec1d1918f1ca14d766e18e5d0c0e17fc32a8e3b0af64d3e2aa8be8a69307a472393491c5e07a4709cdfb028619541318e1306354d260a281e91cba494c6f05335845600440a5527381761ad43df874324e548c62df8d3e9c6b07f46c74db59c3a0c6c1968e088d53050c32a8db70d520c6a44fc29d063d07f60458653084603cc0fe83e683d3194c0f491d126191aa61968db48603386471a429fa6061aa4180409b8076026a0f4c4b503d24d2425a81e9266a12d46ed82cf1b7e0a7c17a860b0bfe19541608b46853f0a8417f41e9853e051425a8e4b26fe02040a1805d0caa376c12c81e9113e389418f829d269e02ec35a87bf0d8a48c29a7c0e31b19227e6ed8655059e228c44f80d901e637c20f4c4b5053e10940f48e36a633031413c53099c96181c2ff865526310a7e0a284b526fe020402e8e4301ca4c2412980bb0d6e1e9c3958ddb053e4d2671282631be10a7e25a829f266b09846f8429f896a0a7c72553198af64a3c5f55309896a390c07281451c964dfc040814300ba19546ed825901761ad43df86c525de389418f829d24614bbe16792a79c86197c32d86550a324c246c64dad9c1e0cb46f8429f84b20a7a0a2c653028a36b290bd2a90df936b66d692a725aa36b490b92a784ca37ea90bd2170ba1486e207805d0686486a92fc05d24370e8c1c652179b5a391c72884331c76486c717865502860c7c1d18dad1c8e0d0c207805d24be485a709c32d1c25497e14e805d0e8a1e9c3639231a65e0bfa90dcdad086638ec1d18343081e0394040805d1bc2095c05d86b50f7e1d0c90bc38d240f154c2e74e2d84ca37c26d6cdad04ca035c06484b50ca6356c6f84dad8ba2362e2ff86090866128269fc05d07460e3a691c013071507f601480d8828b022c2178d5a8287034c06a81fd0286037407281451a1235c491085d12691347607d936085fb34749108e5083d34b5c72341458286038c0f48d81028a49246c241458286038c06e8d0b01ca363c9108d8d1afe4c6c6c985970ca619546c48145059e2f541e38d3e828b050c07180dd1a1603946c792211b1a07a46bf931b1b26165c6c080b503fa49846c482cf1a7a03ec0a28d7b036e08fc92f414580ba00fc0d782fd0455050e0f481fd01aa034c3298143028a35a48e88e5b26911a7e35c8e2483db0b3c0a84145828a050c0fe81e924c20354069805d0ca6485c0ca8da326361a7c0f691d11a46362c36787d10d6648c405d4d8b829a053c07d82cf1a91348e06980d503d2050c0ca8da303fa498402e8d351a4602ea34fd31b242e06540a2814301aa194c32a8dad0d3e362c8e8926325c1362e7208d8b1b3610540b692948d3f05a46d6931b01a603540f48143242e) (q (ReplayFast.packedGroup 6 0x194c64f4d5b85fa09840a4d2070d6a1efc3a186b30fa21b3c90d925f0292389217ec1430c1617fc32a939505f9345e2e8830096fb050c131865506360cb46c246c18a06327a1a0c255243d0bf61a081450ca60bf49a383010d8238748e893631c4923ee3298d7511951b061808d171b6d0bf617e83411c5236dc0a286530c0e17fc21284291c3a15ec354830086830bf40a281430ca6182c2ff8341081a23ec27d934709fa356c6e191d10582493c33f86c125420a845be46c19cb21b046c987cf273d370e3298d9b231e38e26adc653070a107c6cd918f1cad23ee32988fb26fe397420f841b24664e3a47dc40d268d0d0617e808100ba0d0447d9347096602ec35a87bf0d8a4de41a082fd11f6020402e8143028a4d1c25980bb0d621f3c36f865309f613f430585ff03d20b0469e867f034d23ee0a286530c0e17fc2138431086a4e046ad88fb1b810d06040805d06824d1c25980bb0d6e1e9c3bd81450ca619549318de1068b0514275434185fa05143298655068212cc1a2926f084a35465ec82cf1bb90d16040805d01761adc3d3877b028a181c2ff83850af6370c0a28653068a1aa62aa8caa868b0514329865524c637921a0c0d705fa020402e842f085210cc7218dc11c720d0c12d80bb0d6a1efc3a1920707210bf61a082fd1b6e0d14040805d0d524d1c25992369a2f194c30385ff070a23ee2aa857b19551aa60a28081086210d42168e1d060238942aa8343243649ec3a083d18fa21d2a17ec2fd068310342088415081e4d1c90a42fd828a020402e865307a24d1c25980bb0d661ad43e887bf0d9e1bec3a586c5068239649bc91d103d24a7c17e4341a68e020402e80bb0d6a1efc3a183411b7207a46a543e381160f8a1a0c05d07460d021e8c345010201742188435085a12cc05d86b50f7e1d0c1e88db90d5236fa1e8c08100ba02ec35987d10e961bec2168431028a0f441d185911c6e23ec1ea85971ba50f46040805d01761acc3e8874b0df61b3c21a8431085a051468b83d11c6d345e040805d01761ad43df87430d661f4436781451a2e0b3c691cd2302a1345e17e8de4868b0514040805d0ca60d1468b82a31aa238748e88e25268e12cc18080bb0d661ad43e887bf0e961b1493d801302563522151c6530826103c1514d519a2e05143298655268e12cc6a892cd17b13546040805d01761adc3d3877b028a35429c7c6530c0e17fc720857b251232aa9c5c0eb01b1345e1a281450ca6345c70e91d10866389418093638d72374293dc3d71ba1345e1a2805d028a345c2068081096602ec35b87a70ef649ec2068d5183d213ac6a8527b881a370e2758dc2a4df0514329865524b72f641678dd29a2f1034040842f086638dc6dc825b01761acc3e886cf0df61d2c1e8c8fb24b60f4247dc25b018a032c04083e907d6345c0298dd311f602ba92dd27b1ba50d161a2934709660e8c208808100ba02ec35a87bf0e860d061c2838b071e0d041a19213251e392a1a2c3a30822020402e83451b6e49bc18084b30aaa496a937c0d70822020402e842f1c4a49bc903921aa4df1d0c3df86b526c602ea1a2c411010201741a284b301761ad43df87430d621f3c34d83a30822347602e938a868b10bc1d18411010201741a280bb04ae227e12d8dae868b017435986b50fa21efc3678743071605260a2808100260d0c0a882cf1bb505160a18655028a0d140a480db01c603740728d891b02342c131831b010e363c1968427113d05260a28d1d029249bc13392d10e9d49be9c781499a3a01ac0a49249027905260a493871a3a09842e883c3068a4b849c84d1da7364e6494a926f1a394e7e36f81a69a3b020402e80bb0d6a1efc3628d1d1a894e669cc939782864e5a9ccd39b0b7a4e1c1a286531c3a4e648e892e0a73705241a2830125924e6a9ced2c906014e6e1a28149268e37b29c8cda327214e662599390a72f182c2ff8655272b098c18d831f27270cb415e5391868a020402e9237a46e35229c7c3451bd94e2e038800907154e1e1c28318a48b03ac72d4e3584c638d2909c6531b6b022c1f3489fa42603623cec5551b5d05260a28431029237bc0a180d70caa0d140a284311b6a05260a28427029237d40a180d70caa0d140a28427029238a418d832d1c2105260a2843502920d14180879d04b210b4206808100ba4e1c6f846a98746017444f4149868a051421686a9029238949248e0e829305243548345028a10d4180879d04b20e8c20680c501ae0344040805d0686165c9c5820b035608ac92286fca717154c90d874104ee1f4411686fb045105260a2842d01ae0d140a18655028e05249c58e25063e0c6c14e8321271b363497b8d4ca71710340408345028a10d4180879d04b24e2602e938781761ad43df87430746227e1a1838a8d530d140a2843506021e7412c842d081a035c040814300ba195405d86b50f7e1d0c37686a90362155490d81ff113e38923cec79d1b994a5612e8db28f3b0d1406b81430caa374418d832d1b9d0d160a281430c1617fc32a82f5068a036c07180dd01ca36046bf82cf1a16021c3ce8d5b1cb64a546c68d7d268e0b0469e8d93270b0a846f5c5971685356e21384311c711e761a280e301ba342c0438d811afe0b3c06d81430ca6356c72d879d1bd5396e033826101b1356e0a2842d1ab537ae1c286070bfe) (ReplayFast.packedGroup 6 0x154c95c842d07460394206805d028a376c6998083007a48720f6c6550196194c0a1816701ea182c2ff82c1257210b40f64b7d8b2e350a0f6d30301ca103403692bf00ba2df43ce808301761ad43df86c503da01742aa8d5717a70a840944b7d870a17fc303857b01ca10340a28dbf15432a846a6479d8f3a3792550c2a117251d0e072840d00da4afc02e8d7904be498405d86b50f7e1d0c91848fb81761ad43df87431a7d1d3613286b985461742348c65f0ca619740448087011634242058e091add0d16044923b02ce009407f834501b10f5607180e51b1d0d16075818e8447491c34d414988524d1a0a2c05d010a1a4490d406d8292038c6c0806d0292038c5be406d828a1ae468986b9028605140a480e507aa0d143298aa104c207f411183011c4a165c51d8081028a052405b86b907aa088c18080e502862a84130806711f62f541a281fd1c4a0f5c3a687bf0e860d0c02e806d07152a8635c81450292037407283d5068a194c1118d15060248847128597112228ec35c83d5060205140a480dd01ca0d1468a92211c4a165c329806d18860ec471948919b6e0c0432986070bfe15ec70e8555194d1ede3db873b0e720c9a111c2230d73052433fc0e31afd0d16329865506890f561ea8429268e19fa354d24d0e8119fe693814887ab052407280dd01b605140a186530caa37d47148d1b1bba0994167808711220364151c4351b15087e160867f043d088e0a2928a83db4a8c6e54149829207b40a286531bea34c41518e0307aa088c35c8dcc87ab1d3c6d98e030cc2194c30385ff0cba19541c285550af6329c5e98dcd0b2e08846f88aa124420932151cd3105ea05240f68df50b7a10a49ce4149828a194c30585ff0caa05242068411082a103c15192151a6a4b2435491d11c4a36fc1ea93688d53104420782a326e238da1eac2c11a9a0bf616782a11679088e329926c829305240f682fd1a621d3c1118def0d3e020402e80bb0d661f443a58dcd0ca647446f881450102165c1ea84471c020eb462142fd829207b46f7843319b505260f681450ca6181c2ff8385029234c43a782230af61aa46d9414982924b241d182fd010201740f6936701761ad43df87430d661f4436781452682348a0a4c14503da05246ad874f0ca619549a08bd8829307b40a4869f01ae02040a1805d0caa02ec17e86b50f7e1bb4698831f04460a749588db29a630bf40f681451a274a2c6f6469f89664a54111414983da0bf40a483c384aa36ca0a4c14301ae19540a4831b085e36b4040938882930bf421780d703da020402e9367029202ea17ecdcd03db05140a1865305fa019c13081ed081a344c6a38e3f0ba21a7c180841b1a620f0a34fd37f028a050c32986550d3e0b3c6e1889326e9351e689840d04c20e1420b83c303fa4d1c6cd43c38786390a689c40d082210542078d1283db07b417e826100ce0514040814102860174330865f0ca619549c38d4706360c7c190829d1b46174470c8dcf04b202ec35a87bf0d8a354407981fd01b2021c465818b0b2e1ff46c6816d1a31373e0a18ddd1afe350c07980fb01b24bdc043816d1a1d368e040805d0d46139c12c80bb0d6a1efc3628d51084a373a6a8c05d265e353a6a3d38703da0bf41308067028a050c68b85d111f64a2c6a348fb9c520c0407981fd11f603626a3c6531bba34c6079922a9a2f1a8c9458bd59c52109470e44e789ce395c2128e408d4737742128dd289cf10a42198e38868b354471441ed83da0bf40a182610caa0c7c14e924905ea0d146a38d1683db0d1417e826100ce0514040814300ba194c0f68da301761ad43df86c509ce4db435183011c5e38748e8937511f723ec71246a384c2019c0a281430ca6195434f8e5907861a8c1678bd51126165c9ba8e368d4701749be469f8ca6195471d8de11cba474416786a31c8d139e040805d068a0bf413081ed1b4602ec0a286531c8a139c34f41ed868a0514040805d0746384c69880bb0d661f443a581ed1ba20c041eb83c31c4907b635a87bf0e861acc3e886cf028a020402e83c30716377c00981eca457234406c44e78d6e1e9c3bd81450ca619545ec84e7059e140c6bf4e45868a384e72282fc9c130fac459434585fa09840a18655068a0c7c924829d1c2638246a38e189b9f4cbc6a54d47810201746e7825901761ad43df86c5265e351a704c4331c11487e97681a69c270d1417e814304c2195418f829d010201741d18d5b1c324b5c709842d243e096405d86b50f7e1d0c362922a87af0d0c1eb522b8716004c1a181311a99487e91582fc9ab718242ff8385086a12821a2c3451ab60514329921f0d3f374470e830123a21a7a90fcd5b1a62020402e80bb0d6e1e9c3bd8345028a194c32a84eb24c637842188dd2868b356c69881450102017405d83450d661f443a5921f1c5e0c042168e25068649ea90fc2fd1ab634c4040805d01761adc3d3872b0d6a1efc3a186b30fa21bec3678345018a09840338145243e0b3c0a880130022497c1128553045a4d3290fcde1085a377e35a87bf0e86377c6ed43458102017405d86b70f4e1dec1a24d5b828a194c32a84331ab6496c70e4d858872197c32d85030a3236126adc42f086a020402e921f1ab602ec6c482571afd487e21c81450102017432f865b0a32356c05d8d850a0638bc12b8de09b0b))) (q (ReplayFast.packedGroup 6 0xf9c1d9807b0092011c93e92c3133d04c62188344811f182c2ff82c10caa0b3c0478dbf11323532047c60b0bfe0b0409a82cf0cfe03bc04786810542494c6ab408f859e194c32a886d10de2cf45a183cd09ce165c1e780fb1b9606c40f481310d8e1b143d387bf0d121bfc3688017044a052c01c808f045a05a40558d208d0f19541508d4b1aae139c9a74681a4a6372a33fc06d0caa339c66f938519fd165617e83c30c1617fc160813500da33a46e88ddb1b5e350c6f2806501de0a8420d859103d216541d98d7f01be343c2eac04700f516560368ce901de01946ee80e11a1e011c1d7807a8b23181c2ff8dd30af61e745c942fd8c1617fc160806d0cbe1974132814905fa33646b38d6f19c2357469d8d7100ca03bc150829f0866036404385910d210bf61328595053e01a41c284330baa157417e93751c66195416788a285fb0524132860b0bfe0b0432f86530cba0bf407780d9010e102c33f8e251a5e38a47048d148cff194c32a82cf10de224c44d888b05fe0f2c1508dbe85fb182c2ff82c100da194c32a8ce719be33bc67c82fc8b2b0524132860b0bfe0b04036865f0ca619746748dd11bb636bc6a1806501de0a8414f843301b2021c43e88750b23102c1e58872853f17fc304829f09410f9e7178d890cbe194c32d85191c52140c64d43d5896a4a2a1e1d31319b10d161a28385084a0f0c71292ef1c8d0f0e32d865f0a320f0c71792531cb90f0e32984b51a2e4a2c6c483010a06165c64d4345868a38941679308868b0d147178e5d059e165c9ae4345896a4a2c448859706010a8e1de804d00f507f671480e71b11050e0368ce301ce33da09ac13504ae09546db4135913e3742096c26504f101b60968135054607f4036867f0e9d01b60968135054607f40a1865504ce0c7c14e831b0642022c329806d2476059c2ca834502d203d4217859104b23862036c143026a04b4151806d03f90a8e096814301c6039471a8d2683fb04d404581430ca6195415183d502ce00cc1f380d7081a10bc34f8680826b04b41e181430caa099c18f82b10caa07f40a1812d063e01ac09a41fd8d7207f22cac6530caa02240a1816701ea00c491d8169025a099c18f829d06360c84033805d068a1644062840d010648f405d85951a7901b632a8267063e0ac40368d64878704b430585ff07861a1c693932927264b7a343c0e300da35621e1c12d0286194c30585ff0caa1a1c129831b063e0c8414e86b1011248ec0b382bd02d203d419683c30b211ac632a812d0286094c18d806d25d2358a343c687025a01b495f86b10b823862358c687081a4b24096468780da4afc151812d07aa1a0413584368d03194c32a80890286059c07a923b02d204b402e831b063e0c8414e8591010602ec35886b50f9e1efc36f86c5034204a469e43d587aa0a8e9cb812d825a0a8c6f6459580ba1ad43df86c5256a04a2151c12d0546194c8e8808b028617fc32a86090b2a0f5233fc42f26d916560b3803307ce10b425042a3854607f432986550112050c0b380ff00d604da273cb7d1aad10de6f88dcd0b2e380a151c2a30b9a10dc0968594886f0a8c9b68437025a349c6f88343082e02149a486530caa02240a1816701ea017405d86b30d6a1f443df86810d8a3734273812b1a81139e32986550112050c0b380ff01ea01740d88017007a34b221bc12d07ab01b46b141eda6ce3732096c06d257e050c02e86530caa1d340968d67060202240b392db006607b404182590b2e38948e883e71c3a103421183d51c520e8c90e41ed9ba204b63a681430ca607b40968261068a192c0fe412d83da01b40a186530caa4e1c096808b23a20f9c6b4803302cd04b69c3874d096607b403692bf02860174329865503fa02240b38025006603d427384370b2e36fc71b8d4d03620a8409686c70f4e1bbc0ff8553073a0eb47244437886e376a273c05d1aae37946e58e41054206c462186c70f4e1bbc0ff8553073a0eb473044378ca61954044814302ce03d403692bf00ba021420d85971b5e350c15081290d8e1e9c35b867f01750d16330865f0ca619541a241fd80da4cf20f6c74d03da10dc98180d701a21d3427386530caa032c0a18167006203d491d8169081a4c8414e868703fa0f546a78ddd0d47020c94e4687818a035c03692bf04f20c842c886870b2e4e32343cd5725ee364a2c8cd4325ee35fa273c06d257e050c6b88d7903fa4b4a21bc06d03da10dc06b80cb0e9a4afc0a186530caa12cc95c84e70b22059c07a86a30b2e1a1c8e881fd1c711a1e5ea83d5084a38da2c8cd71084a35a221bc06d257e109c9c0842d1c86165c6ee41ed881a035c06880cb0e9a050c02e86530caa03940f68591194e4c0c3a18167006203d410584370782474495b8d4b010602ec99086b5053a1a1a21bc06d08724afc21b85631bc639842cb8e48994f07b43a684b3194d164606b80d1019601b495f81430b224dd42168dd30b2e38da653c0e5081a032c0a1805d0ca619543a1816701ea2f541e091d1256e36e46a58083054249925eac40d00da4afc02e8bd5010602ec35a87bf0d8a310c2cb8dbf17a63532621c05d1aae2f4c6e54bd5881a01746ed8daf1a86021415080bb24ce4ab23a1c06d257e194c6b48d7923a24b4a0f6c0d701a2032c3a681430ca619543a18167006203fc98181ed0416) (q (ReplayFast.packedGroup 6 0x6647128085028235242ca860b0bfe0b0415281351ba2165c18081491c5207f420780bb0d6a1efc3628e0700da33bc099935e8333023c30585ff058206641e7829f0966050415286610cb6087c19c83cd23220f0a1e6c19901de0f321e7c049079d0f0e07786610cba09ec12792d907850f3604486530caa09e433f80d325b9087e0cc80ef02660f3410f83cf8112198432f86530caa4c2a10fc065043d0f360cc813302820a941e681330787011c3408e4909ce378c2cb8d39079e03dc1e1468181de467a33fc6610cbe09e413d80d3047e063c91d43cd82820a9404486610cbe194c32a83cd031e059407a83c31b7e36346a68d331a320a840b8895a8787165404284e7063202ec35a87bf0d8a04a41508daf0b2e372a14fc265011e182c2ff82c1033203bc330865b0cba0f0c14f833904e6093c96c8138853f066407780650cfe011c03d83af053d19fe32f8199026619842ff8609031e48ec2eac19309350f0e1e1808e8b2b017c0308d40878747b406a934683330504152806d19ce33d466f825b0542066467f859719d10666042806100da052467b8143081e02ec35a87bf0dda06640ff81b119d106661329206811f023c0cc83c304d2173c2af8d76886f098413b43d580da33f417fc2610abe173a0ccc1991bda06646f88199032e480417f4345836e078a18cc40f0836395a17fc08f0332065c026834500ce0bfc03d83af06310bfe32f86530cb6030406282fe868b37341ea8dfa83330d14047806d033233ba1a2c34500da33d40cc808e879f488c6c94345811e0d141e7819981de098403386610bfe196c32e860904f209dc19c8199049e011c03d82c3041e0f9e1cb849c879f01b467f925319d10d161a2808f04c24b421e6c3cd1b1e038468543cd81ce037c68d43bd80da33f21a2c06d077a33bc7128dd11c5e03bc25a83cd0602165c1a292b91c390f367178d890292361471443bd811e098403683cd19ea391c6ed80ef059e0f3c9538279011e376c6c6806d19ea198432f865b0cba0ce41de81991a32062c1278da502da08bc49743cd811e09841f3867f01de09e4077826124c2198432d865d067206641e683bd049e09da1dec0ef04c2019c30385ff008e01ec16183bd076615cc10743cd8b2a10dc6c880e7081e0f322cace5107aa37721e6c65b0cbe14649818655079a10dc72e8de1059e165c0d788970b234aec11544378cb6197c28c8653096a0f543608d7e87cf023c1e7d30d086638b21e6c6530caa365c6d38d7b059e12d41f3419980ce0b0c980408f8332023c6b141998332023c6f643b580ca012c03d4199811e066430585ff0582196c330833b0caa10dc9a09352844b03ec5e9421f843e0c620ccd31b0331087e1d9807a8333023c6f8808f1b66023c11280612692196c330833b076a37341678d81043e0f342c883cf03324d546a243cf8caa0f3a1e6c60b0bfe19541e68ba705824b9a2c8c1e91a890f3e5d383cb08062e6a1dac6610cbe062c6e682cf0caa3604688816d12dd0a8e35b80ba843f182c2ff821e844b08940478db2844b023c0cb93490cbe194c32d82a3044a10d417fc51d09f5089607480610102373416781b1070a1acc3e886cf0df60894116927f02d2053c0a580fb05fd0e166fa840f0176039c6c042a38c1617fc16083b4832f01b4675408f811e065c98d83c2832f0f3c6e883cf0b2a4b8418084b3011e36dc9598e2500da33bc15180c1019a165c0cb8d29070a0ecc2ea806100da33bc0408d1501be02ec35987d10df601ec113804b045e36821c2c08f079e0a8c71285950602165c2ff81971a5201b467780d5018203343038591008e0e142ba8349075e0e722c8ce291c4a198432f865d1a2a102c0c583eb02da262a1e7c60b0bfe0f3c6df82c11a9a0a846ed86551b290f3e047860b0bfe0b042ca84b30546030406683cf0b220ecc2ea86808d0f01849aa46818c1617fc16083cf0cc2197c32a818b0d020b3c343859725ce25ac5d3930525851a1e32a8dcb1b2634846ab82a102da251a340cdaf1a1e350c6bf82a102da256a2c8c3cf018203341da8047070a16441678d2b1cc119fe0368cf9251633a22cad31b011d16466ee8d7f1b5e350c20780e703d10ed6330865f0cba1954205818b0b2a0b3c1da867f054237046be85911a1919fe32a8d3d1a9e164468345959bba35fc6d78d0f1a860fac0b682a1129516460b683eb12c10f9e2818bce876b194c32a8b43167a0f2c59c42a3811e03549a382a31c4a0c046ba85ff1b6e03549a383011c3a15540368cef0c0e15ec330865f0caa22445f48147136e381c0998188854717fc04780d5268e181c2bd860b0b2a0ed404780d5268e17fc06080cd0c160b0433f85ff0c0e15ec1e783e7054616446e4467f80da33fc1518e60876b17fc04780d5268e181c2bd860b076a16566df8e4b251e0b0455043b5811e03549a384b30bfe181c2bd860b05820ed41f3859124a636ba2c8c2a10d0e0b3c6a143e78caa16441678dea879f01b467482cf0cfd0ed66cd80811b96355c72b8d93054203ec073929c870b0ed403d42fd81e6109406c413181e6109c06c408fa4c201b4330865f0ca6196c32e82fd0786165418c8069011e33bc712830101de165c098834509f614741d9807b0092012c023927d2586093c6d08d15045e24b21a2c06d19de0e1403486531a5e) (ReplayFast.packedGroup 6 0x474c0ee4d0784d6174a672cce502d603e40d1814d09ca341c0ca91490a0a4532683c40d01b209ac68384150a0a4542683d2a51fa133962068f91082610547ca8f97032a339267fc02703b933f60d886830df207dc115829d19f30b3418a4cf78ce616d40ef4cf5913201d219bc14b066e08aa677c349073933b608a81170e9a119c675c5f30e15101e20380ae849703ec9524247849619bc1234ce986920eb41bf4ce7a36a14fa672c26b01b1338e04b8007044d1ab607d86ab0d4e1ab4934808f0dca04a40a581a1053a0b34190831499c3476c27284b699bf05ac01e86cc99bb15340ef4cdb874e428266cc34906fd329e9a88226988706bc01f8227242e01ba5f4c43f03452f5602181af17a7025c692822687ab0f541134ba982de025c3558b7da4d24a925a1c6590e720c921a7c34f16730d343094aa180de48a43be496184d60c7244fc06f11331a6c44bd25d2549224e0b787de91231e743c2850691171d5c3ce487388ca1212436c63705811f8693481288fbf03e41c247dd86820afe37791bf0ef90ade15b8605057d1ac612b86b08fb7037c94047d980d246f20a2c4170289126624c849a870b095c1c247d781064cb239fc4e30e7d0f5e04283d68fab108427541e984b607a23e8c41924e11f3e03f93328f8f187c8e442fd80d20bf23dfc41124bd026e03f809a8f7b095493a47b98ca24a6a3d9c05503b91ea61d391c480e70174039406f80ba01ba038c05d00e101d602e80748b3b19342ce459b8c9a166a2ccc64d0b3112ee32784ba896f193c25b45418c3215020a5c081029507de03081f6844f020c113414d810205320a8c08102a10e36031838c812f01fc04b438b80c60e2a1c8c06307210e3e031838e829f02040a741fb80c207ea0ffc06103fd07e603081f8825f017c097409980fe026204ec07f01391e9e22491648533187414c42978c3a0a5a14dc61d0535122e30d848a8913186c24444878c36121a14ac61d052908ae041822a8c7b185c31e42d38ca20b4a25ec64f097912e632784b885af194416b42d58ca20b52320c6170c81121630d84848453020c11445438c32150a29ec6190a7914fe30c853e8f1b187c8d747898f8e1ef238cc7c70e311e1e3e3878c8ed31f5c3c447538fae1d4a342c7bf0d091cee3df87688a5b1f3c29646f18f9e1bc233ec7cf0cf91ce639d87388e4b1cec39247158e761c52384c73b0e111bde39d86f68dbb1cec36e47858f0e1e123bac7870ee91d8e3c387628eaf1e1c3ab46db8f0e1b6a1a3c7b3068d1e863d987a08f331ecc3cc47558f661d523a4c7b30e911e3e3d9878e8be71f842f9479b8fc21e6a3cac7e10f291cbe39787a88eff1cbc3bf476b8e5e1daa3acc72f0eb11dee3d3877a8dcb1e9c37246e78fa21b9a32cc7df0cb11e763ee86588f131f5432c473d8fb61962344c7d90cb117ce3dc85f28a5b1e2429643478e7a0d1a00bc689002d1a1634280168cfb19f400b46cd81c60174366434180c20d023bec0fb0253017c094474f80ce4c823a6c61d25c51d2e30f8ba887bf022c1ef40b3810e02ca057c087015d154631085508413019c10443e181160f821f2c08b07c908460338210841b019c106420b80ce082a107c067041d0b7e32a82de8c8b187c32244918c461242263c653098d132632984c88997194c26544c58ca613121cec069073902b604380ac8157021c05540b1810e02c203dc06500f5192630f86488c8f187c32342e58caa0b9216ec65505b91d0e044916e82c302240b0415f8112057a0b2c08902c9133632984cc82570f04095472d80964682395c0f1234d1ca60368cfe8e0f01b467a470180da33a237dc06d19cd1bb60368ce48da701b466f46cf80da3382366d33900dd1b1e11681dc8d8b020407c816b02951b0633d86728d731c4435bc7b30e0d061e34f81a0830b061c33881848d6b16e412446b38d6605b40b58ef08d673c740b78f768d63020c167822b0e021df43578385000a025a1c2c083059e0e140a5469f81061b9437087a70fa21bfc36793348d233e34340c133221119fe1da836703bd175611292ed0341165637e84e78f7e1b14112c061044912ce07d83d580be4be21e9c371024d0f3607c8f5e854b43841e682a521190f3e0b6901c879b3fe4870908d0102018412d90b31f7e0b3c0d880fb25fa08aa1c2c33704550cf627d847709950cde97586d2854b0a847df41ed8efa1cb20b3c6ed0f7e1ca20b1c33d0cce0cda095c01504c61954095831f032a4a42095c60b0bfe0af400a865504c60cb4943831a811f1f3c3664015802a37c40479307011e00540f68197054a017c1e780890ca619540b380f502561b1c3d386b72322058a152c0151a89058e0428384826b03dc0944015826a023c00a8e251c0e05040368cef00ce03bc6e8826101760a94990859700620c048ff80d526d9005609a826100ce023c330860b0bfe196c32e801506720aec0b193010787093c14fc0eb04f1005609a8067011e17fc3048015264200c42ea91fe802b04d41308015043f03bc05d41fd80660e0200ac13504c2023c0368cf507aa33fc00a80f301770b0c13c401580da33a42cb841b04ae337c02f808504c233dc0a180bb0d661f4437d874b03fa058c1168227002a06bc1e98ce507d61e9466e41fd8d6e1e9c3958257053a06661908302829301b46764135811e))))) (q (q (q (ReplayFast.packedGroup 6 0x102433940fd830e0a9407e821d1d0203bc1318279065a3ffa10ec21d018203bc0758e671d1a05b473b826304aa06c407d8337059a0c6c1968ebc822f045c139421d8d8e3f1c13182550362018410e8d61044d087607d92f8829f0c6c18e82eb0da9045e116822681fb061c12a81b10106018415280fd01de03ac0798e811d8a3a347338ecf059e05b434f83370456351c0d18005250a1a9c9a1843d013103f60c382a501fa401c7408fa3043a3c447ed8d6d1ad609540d8808300c20a840a78f6b008205c409a80f70d861b248df8017251a1afc942868f0546338c08b81ff0466119c2938389068e1cf22c8c6fd24d204ba10ecfa3043a3f8c023823f0cfe02ba10ec2a10b2205a410e82550362018409a804501ee1b0c36486bf250a1a3c08a8227038e0d022c8c25503624b2c11682270dfa49a47d18061054204d410ecf6b029f04cc7ff40fd830e09540d8808300c20874259859119e233cc7628e8d059e0e14358869f045603f411981a30dfe4a1491393430fa633840a745918b2209545ea81b11f9a03ec19b82d10d023f3407d903b1f1a010444b45918362224c3438590896709540d8816d088740ec167822b0dfa49a41128fa88453099413b421d830e087422181870452061c15286910d021a447e682550362442402384b3044e08b496580af09c20624381c33304f51a460d883850d0e03e42c8cf5f02663f1a221cec50d0e39da114cf490d0e3c1210ec2a5030e09540d8821d079e09540d8822904f206c412a8169259608b411386ff26ee0c84221903b02d61a42221c2551ae508760c3825503620a9410e83cf9d8a0b3c11586fd24d2089473b421da4020872114c3cf1e910876132825503620184114821d1ea108a6132816904aa06c40418061259608b4121822705c21bf4942926926861644114841522660b3c2218bdc8b2344bc1128fd0879f0b3c11585951e0908a627e82652596011c116807b015a089c1cf83e90e061d641d7844f082a104489d421d81063d247a982cf082a16420c3c2a51b763fa46de908504523a7c6a48f2b007603740c38263079e40746ab8cdb04b2429c13c80c501e6427c6a780710f9e1a6c3508233043a023c372814b029e068c07e85032309353e1cf83a3214a426c1a4855d0739336e1528fe904523a7c6a48f2b203a0f3c06e803b00ba02046a780f3213e336c038869b0d3a1a84378928d0dca026421e81a29a9f0a946a781869aaf0cb484a4d5181e6116a0c3c2291d3e352479580dd007642147f482a52132095c1678d511a8e1a7c353869b012e0264038822d07d20e7c66d909f01e640740c381a3064213f413980d708b135467f48d49079e3caa6a4c2a501d635246a7c263269642526a4cd4f210a3fa484c8d491fd2421480e909904ae353c1148e9f01c60b3c0c383210d3e068c6a3869b054a03ac04080711aa24d6482d4d51873e13f402e81af04564a149a1840d087e117c84f4d4f854a03ac84a86c7054a03ac0b48fe9203a05ac7bf804f015608b41148e9f0d1a416c84281af2132095c3eb86fd24d2353c07d8fb69a9f4d847db423180ba1bc462184e5046246126a6c4dd0ce5352e6a3869b00de352600280070709351e1678257011e1be4672801104553396167814a84533fa41528ce5045242526a1c2630ba11b5614391cc84533cac077908504524264363c32d1a8508a611481331efd08a60b780f904ae0b3c449814b035606bc36a905b26a2012c36382289a87098c13c4ce5854a3fa4842901d212a350c672909886170c2c06c4d4584c6065409846bd832a1af2672c32d01de098c139822d010e011c3d2813300f6416c0d78ce501ce0ee484f4ce59f6e017c7bf816b01f2428413180ef00ca020468a90a3032a04c435e90a704b233941134d43859e095c02381331efe03e40b58337035606bc82d823f03b90a9615290d49a834a343704d3d869e0dfa366c03b02da1b3244fc4351a0d1af613591ac854b0a9444f908d1ff242cc79d8255036240ac0b680df17aa41ac35e8eaf17a608b40ef854d21ed34ee06f86a10dca46340d046bd82663cec84682551ff240ac0b680df17aa3e14020908d04aa06c407c833705a20bd435e925d254a3efa5eac22f17a934e61db845a97a700ec06e8bd29a17020403c83b9218e14146858d0c9a5313742484d11807601ba44fcd11211a3fe48598eaf205634a4878889f042641ac87b8051080615341db8d3586fa00d40f14897912e1af635e86df022a0684699c2951a631c34697c7330645227e07180811a5e3efc07d889e9a5f03b412a81b100c200e420180af045a089c3de86fd250a154c9549343232601d41c390e69a53038c6948fbe9a5b14140d14d2984aa06c407d8d29042641ac87b854d03be0f5611683d49a5706ec0f14d2981f6225c34d8075074e43ca693d2a5245a07fa692d1bf002d226644c8d549a17342c2088069218510160768183080a02b2691c32f0ce534862ae85d29a374a643e94d19806a0df268bc3b900f5345628081a31a274bb49524d11a40203a40328087054a42347fc90b321e2018412a80811a2604cc8158f8521e6039c6884d138826344c0ca90f49a27103420a80d904d643e2688c16b0a0a3436378923e9a17104c68581952195342e206841501b209ac8674ce58dfa1bfc9429269244e1b9467293429a13) (q (ReplayFast.packedGroup 6 0x10402f80df079a04d492e86a6879b05c404b43898c42078a1c3c4db031d088e1118070870b011c056435389ee11dc262433789821d0a18ac51b0cca1452152c0971a82068a139c0ef046701348cf423188ee133c27684c484574a349428ce2844b09dc10ec0d708b507de2b2856b0c25061e29c8612811f0d541a9861280df01bc04781871d4e038c8114187811e01bc06d902301be039c79990c7008e345a047c06f011e038c7ed806f011e039407182a503ee01bc04780e3030e06c405a844283ef411c819818384c60cb40f04117869e0dea07ec4250739023e037808f1d023f6c0739201201d023e0378187054a023c07e8117043a04cc0fb411781fa060c75e8e7701f6098c19681b1022d060e06d80b5026640cc07391170266013c20282250456098c0d88fc701f6060a115c32b0662383c7068672844b0914203421d9cce037c74641f79e82037c819411796fa02d406d86fd022d060e1ea827281fb04e4196826319a9023e07e808f030e01bc05a81f7026644243438fc681fb061c037808f01fa02d42598169030503f605a813303ed023e0c381b100de02d404780fd043a40ec0739201225d08760d88687079a0e1207ecec50fbe39ba047c1b1011e0b3c11586fd24d2089407e41838362060c0fbc1b1079d060e7a092cb045a089c37e910909ce3f1a07ecfa902d63d7a047cf8d02d640ea037c187054a023c07e818300de42e20d0c465096d01be1318fef065a01bc1099061219a1e940f08f33218e00ec0fb854d03be08b43e783a7219101be17a8fef1baa37640d08f33007601bc34e928d03ee025c04c85b31a76408a0d0cfbb01f60cb413187a5113241820c1c08f2172023c7f790bf030e096c07e80811bb6375c03082a50306084c83081a11e6607dc10e803b0d8646fc94686a105460264038840d07d20e7c21d8d51218d07de0b69022834303ac1184183a17e096c9b28fba822b06b46aa86e903ed03f60478fef030e0a9475380fd2172098c077832d026604541398fbb1f063ccc11680fb00822ea208ac1331f0603bc811816b1f7603ec0328061010e011c03d90c91a16345412e90cb0d7a433a07ec2a5011e3a9c0c390bf030642e47f7813301fa3e0c79980f9008205bc119928d0d7e49340d08097013204540a585b30e9a1ae411b42338d8608761128fba8343010494686bf012e071c08a4183811e42fc1528ea7030e42e47f781331f0603f4799816f0266061448f40fd82663e0c077804700f63eec8118225219205ac92e83b90dbe34b4863408f830e0a940d8825501fa060c131808f03423c4401d8fff065a078419b80710d361be411941e181e609e20d0c08f04c606841098fe31ffe0cb43d241a1811e3ffc0758263065a1e947f1826304aa4dac621408f84aa06c40418061011e0684109821d1e8241cc88c803b062a03140799033222e05b45e9822d00b215340f08035070e49e43ed92a907d201c41cf837c870f1054208911b222215741a3c3ad07390c56131903302da35845e9421d843a0cb4131808325ea4d44119c315044d087636380f3018a0cb4131821d046605b45e98315845a09d2119c0f3018a098c8249047082a10448258d21207d08767a884151a863d4a0d0c08f0362095410e8227034208ac17a86511e8240cc36682331c1646320d0c1b104aa0874113822d04560b34131832d04e6030467e83150d360a7403787dd00763c12047c26303421a84372808f04260a7c190832d20e640cc99d868c811f09540d0869b03621be4113822d0456194435086e5068e40cc1c38f8b1c16023a1c3c26301d6013c055816926ad0d1e0d0869b04aa06c437c8227045a03ac131832d04e5068607582631aaa0a7c196932720e5060e07e8183030e06848034337a01e0e9c80841a18342404c1098fe304aa06c47d182a10b220cdc1134341866619ca0d0c25526ca3e8a0c1c0fd030e0a940c180eb01e606847a4903b02da06c412a8bd3045a2f5483c8cdd22610b469988098834309540d8808300c20b3c11586fd0dfe4a149549269244e1b949a182250342339400280711f522fa47e841a19e0a05b47d4418381fa061c0c1821304aa06c415281a105a241e48988f49207605b45e98337845a3372168c2a5030e03f40c18213034209540d8808300c20b3c11586fd0dfe4a149a892a924d21b949a186af044a10347828fa9007605b40d18071013213f421f839f07d211647e841a180da06847109079221208c6346823f00a202bc27082310e0633da118c33504f5068612a81b1059e08ac37e86ff24d21b941128fb10d1a08fc0b48fa903420c8413d418381fa061c0c182a4843b095404180610dfa4a1495492af268601bc03a9283081a00ec1cf83870aa633bc7a6414da3d60c8a047c2550362020c03080f9007a05ac03783370d361a7435082d1011e1a0c33e86bf0dca05341a092830a4e068c235862b046233b20c1c2550362060c7e682cf1a9608ac0b486fd255235540378fb1007608720c1c25503621a2c1508e1f1c4640ec0c18f49007605b40378bd3046634ea0c1c2550d160a8407d889920f24d6419082550362060c7e682cf1a9608ac0b486fd25523ea46aa86cd1f6208763468f0483070c8412a868b0542442419a83332076337c7c686cd1e92060c116823f188641e20c1ce2100da013c05580af0306) (ReplayFast.packedGroup 6 0x137440f48058ca220142d088b290df18a432880cb0192031c01180890142207e6ea88b2859f22e46c482cf103d211e176882f810e093412385b71bc5204e3c787108d670b24483886f0c521acc3f9c7c30c791ace3f3882f108e0b24483886f11621fcc17686290192021c01680890f160824409863d0f921bd434a86b303862254126832d042a362440f82a11c3a05ac0b78efe912b167c2db889b1ace2252359c8b10fe60bb40458087048e093c196859f1172207c44d86b30b2e1762423c2c9120e21bc08588cb0f861c344238d9584fe0a5a458ce09038622c4085884704fe0a6438a87cd119522c6043808903091f9e16489070fce22c44374d5f810e022468dc4df02420632469c2ef1b65232e314863c87cf18cc1f348b1902618a4423887d838e21d613f929290b7135c3814851a3ae1d32426cefd1e120a84787481f810e02246af8d88902f08bc79b47f1a3661d323f3c2c9120e21343f38817103e19441168dcf0fe222e40a38dc91c1a388c43a47f18ca2388c3f8481f8442207c42881c710b5214643e88b10c523834469863b10b621163e1870d0e99205e116801b005a21146cd881703ba383a422c0c9045a02f404482771fd9205e0438089045e3c323f3c2c9120e213440b87f10fce1fb431481c71b161d3240bc8cb06660b24483884d108a3654116801b005a07741998329019208246e48e0d10ea205c7148850908b08b400d802d03ba051c7078651045a373c68d8e231089346e1168dcf0502071c40f82211a35388e31488b29bdb1f1431e4d959172088447f48cb8cf208b406480c7017a09dc18f833a917337b445c816d02de3dca45ccded010e3b9c0b58f16916b0324063808b063e0052459c617263d22c646588048d23185c252879d0d121d8c348484f8b4e22e2426c2ef019603240638023010e02246d9818503160284085812109aa213497887130e2a1d8c42788b51162387c459484f8ca2185c711484d8ca2185c429884d109e21442d98d949c5f193c32c4e2d87961662714c1c71c1e389416790669c4b41747d682a120ad388e2d986589c430f2c25b4e1f88ca121a706c08b011213447064e1d9eb63b740b68f5c9c33121c14b8e138e2a1d92707c0891fc1383623884ca9c170bbc04380890315382617780870112093c336818a9c0f006c701c02d03b938061508e7104263e7a6afcd5f05423d6c7ce81711df937ee27184b89beb09e41234d5f810e02247ea8f6302e23c2268dc65101120b5c6af8d1a9be31ec439e4def8e7a1e3c29e4ded810e02247858fd702e23d926f5c24d019202f413c4de58a5e184a6f1c01b1bbf00b40f14ddd8aca166a6ecc73d1baf1a542ed4dd58b4216ac45c48cb828e232a6e9c6510ed137460458835046220da6e7c5a10b5a20ea169c65105a523862d485a111c1362604380891b0b36246c28f7502de3c6a6c4cd891fb1362e38a8d8a9b9b1194252863f1b971f0c3ae84849b9300ac00d81269b871f2c31f4dc188be102a6dfc28123bd36f6015801b0c46049a6ddc08b011236e623b84ca9b6f00ec0389331013522d645a84a51161234e45f84a511a536ce04380891b5f136c0c54dad88ca4bc46d3c7130ec612226d2c697090d368e31786469b4305c40b58f129b3708b46cbc0c9017a09da6cac4a508ca1a7e34f86889b272ea42424d918c9e1da26c7c78b0ed2179c29f4d8d8c5e19dc3234d8b8f9a18f26c4cf6902e23c3a6c2c16b02da3bb26c0c16f1e4135fe1308d789afb014c0574d7b88de126c24e8431068d0b4e2d382210fa64a641694d79836e082a6bbcbe905e202b21a3c349068d35d62aa838e9ae7134c33f4d7184b649e26b7c0e520d913a627f84e89adb109422d4ced8b5233b26b5c465097135a62a1917d0c790d5623c849506aa184a6b3c5230a7d359604491cc9ac74c7431f4d618d2a1f22111c22307153576034849e9ab703ec0a54d598f0a1e726abc2670411353e07b80fb1dbd352e131831c9a93017c91a4b7d80b2468a368cb7d0da2052a6a3c059006d350e0d7822f2645350629a86350c2534ee06280c30ba133562158cd49a4349ac0974d1785ea0b7213dc31b05b6053a13ac27b018609d268ad1d70e69342e1838cfd850e0b7267bc4e10152063a679c263063d33c619f8d450a3933b6290853e99c7136c28b4ce181fe057a66fc5830f19337630d873c99b703b422e4cd586a20e7235fc61d0e790e0e35f83f286f30de4010838298871cf434a85dc97d303b40574bdd80a60ff45eac34b06f52f4e13f871505292ea63b1879c913313442388490912f1d743c5853d0bda1212449c5ab0d111f7e31b84a08fbb1cf43d0859c8f4b18342a88059069a0dea381c46f09211b3638f91d725e11b1e31b82ba8d7f1e6c3a846bd8c6e126a358c533006d1abe3b187cb0c751a7e3af84868d231f1424385e30c751a3622485ab07e11a2e2998531006d1a1e23884c48d03057433fc477098d19f617486728b230484248456b822205da2b2c7a10e79146e32c85df0c7514563e9828125320b5a273c7550ee512ce14082d688870214041844288d74c7431d4459810201fc0ce81748887148c2ce443f88ca12f221ec01d03b9028627080a105de0364043818a8877134c265440980a602b2203c2cf0609101602a81e287ab4a343a043cf80be1f448e08128879b))) (q (ReplayFast.packedGroup 6 0x38c6aa869d251a026c11790b09cef14441cf806922860e9c89f8f670a2d144606780690cf239dc7bf851103c243b27bfc0691cba43a41d390ea9cef19e406783a3074a39dc2888e5d21f539de73b915483d33cec70e839f00d201940f48f7f1efa19e472e8eac9eff0e7c7bf8f770a3a019433c8e5d1d653dfe032839f07423df433c8e5d1d613df628e8f778052006424784d906f507a6032813d073e034405f81e908b53dd6276918e830302fc00c8180907f0ccc0f043d3804a006401387b3080a0bc41e941e99e763574200839f1e3607a441f80cf017e09e40328eb49d5f13b40b0483f80ca3d8c8cc83331d6907a61cf8f1b0802100c1fb8f3b1c3a3574288850f019a01a40338065107e38247b1919906520ccc0be8eab1d5a3a747438e751d5e399473f841701be07a27b1c0651ec6065a7b9c2ed04a13da66c58d94907f38741cf8f1b08023cec6ae83f71ed2466406781e1004e3d24201883f06e23d067a08ea70b0920fe03280250032049c178883f1ed7399474a8ea5845e3a927b4c0cf019a195418d80149ecf00a400c83ff091e0dea7b2c40108b53d8e068806700ca00a49098f5f82561c1a7aec15d050e0b7a7adc02900320dfc2da837a9ea7084c83a4f518bca0a5a79dc46111b13b5e3e1870d1b293b2e8a083a7228906d60da81b30be523063a29277237e49e400592a488c313f4230844b073e034405f806900ca230422f8eca9da7148c2d1853e918311841cf80d1017e117c4604ea18a5e1542478c60d0c021272460c44b1cde0344067806700ca3a8476984a9118223c42aa85d31dad391626184fa8fb702043ed446188963cec1d284611c893d36290853c9e6f096c9b24e459e760e9479b8e4508960e7c73780d1017e019c013845f21523d24840821310413d262a684049e7739bc79d84a912053cee225839f1e75230625484a311823d063198e9e9e77034405f80691e813cde2258f371e753d0622f913c9e770e7c06880bf00d2117c8a04f37874a112c1cf80d1017e117c8ab4e4588960e7c06880bf1c8a117c7cc4f2b8e1a0a6a722c44b073e034405f80691c8a117c7c74f1d89ba1c0a722c44b073e0e947228f1d1cde163a78ec0671f0239bc2a68f7d04262084230c4610c813c6e01480190c4618841bf4f1780ca04f20c0c18101553c4e06780cd06520c72788c7c31e1f1c3414a4f0d83aa16c42a14f098a960df2733c2eb1ccd20d62d888349e0b1a6c923838a87ab0f5404c4eff8b6e19ca699c27f1a653bf6399832699d733ac14a48df90ee07bc46f4ecf84263aca762cced1d7b204c14a4e8181a203340348e809d4f18bc74fc0691d1b11bc24e4e81893a11dc27d4e7783c243fa2bcc5d10af139be6ae80d1019a01a427d862f08ee127267bc2f119ed399e26a815d0311398638682969cbb033c05f82789cb313543394e579c264bc2728c21320c9392e03480671c9314bc2bb4e478032009c0f14e4581a202fc22f4d1d8d421d141d18d1c9c8747ac1924e418c1a18440e04e3f850e0ba416f4e3b835a09740fc4e39a3760e7271bc4330739130626091fc9c6b47dc1044e3385d646220a8c4b502a138a612a81fe87b7134c1ed83528f4303a403d417d82fa33823b9c7a10ee5342e1738d0a9c3b019409b4e0f80ce082c01680d88edb1f0c3c5853c82eb1db40ba4e098caa0b9c3394e018b660fba6eac46f1ba318dc3094dcf8cf2471a6e4c5230a7936f62f185e51c31146626d85189b37366c3c7853f0bc217bc31e91f10531366e38887c9053236262f2863c9abf17b429f4d1b8f5a1772689c66f0cda062c0c4804f015d2f562a8805917a9241e2d9809511171cf43aa83f48f4f222c3d348b18b7e14942cc489b85e216e4054824c912b0d741b7803683fb00740fe47f18c3a1fc2442c1ef212d21be29783970aed20ee0e1861d1075213e085829890771a248eb8294906f18ac2929180906b072c2a148338a4218648c04831805a0822416cd590a1120a6229851c900b1d8c24247e985de346a3f3c4e108151ace2d9884e859f1da40c2c7c30c8101be68981a6804722d416489070fce1acc402882d050a032400d802d01120824407802300de1fa443781850652077441482cf021604cc6e482971c1a1c2c41a9299028e0b547008fe6830b0a143148651030a20dc33c88b30116021c017801b0b3e20ec33988310c461884205845306fd061631480cb017a022c04384fd1c46167c41d88310816221441984a5030922161b2845e90df0a14314865110de20cc26e8831107622ca437c7e9011212046e48185094a3744414814702223d9a0c2c8290222028614b87150f9a18ea037c82d0c520bbc4698d5f106e20cc252863b0f861d7404380890316061426a810b1c3e20d2011c0c9005a0824402882d0196031c0118089066a0cb4199886f00de1fa4050884d906220ee2d2883a80df167c0458087011205a41678dbd1b9219cc70684dd106a20c40a385a5109a0fb4037486f900a0324199832d005a082441682850ca221bc3f482cf0216185c34491d7052e20a2437c0870112234c6af8185106e20cc423c10b0d21201644288050c52194430b88470b3e4c7a423c2ed010e006c016881f83c6093a402c629108e03240168209065a0cd41768087011218842db8673103e06141678804903f18a4328886f1b92) (q (ReplayFast.packedGroup 6 0x7548cfc27f052907a60f48658a323461465b4a8b8b462a2a52bc5a70b4a295a5e9cbd30cb146261738287060e0b7a633cc670b6216bc5474c67955e16cc6334a8b8b4e16945454fc7812a3f1a8c2c4a5230304446de517d80a202b28b7c19d168545960e78a50a03b12946decdbd203945562f88488a2a303b4056514d88460f828a4c7130e2a1d8c32c85e909111db62d7876ca02704448098488a28718742354ba99752122a89fc35108560f8289ec141097544ce16e819102c144c632685230b46339a788c27f1e2144be297911b8c66184a33ec6550cf94446978829704fe2d02884c0d5063943fe30b8619165143e601488aca1eb03c403d50f382164bc2878c4a50b520b3a876cded0f3d43ae22585d6853309fc14c50e98c3e19d433950e788f200da870d33f0c7543560aa818aa19f18cc2bd47f38c9a149431387bb0fe543362538c44a19718bc24b50c98ca236fe30e8dbea18f11ec01b4c47894a129c623501d8c761f0c386875d2039430e7888640a17f1da434487c323ae3d467a8863ca14715f429790a2a1731484859c5a91bdd429e5d48488a14718b42b950a1a3ae0a6a84cc1112131427e01b828f213b11ec309509b8222267a84cc19d0e1e36522fbc3270bee18f284ac02103c542160e78d9aa10309c4128507984fe20da839c4b323c21d32830c5bf192141762d09028a0b7112c6285057819e00da76bced70c7d412e8eb8296a093185c30d8b0ca08f17bc16b503fa3ae3652690c05f1a4121260148848a0771f0c31d47f580521fd2455c02911551f7630c87dca05706740b950298896310a811c0ff024d1f7632685a30fb9407624390138be20a5a28ac6510a291f7629187dca01f16a466450078c5218941608ace9fff18fc5674ff98946129457e4fef8c9a2cc21a0cf6306810a9606f82a49a3b039468e4fed902e419a6cdc5a91b3535c60308d7089d3104c274440784ae101a0a2c0e502893ec62d48fb09fd3168c6e44dd58c4637526bac41f1ae935b60798d6c8da303ec36847d784ae1f5a1ebc41707ad1f4603187d08f9f00ec3e74fa3837a3e8a722c2611c8924ae0c9892a9e37064c78d4e7790b639da372c0410dc922c62d088b0886f03bc21b4fe7832a2582340c4d50d0104d602f81348137037404d4fe38ca619540b28033247203546da8191002913060c984c09fb719d46d147a1808e1e826c6c2c91b190cde0c98336916b195445a4fd986960f827ebc0d707c13f5630891cc9f9b020404184b2888721a422188fc9f8f1cf43aa83f29f7f1874328873c8887167c7df8fc708863f327e8c1b704113f3642085b711d93f1e2cf864d0acb18742b24fbf8c9a187403f80831f7745dc11c4fb7850e0ae27d8c1cf0a7d3eb6130820e9f5300c400e81e29f470abc1064f9f836e08327cec5a90a793e5e05c838e9f2b17746b086409f23184415e4f8f80964b127c6c0ed01613e2e0ca84fa9c5306c47144f8580aa049a7c1c5a10b5616a46334f138b5a2a626c0cf131b023f7a7c0c4d709213b5662785bf18a13b2e31a852f0ae51ea6077827882fb05f476a87a91db105f60be8eca8983041c260438581d20e127bfc471098d3df60c98ce09eef184c1a78f678a6e00da7b2c31f063a0b9c8e64e378aba38da722c55f041d24ae2168e44921324247b28925039e24aa7b2c1c7039624f2484c9091236075448545cf8c6615ca2e6c5cd01ae173a7adc26104153d062d7853c8edb189c290876d0c793cee23184849e73042c42d4d599ab2143278dc4c302c13c4e0b8816b1e2939de034849f01a2033444c84fa9cbb19d428e40298052042c70e4e4d864e14343c287368d57180c30882c083e3010403f80f70dca037c35586a724d21a1437881f10251357607b92a49a8717dc3204cff847a1be241fc5a90cb11be600c8cfe8dcf08c40b046e582e2037c04c469d821604da34bc633094114463e486408683397419ac3350681143e34b864088c301a4306860109410f4e175816083d31c5414d40298052138c6ae41d78c7a06068f8829682fb0e941d1915680530e7c70e8f3b03d214447bb80290a3a0e7c7bb8f1b0a2201b40328f650ce604f4067883e805307a479d85110a3a07a41e983a522023cec0f483d30a1e38740f483d3074a11841cf80cd00ce00a400c8027211e40b47a480e320de00fc10981ad1aaa1a6c34e86a10df21b9c37281a3034e0c840c0822d05d2075c0be853b1ff60df40b684031e7906060b48067211e06041798f3d059a42d412a8d429aef16c40ea829b1543204c2a1450f873e3c6c288850f00da0e7c7b286728a1f0e941d1806d073e455c72686730a963d047ad43d39c3a3cec0f4851107a60e7c7be43d380ca04f40f48f3b1c3a39dc287851100da0e7c05f80690052006455090451c7a038c79c8f650ce60f4c1bd8d7702423d3c7b38f1322593d9e0348fcf01c6019c84e825b05424d9443887ef042643bc04a907d047a20aa1e9c0691f9e019c84e8f13225a096c9b2821307a641f27b2c0d1017e3d9279cc06921de033c05f80ba822b084c08a4d7b8c6e35ea550c0bf073e034422d83e91e7638740f48e770a1e14440138f1b1e921004201806d0ce6033403480671ece3824194833302fa437c8458fbd20523ce48348ff70542038c01d821315413d9e03480671cba422c8148f3920d2) (ReplayFast.packedGroup 6 0x31f23b0c761090947d6222848507de1d863aa87609c03193495846af8c521aba63ed1e31c0231f48fa92db19624ad462951f5a51e47d2904c75d10e547d62528e4125622e048c1c4a5246131f68f18e01187a31f2357c6af10e531f663e8cc28297052c91380169c0332245438c95262639049588b76950f2a1c2d985a515312a1e62c85a7150d2c568c18d6a94bb478c7008af5065e4c6c8248a57162e0a1c32a87690f862c0c52e8b189607295c9184a5da3ea364c9048b1494af295c5818a5ca64310fc58383cb16614c6e8f18b0e9c030cbc70091e3192a0bac96d861d195a1e743ba8287239a0504658930b887e31d41e58cd29f6f0c1c7db52fd88ca45c2961c01f006a0dea95cc64f0c9a326a904c4631bc938061978e011c8218749478c7d094a11ac7ffc5e31b2537963108de49c03478c720861d065e316c9478c7f187e322454e8c930f3a11141e58e00830b12a40c24e418c9a4ae263ecc4b193e129c918451b8a361c5414a85eb0bca11aa61ecc3d0b4a169c5444c3d98c216cc5534bdd8bd60a5250fc5330a624baa455c2eb261216d42a8836123a64baa442c64f0c9a31f2197c367065e0bac27091e3110a11dc2658bdd031522162da84e11b820cbc175930923c60dd4684855106c216343198189021622ac2318885253e32b450f861b214d287e61e8b0c910b13842da82eb065e4c246e083751a120d842a8858d0c6622ac2318e41065e0d8444248ab8c42195496192fc910b0dd42da84e11b820bac8f188ab08c34ba48e6432fa6160574685836723c60cbc5998af51ffe2c3a197c5b5261605741ba8461143e342c2a882eb261a4824184932706ce478c197929f195a32549908cb108ca4c6c6c9432f8b6a4c2c0ae837508c2287c685855105d64c349048309264e4aec1978367110a187497c9329094a18ec3e1875d10e6121496e85e908d54ca67208465193d22168f18885264f18cc2bb857507361742442cb77146e22146484fff9ffe1f0c3ae887316354c86656861d171232ec7fc9079197d287e50f83670b1a1184175808906c218cc0ac92fd0c220b7298dc4a318a530f630e8c87205230f26e5cdcb19124c4e2548c3e9e271684789530d83ba0a3416e53079712128c5ad4a1f86ce0d84985830708c2056404491e30b1a18cc97e8463143e2bd458784850ec61f2c7ff8b32943f0d84985808906ce1634319846102b24bf495d832f143e1874231815d09c20bac720929f195a4c4c0c7810b214d390651a8dcb894a129c6254a359b96190250fd2bb26160cc4197830705ea0d8404483670b1a18cc230815925fa15348f188ab25d639040f3930d20ca4c1c50f84a91469287e50f81c714f94c4e0bd87a1027d4c36832930d146b28d40e38a9aa61b19043e0871716ee09fc31482a688c305640aa815d011214cc29891bb08c24baa985c67b25754c2630791cca60f28bc0e38a94a60b189c5964ff9993a11946434af595ea2bf459184a316192bd69828ff909522bd2982caf9094e2c22981cb6d094e2d626e0c087011602f40658dc0a2bb455c828850322b94c0697482dca5fb188496f92912376019c03480cf0ba215ea97cc6290c4e2e4a97bc44908962bca977c6170ed1166e29285bf0b352c5e327864d162d175e22485d688c313ec23042cf8c2e0b3a581c5b316054bb604482e09c031d5c70052eb85d64ba401b815923994ba6146828f006d4b9e0c780e9026d4b8e29981c0a3bf18748ef4cad8c9e19346564c138c9e1934609451b8f9a146a970c7d323b645c2448c44911214b7e3108655051a14cc309529b8b424a6a96ec5a10b5a2a8a94fc5a1253d4b6e96d85a50b4e2a4296dcab90b6631c296cc57d0c914a3e2d0928ea5af16b45354fb78c6e3eda969c121031d4b4613f8a23259b071c14a52c3851e184a95fc19505c14aee31085b51c654ae63278caea56f042c0c452b5894648c2959c1c7233d4ac63149142a463193c91852ad9be6310a953c7691df94a8e8c289bea5430bd48c6529f8b5a2ae294dc5ad15754a5692f8188a523195401b828d1eed4a3e2d585ad151d432e23790caa51718a45ca504b86960f92787d04b0bbe17ac0504d9b8216366a786d17f0f8617bc7874d6983aa16b46b48f0d250f179475e528385ea4792284c19d0a114a0655d85b1199549ae32a926aa4ff09fc5cb527d83aa2f4a93dc6350a6e184a93ac1d5039e2742938c64d0d11412e30b904aa4df185c235526d85ea0b822fbc19d0bed49ae1438dd4a4cf44c40e589eaa4cb0d2c931c05706f9497e0858d94a4b7071c520504ba2861a242f2904aa4a7450c31389baa49f189c63751c18216470476952498c663dda91fc1cb13c548f6143831105b92f4e30e8bd2a477187464691f1153948de30f8655050e18c430952358b4e1da28f2d1e50c7920160e78d328f2320143c849c783aa073c4e341f180c207c26e4d1b51b911a460888690a43b1c5490e4e338caa38ca919c5a70f3948c62328d92a457072c8bf5223a3ae48762f28294a42b05bc1f94179812a05e2903c4a5170547c60ea9130a3db071c51851c9839e274a8e3c7950f81471613f862b0be51ac62a883750d614706409829aa37b070c2a847df88ee1f7a6f2c6371bc9364e30d8d929e233c4431f51af8c660e5c24b51ad8c4e18f2059c0510165469e2529142a347)))) (q (q (ReplayFast.packedGroup 6 0xbac6dd8477087639bc1ee91cd014e4ba2814c1c7148537ce16386469acf19346e440a7823e029c0c64d63a33e204c6b34aa38c9e19345514c6798ce0c92689c1d51d7a359a3dbc7b70bb931f6327864d1941319e68a82969647149431585bf151707bc2ab47738ee616621f7c3cb07dd287e27f83ee92c3073c46ec27f1d8922ae5458c66908f18648984837a36a3b4a31fc49b093a10c427d428f888e0fba0dac2691c69052e0a5828f2635052e1478b25036a0574147814b106e4aec33b8e6f108e15f42c1863e906f06d4175815d09aa37cc34047a58c9a48ca295c62721da22c20dac1b5051e2c6a0dac52b06ce0a3c8f18b0f0a564a3c720828f05d6186c43588670fa6476c9908141036918fe13a85cd16622bfc59684a30b7e440a295c28f164a0a3c8f18b0f051e2c6c29584a3253648c2295caff051f0a3c6c6814b23c60bac591852b09aa05743408e6f108e473430884cb0116237431f452b9c822c8c295861d029622ac41b87a512c24a3c32c8715143e2e04552919f038e28fa50fc52f0c3a390494786590e2a2f545b4919f0386287c2a84bd587961e9a41bc8ab1c822c8c295861d0296478c63e928f0ed21f4c3d6879b065e358c814861d251e1e743ba86590e2a0bac232883718de2e4c97e814126122f5241bc61d0fa61e6c41b827f1a2520de3e9879b106e344e6898b68a053317c65584490bb716fc2ed4c7d915614ac89e836723c61684720861d18fa40a46224c7d8c3a1da43d68c7d08ca48c42518b5d20f2313a63ecc7d153944f6591814b065f18c419748ab915614aa4b0c14b0c5a392c29782eb0b6a13841ba8367108e15446e0815506c24bac98681b712c215d23d2c14b0c5a392c29791e305d60a1c91b8d65227a1b540ac87a4a27b0bac1438d651c9614bc2da83750aa20d84975930d036e0c4499348ab9c821874455928f21d71da43d68c7320b711242ee48ab86ce4a6c72088aa9be7473430884cb1b8710b47ec4d6398b631fc6488d13879622c2591c14b164615f42c1852b0b42193430e87690f5a358c5428d13156d358e326861d0ed21eb463e4d138b7e43aa63ed1690bb2112c76a4b23829609d42c1852b0c3a2c8c94784571156416c6f94b23829609d42c1852b0c3a478c95d8643192631f459185ad1502128c86c4c7d98a2128c6fc4b238b0622ae3b487ad1576416c8b447ab8f2a1eaa295c2eb0a564c2430e814b115630f46328cc1155619343b486590f5a1c545918bd50daa2e2a5eac27f233e0a5c0e1810b0aa219b40c44b238b0645a42238c4a8c7f4c240da863e915714ac30e814b198219342d087690f5a2364423857d0bb216fc65e484789c216d41b383751b8222aa295c15d2572050430e91e30a5630f43ce87751982211c64447a58f4a287e331878c8f4b15f429785510f4a22541cb81b70aed211e63292fd193d14ae0ae92b90c3a052c2958cc10b421da432c879d0f5a1c243ba815d06ea16d40a0808911b22aac64f8a1f087e0fc42df8597197a458c2be91bc87e316b42ec432f858e19220a5c28f16660fc48f182eb02960574197828f09aa3fbc9478847161d2976331833e905b129441648dd85d64afc68980c3029e0b821f8cb25051f0cbc0a5828f19862c6430e928f05d6057426a879d0eae31d4224818b08ee023426583c107e10a3e0a58b23065e0a3c175815d23124a3c26a91e311ba29743268847908e062252ec4a505d605748c484d525162e5413f92b70141237630e8c930c9a1a248eb929516ed0a3e0a5815d065e4a3c59191890a5633043268b8b11b223749588a5d094e0a34147889518952cbe13f92b723bd2c8e197814b0d021884175865509aa19ec339815d257e2c1468980c3063a0b8258cc64d19a52c16175815d0da92c0e21683e095fb19343b4463f97aa1e94265414b82962c6c0a5863f1665125e29784968c7f052c8f18b25161e12948f1832f02962c0c58741b5a39a0a34147889482970cbc31f814b036a32c2566c5cf11af09a41044789872e0efa357c27f23bd06d665686af19a6119430e92db0f3a1dd4175930b02821e2463a918724fe138c0da8b968f1332b496d879d0eea4c2c0a086d4836b20dc0da8cd08d5f478c64a414b865e052c64f86af094a4a3c30e8e410f12178c2354789a51e12947208d928d5f478c63f414b865e1abc0a5928f23051b4616186c6892f0e5c2e741b5872e18cc7ea84968297330461e864f0f122b3430e864f0f3a1dd4232917101021a248eb87d30e2e05a416686d111ae2e2c13f862905560a548ef81b5008a052a566c61d187a1a248eb8a8925a22d823c4c2870c9e187461e879d0eea330423282eb0f12319252ec2eb23991abe8f18a870c9e18743578a9d16ee09fc34491d7052a071c51b46af8d5e478c543864f0c3a0bac1438c9307961e743ba8a5d08c61af48e684e3227929761758789a2e205048e646afa3c6316a295d1e31911052e327878922e214ac07c814a8c7f0cbc63e8a5723c62bd452e86af0c7e2c1457e8b0d16322cbc23283cb23e918fe63e832f23c629743578a5715ea2c5c824863f159a358c5624acd94ae2c5c8248b23159a358c55f4acd88ca47d443983cb0ec6370c5664b2394ae358c560463f98fa0cbc8f18a5d14ae2bd458b9049263a18fc56146af95ea2b1c5918b090d5e2c4263eca5d065e) (q (ReplayFast.packedGroup 6 0x18c433a8df29a3b474400a48c180be2302111cd1d074646fc9b08013000a088a9b3c08124b14d9638792f09753186c5d44d8f8c32363a9b1c11125e1476602b837a988f47649784c3b988e30ec2548c8498e316842d58c70a6bf0cb41705081813e42027f5ce831fca40247f58fa504263cda9aec0890116132a9acc49d2616126a9abca9b25414d5635e93538c221b1a0a7c2eb0112031c064814f25d94d3e07480aea0af032482b534d8c6e12726ddc4d51b7515b62b68612870f0bbc1c3534b832a0c6a5bac6350aed2d565aa8b7488eb11c423a91fc87cb0f9400a53498a6607642a85347851647f26ddcdbb02b600da5adcb5b185d4d0e01b815905c108ae1159342a68b0a1c91f4b398c6e2ce29a0c11902114a0e941886c846f088411b533f89da19fa99ec46f24914cee2768516a67319443268beca66b193c3288bd8a66716cc2d38bfea13b18cc84e532f85ea0c8a996c667031d2ece0458bb285bf065416f53278ca64c9a85ad0b51e7a08bc837532985ee2b3a993ca9b1ba311dc6e853178ce64c5c0c55321867a132221ec03108794b1e7b1818b031e022498d80ff258e015c00a8bb3869600da5d7cbaf1766129c5e14baf894a2eba3edc3eb0fb54c762cb8226a63700d4018865323fa48bc06a9313a4260052981c35707bd2d5698184a916a94c368c38ccea09318748244ce5a47e1b1c203c267041505ee0bd813e81f303e46729345080d4c2e218839ca56b4ad455e4b5b97de0bdc5cb415b89aa11fc0ad8b5b23eb2c0c2654b5b89aa47d426383e102b646ea5aacb5516b212945ad53098b6628aa983c44507e94c1631a8a9b0c254bce4fe8a0d05ee2872975c1c720e54b860e38214975f12a45d752d1838e1d3295fc195093d4ade06180c106354ad6669822117dd4a8631b909c94fb29fc2528a7c88d7185c97c846a95370a249504a8395062aa42518a9a8fe7185c3f952a1851600da94ac26904154a1e222850ca503225493fc63708f60a2c309527d89be11cc01b811d092148de6e59236a4cf1af424f8479073948fe31b82bca4772f343a68b0e8fcf02a43f345158c3a14525bad30716e948de6298c950946330a728d0871ca23aa2919c291069d48ae26d90e8977316ac5dc52278202040c30951f589aa131259fc28104fe2cfa861c281094a430a8f8c09f031547262538b0e9e573cac3d651c18b56310a8ded3050c7946c617b8d32a30716ac45950cda19a31fa185c3090615458e6b48b308c9718646e443d9a356192c1ec91b094b3458c8988a591575458e05391311ece390452c8b3103aa46da881c6330ae92a865508294a1e3030c060831ca1d7029c33c82eb060e4bca7ddc64d19253d9e27686809c03136c72e4d138c5a19d42c086448dcb19d4414445188aa114406c414b89be1242053c6e5029632dc0a586e51996478c05386e502963804689861716562acc28d81c7149138062d38ab29a2712946464ceb84fe3d9a41bcd1706451b963728cc119d620dc55586e58dca1844689859189be1642689cd13014e38042528c929c031b9468980a71c020a1c55d81d51e222e52700cb311a27478c67580a70dca0a1c68984a5153a168c326927d16ed344e67580a70dca0a1c13e8d131c0229b2689c5a31a2533ae53086e5050e2b3c053862919d627aa700c5a31c013d9e47484909d7b12945874d598c9a4b82676d2870a7d2ae629a8f668dcb2ae46608ced15721b9241bc5a30c9a20da372c5a30c9a186455586890f0e1b92676cab9164933ae29185a324551396272853e97ab3af47694ab9a3c62ae2590c6890f0e475c14a85ef0a7d2ae60538617157239048788617153a324c8f88b0e95730bac59040a7814e052c55c8ccc964305748e64ab9814e2af40538cd3014e2ae458c8b33106f075441b4ab98b62168c55c4a598c32359a4e5c6192319173e30785ce8a23476c6b544e58f1e1442053c0a709ca052c65b40a79b1a029c27289cb18362a9c59082eb257207542d8861917a633b45c349cb89ca2f5452c85230b46193430c89ca97ab139442381d5247d272e39e878f13952cbe13f8cea93973ec44e544e59b1a1392474c10b23bd1b160ea86c4909f05040c447a590263ec236ac5810f191b168e48a6089cb052c0538e4109ca1b144558c6b165618743b487ad156611248b446c58296139405386c50c3222ac72086d515262f5455d46d58c3222ac72090eb0c323904455873d0f1e1b54372c1d51da51b5630c8e4117aa2c1a362c0a722062a92281c4491ab11396427814b09c244c41f480a71c82309465291e305d60b346658ab31656323430e87a50eea13946b581410daa2cbc5c844e58c3a1da439987a50eea1d8c23288ed11d2139428185c3064e067c2809343090e493494686c50dca10fc2cb8fba8a071da43998dd90a060c9a89ed1c10e0533b614392a105b9213e30c814b2262029c720884f15762984291873d0f1e3ec44e9484fa3c6186431784e12262390488186590fa61cf4384871523b61e3c89e916303aa08ec8cf8ced011a213c0a08d6b09c620dc6678b95050e0b1c15e86490ac6127a41bc619106d213e17591cd031a09f442751638c32499c598513d961e48ec6495103a2062c6a898c5a12501440e30c91f1195d43b622587b6814f057426a80a70c5e11dc2659079a27e1272053c4d502ba) (ReplayFast.packedGroup 6 0x154c19081631a6a24bc2eac1df0a9a17548484d35841e082c15a91f6925f037c738480d86e2116a000c07f000200ec3788e97082e3a622a3c67909ae147407986230a2e109c22d83e9013200142a383350279151e95286d287a3010c04c83e91aa2010c04b8d3b045e070c04690b5074a42c2159c7fd0fda12ac7528e85064213f403780df03521b84946924d0cf2135c42d851d0a2e109c246939b0c46197433784011e360cec0ca82b3059a0c1c184845b125e203469a8d5b0a8e03fc0b084b107a234ea69acfc11cea0e947de480d8802015c406492f80ae153c69a480d811a091c73d837d0a9620344974e7b811a091c1b185ba9ce700bc1be42b389ae19e428b866f0c461474213865d1e360cec19f848d05652036046880d21690ace20084270566116a406ce9b074a41f2159c0c3032a0c7c159849c8ffb216c24685908fdb3a9433c84d710b6147428b8427091a023431180690692470c8c984f509da1fb44698eaf0dcd1fb6311880d00da3a941a4867909ae216c28e8517084e470c246919300ae037c037832109fa06a4370928d007602641f4837d0a5e184c13e9227012e13b4034810b2736023409e93ad0ffa39cc3f680369ce706ec85a47fd8c4601b41a484272386464c1f4837d0a5e184c13e85b300d20c840d486e30e7610e424084ad0c2e1fb4948933518851fb62d987fd0fda193c8ef480d80de39cc469880c9ce7135c33c885b0a2e147475284ed09ea464c1a48427238601a419084fd00de037c0d486e1251a1b8c934848d2736188c757811b011a1b9c1a48427238601a402b80df006e39ec1a4806900ae00dc21391c30da606ec739813d275a34ea73dd2a5000a03ec04b93a9037639f41178e7a9d5f015c07f929123f912ae06f832109fa01bc0d486e325524eac752873b27361204757853b1db218e42c784aa9db301bc752885b27363b62757c0df064213f403781a90dc64aa49d58ea50e76216c9cd8eaf1db304f409082c9130d3abe085813d058604844a48937130618a433c84d709fa188c240863d09561f0c2a5870d1c124bc44af4ea5864213f403780df03521b8c39d92a90cf2135c28e939b09020e7c1db93ab095712ac76c4e8589ae19e428b8f750a3939fe0dd84048bab037c8728fc30baa3ff2738cfaf20ce3f842ea90589a77010c75280968dcf0bbc0c5406f80de216a1ebc4b102c101be037939b02d205b49d486e7073e4e9433c84d70c46123428b8427032a3a147388e0906120c1c2a380ff1d5d0f4606f81a7011a1b841e8839f1a7639fc2a590ef074a453c86883d722bd39fe02b837d0b7600d420282468a8f0e7c200842700ae39fc7d383492386464c1be8e350a96151c2e885749ce34e6c0378e711e130ca409e4e7189ae19e428b81691efa188c9d286e701be4e6c0b693a900de015c19084fd0ce6100473881a70dc649a47844fa79fee0e947fd4f0988020654213839f025e0a7418f80c308b539c61cf8e7106923c247d34e8586563c6a037d39b027a19e426b851710b619e431184d7274a1b9c1cf939b02d205b49d48427275a0cec1738f7d02d219e431184d7274a1b9c1cf939b02da4ea421393ad0676015c24682ed0cde00a419084fd275e3a141b193b320164ed421e855100de4ede2979192a76b19bc9d493b10a6615440dd91c31fed402e06f939b02d205b437393a50c46135c33c839f2752109c9d693af1d0a4ecc2a693b520164df47f553b58cf20cec17382ed274a037c19084fd276a1b8c0d353b5887213f4240873b09da4cd4256928f0c2e310a9d9cffb074a39fa037c0f500dd4ec617380370586008a742c057073e0df41a482c91fee163c74253af8cf2188c26b93a50dce0e7c9cd816902da4ea421393ad06e20b242c78ffc9f4347dc7f54e85a02a0e94742406f81be01bc738ce711f4a0e947d053ad86663c6a9d4cfe30d9d3c6e33984011aa11b9e42d816927360c8427e8481275203fc26b86790a2e3c6c0c986e6a75305b406f93a9034e1b8c39d84aa871b0d0c20b838ca75700ec03853a981be3a0c01d8849034d4e9e06080d508b53f662118fd8a74b19e49d1c4d70a394e7600e939ca7430a1416a539f8326057a785c08301023c2a9cec03306f948ce01a80332465487e90f8128a73719e426b9399a4021472696c0e71a594e56297857d0aa10ece07983b300f534962658dc3098d0aae155939500be3492786c2e7098e132c216830b05c133b678685e119d93c36786863ca72f19d43c65395a54a0aaa9c9c42d07bd4e46308860509354e3e1878162a71b11ec24e53898586058a9c3c0591765336e1fd8cdaa3bb477425c53858aaa4452513c5a10b56289a9c0c5b904e94dfe8fb820ca6fb158c1a35379882e0d0c1c54e779cee1cca7bfc4d11efd0be617c8322a6ef1a8403847a78b561e9a9bac2f7109539de38e884a915b04446ca484b85020b52424d2ab00e106069ba863311e64ddc3198849005222b431b83651cee042c1b5884b04fe06048d6484b90e21db443b484990b221241b2836b10961db442a537791b24dd43128065026e042c46284a50c761f0c3ae848aa6eb18bc4814d619ac218f29b8c4d1098936966d2863aa6db0a1417b82a6a6d70ba416e46e589b21b929b4c67519c535b61d88d6ca67f133c99f53498b6e4d2287fc61d21fd4c6e32a931a9be7))) (q (ReplayFast.packedGroup 6 0x64476e8d4f00c246fc9b040619df2066477681951dee064477080e3076e501477784191dbe02040148ee500c2502415144198842106477d94031de1502601494079a8e3b92a02c1991dda064476f80811dc2038c0ca8ef71dba00a4772841d1a8e49620ccc1991db9500e1a88e36833300a477282a1025e00a477282a104b6034c36481ed1dd206640f0540187ee116a9ffc2a11dd94fe60c893f91db94ff69f58eeca7f7158c10553f99a9e4a92014c0291df2030411940299dba03040698ee904f23bac774832d00523b82374c6e904154fde9008e628b931b2c3a3838e80533be473180e31dda034c02e85c9053a3f441078ee31dce158c2af8eef1df6107c72292a900520e9477a45c99df2398c0718eed01a6341468085c91df6097c9fb8eef0ac6082c77393d901063bdc2108d20a7ef097c20f8d2127eb020c7734d3f853a0822693c25f1dd23bec07984291cb502ee2a98d3e802303bc13080bb1dd5003602f82a1001649e494e92af002207fa005c00b001a349a15fc25304c2098c7728eed03620a8415f81fea34b3bec0618415083e108420d8ef31dde3bdc778839723a213b48d246e98abe3be20fcc1af04aa084c0fc40738dd201ca914d22926e54fce03280ef01b13916041825724f1351e12a8ee68dfb0d3c6a3420387423bd20dec1b705d2093c2dc866d037a0b8c1238203040a00d40188067031e058437e8ef301e645341a9806e8dfb0ba40db824f0b6e16e41168ee70aa60b340d584111c8a3bec12c86fd073e3462722c1b7048e08147228ef8a6470cb477546fda6464f9c37e53f18ac63be29f7c0e500e54fb620f838ea7d70ac47754fd987ee3f629f4c4c323a14f9e93b838ea7cb0b3499153e3875a38da68ac3231a2a4b329f0c4910b2233829efc1c716554f766148beb05ee2e4a9edcb91184a0bdc5f353d9892612548fb53d7981a307c2528c2ea7ab2af455584a515394f2617493c89e073ebc1178f02a7a7302c4bd811115dd1f8e32891de8d8f2a6c363422b80fa09642cb841b0fc608aa9e8c62106894ece04193b29b6f03746db53cf80ae049a9e6cd7f049d4f2e6a488c10027004c1c55077a0ee425c1098ec0a7930b8c0c882dc897f064c25f9238a78f13ec99080d8a78b04140af53c396ee2f3417b8c0ca78327644e38a14a77f05b415253bd81de419a8aac11122aa477a6acc5a51ab14eee0ce91f2a23711bc88d535f85da0224161935f0045360608891de879336041e447738c2e4a9a25bc3cb0b4a1dcc25b53218ca6032c063808b01124c829dcc3af026d4ed604386630cce093a9d9c2572539462e2dc918aa76316b48c653af812a0fd29d6c279105d4ea6328939b833a4a9a9abc2871ac94d3e0449337850e0b8a998c70d233d068e0b681a28d530224354530381121f4617482e08d530b9c17041518fa21aa40a846b18b6a1ac2964ccd501fa102a955c11b027510ee019847d08764e7c262524d85d24c028c4c24f22a703ac056510f8c9a168493742838506043414b51038c2e37c2858ccfb2162394a7bad331013538f61d18f751c7942c61d18e3ca14b0e5424e45759cb615d20d9c1ad03660a520fdc1ad042607ea83ec411071d41ae4da81cf124521d63148874a0cf013403d4921839e248282fc5ef052906a603892ab035141660e787b8a077038c038500b8c42187c2c74ffd8f421cb41264ff782ba46227fac1cf0a8716a42a187930e2a2f748dc4f7580b23dd27b9c3bf1ee60f56201840881c303849bc83eb07a93e9e2908dee9ef713d428b4d678b46359a7bac6210c4633627b9c0ed01d20efa78dc63505813c26140822105ad3b6688190cf072e163a545c62b15153abe84b8fcb0542443a752d31525c13a663ca870a9d2f0bdc1914e8585ee19448c64e7d9efa131244bc8972075346600f8d189cf7015c3814ced839e33b2738c5b71ee5358632786889ab716dc2a84d51888e177269dd357006d0b7e0c982de9a6b11dc9814b2f9d6a2506848821320e124be336866f031524a601a802d004e007c1759300906311bc9a6480d8c46194c2688672900719b4338824c8fdb011c9a746e1a6260d2c00a46df88de1af2342c05710b510d621a92c88bab020c0408ff48a8f18ac0f7936c8a5b459c17b87308957186c3b4446d8cea19121e8d0a5227215548a943c99dea3dbc0b68f7a878f291c4f481d513a10b260e381cb16510ace6b085dc8127024c56481c714d1024e0e781cb14a501be41880d8805300fc038400180de037c9cd832109fa06a437186e124d24a3475282b30a8e065c15984d70c46373c33c80df273601bc19084fd03521b8c93486e1251a3a1475284ab0fda147428b84270dbe0f442a380290186094c04982c90002025a164c08d216a3a541d29068812720340ef402989ae0acc31186790ce6373c06f939b00de216c19084fd03521b8c93486e1251a3a1475284ab0fda1ff428e8517084e1b7c7048f7d07a2151c24684cb1e1224bc01493370ba900a606f802907d20f1a014c0df0792058c01480570642046c16182c908da0df49d8853b0356024a236c0df006a082473843c9813a025c494892d00760f2c74c4093a0d6024c1e3c09900763a52049d27700fe024c1e3899f12ca08841e483c50722417a1e3c64f07960f1c40189bd12ae250429686850c2e18a42368b2e925f) (q (ReplayFast.packedGroup 6 0x3b747798d2101e60984014840d0efe396c0058efa82633eb40798ef3022b3bac004c29d05623b740048eec80c7018c77440d384d2157c70740b786924f8a031cef90852341468080f304ca0edc22d80111dd603cc0f083350b7209da008c45b09b2117a006ce63001a3ba40c180691dde105c77880b70172019c7728eeb019e02fc2068d051a020a8408a8ee304ee33fc120834123320fe422e400d801600a477482650261002e001802d003600bc0458ef11df2105c777855d076238e2001c0290056009401980031dde054476f800b081a107c20e841708223bec77b8ef11de6130c1ef892b08a20994774400b801a4fd40058ef7057e080a006c0111dca000c7778edd0dd2018c1358efb0aaa00340cc8eec80c7035c0088ee500163bdc0018eef1dba03d420c8ef31dd2018c13281291df63b9c364855501a509ae0088ee51dba1ba407a826b1dda3b9c15086a2802300441308ee880230f3c0018eef1dba03d401880111cc60e8c6818553071e1d148df8209053a04a2008c0310412004477443cf80163bdc15f8ef300163bdc0a88edf1dba1ba407a8d49010a3bc4261918e857f0094015802901b6106406c84271de5002e018800b1dca0afc1338d3f00163b9415f82671dba1ba407a83cf27ea4a721e7c031079d0afe0058ee500620afc3b58ee904c20f3e1e7855304151dae77680f51dba0afc094926900be1daa15fc00b1dca0a7400184e302a23b7c08380310d2e0832005cedd00160a843f08eec80173ba40018eef057e3bec2aa88fb1dba1ba407a83cf00164a723f0cee900063bbc15f8efb0aaa23ec014829d0fc23baa47dcedd01ea098c7738eed054248b20c1c1831dd90afe7748edd0dd203d41328d4f27ea3522101cedd0dd203d46a441519dd2054477d8edd0102000c77786e9004a00ac01482651a9e080c06c80f31de6104492c420382a23bec76e808100063bbc02f86e9081a10bc21486bb1de23bcc3a3834304060e2a0a8cee902a2000c77788fb1dca155476e82bf1dcd05460018eef11f63b942aa8edd01ea009401580291dea35d406d8419079e03647798ee90542109c2118eed1dd63bdc778832d19f205426bacee91dba23ec7728d751dd60a847768ef500521f828d2d21b1de135d60018d751ddd3bd60018eef083e23ec77285551dba020437480f5053a4a741e7c0031dde3b7407a8025005600a406d841901b23bcc21384231dee0f3c77848fb806223ec7ad8ee891f73be447d8ee904e6398c71bc0e31dc123ee77c855f11f6000c7778efb1aeb107c76e808101ea1ba494e48fb9aea3ba2003c4251de5000e76e800700063b9477582a11dda0a7401481991dd21f86196831c8333098c7744003a7e2000a031cedd004a00ac0148198800700cc031839d00060eac77941999a8a03cc7768e5b05423b92001c0330332398c20c8003082a3bec209d3e31df106660198063075e0e72001c03300c60e741cf8edd0dd203d49528d49237e000c9bb40639dba1ba407a840d085610947788ef3010a10646a440079dba1ba407a8007081a10ac2128ef11de6021420c929c800f3ba40038ef3006623ec1ce8025005600a43f080f305fa018c8d24007806623ec1ce85530dd210642098ef71dea0664731920b074e3ba436491bf1c6e1a3c3508ee500e2001c0ff4413883200cc47d839d0aa611ec76e86e901ea34146808413253a02040058edf1dca04142b84e37806200a43f082611c6d482e76e80f502511f8676e805f0dd203d4019920b04c23b9477380830fc249e420c8ef3259e0ec477c52cf873a154c916c129245a38a2905cedd0dd203d40198025005600a46828d0101b24fcc06d8e6302524a748df808100061a8476f8071020a041c1cf87d91df138de3bf8efb0ade082a6bac261006234fa0c1c1831dd5353e012802b0052036c20c80d908523bca2b8c5690ae2184a681c03104151ba6a03825300620824a0386e91df6097c9fe46e9a80e094c01886e88adb159c2b648fb875a3be2460cef5003e4df477d80c5072a230403d8e6291830e9c76a47bf8b0e3be23bfc415083e106c7798eef1de2022c17e476b9c8a3b9a004c00924520a8e20c806180c201c2004c05f0832000c0048005007e04a477186cb24d235fc3a385530f7e3bbc2b78efb0177105412f927880c7099496740138746106420f806304b2020c15186bb237e1d1c05d876b0aaa3b947d6829d1dba004c094476b8106096420f8063083223ea05dc06308321aec3a380ba8eb3154c1c745cb8b2e172a274cee7035612be12c931c889f23041c5419986924c2c0cc93f11dc906662188edd09264c2c2a980650052341468092011de6066420c8ef90ab615743ec8efb04ba4d9c0068edf1dda013404482db00f64c149054199a4023bcc20a8efb1c6e3be2069c68f1c5101861d38ef480533bd40148ee500c23bcc0cc84131dee06547768edd05423b840c98d4f08321414069921e8333018477981991dda06440ca8edd1a9e3bdc77a92a50d961dfc27441998332113c76e40d38182034c19082791dd1113e0148ee500c23bcc20c842184b6003220cc0e71dc106662a981991dde03541a38ef883333b7477a8ee100c23bcc1d0841100523b9468180e70a0a066436587470eb21dac6ba844f095e16ac881419980523b9409793f927fd01869fb81991dda) (ReplayFast.packedGroup 6 0x8d43138cab0a5e188431285730482189c6558397188a0e6c1cc88d10c522e044668625094e31fc02c826b08de2a6c70b8570854708d43148b810c4e32ac2978a3f0c4a090415085730aa232bc8e885b7154a071c83190830b2e41fa150c5630afe20c486642358c522e043138cab0a5e18942ef86170af60e5c6228b1b0482129c63f823506e2475c4498c5e800f001c64f426b855e081490886e125421bf2003cb1b0c4e32ac3148b810b7a28fc120800718fe216c085826b210a3292135c52f06e20dac11a8c5f188a1c4422385ab1bad001e4688627195623342f286250bc2129c6228397093a17ec304861108f609ac379826f194a15fc724800703ce4b84552426f8b5233b2135c8d1119a1e2c3868fb1259a329455280078afe39242db80071d41090651f8627195618a45c085e30bc219043e1878b0e1a1d747d88ca50a5e08d42428c7e846b216c935810b25e22f62117c5df059d08a61e982dc84072aa42248a908023004479f41fb850e4d1a0fcc67905de0ce20dec5b31f8d060e11a86b9052905462d0859a828b46cc9594115839e2902069c64f00c7186c58a40618b721f9a014c60f0c020ae2011c3fd2095004e177833a802342dc1179070801b1994996400987f62fa4010914c80070024a0380090172000c05e81511cc600a40068eed1a4e3ba477981150021003600480b900450026009800d1dde002420a840f1df63bc41a88412801b3b740a88411083e10747798efb001a3bda011d3eb1dba000c06d80c302a2398c1078ee91df203cc2b18ef304463bba009cedd0006036c0a88e6300ba3ba40798ef327ea1bc434d8013000a3522009c00301b605440308e6280230544731932b1dc600fc00180f31de6036c02e8ee71c8a4aa4151400b81860822004c0031de603cc7744007836e1bf2001c1511cc63ba477c800300123bcc0038ee504c2158c005400780123bcc774800300d200a40088007082a103c77d8ef104ca022c06c400780223b9c12a808302a2398c77580091de61064774800300d2001c02e802924f24abc714829d00263bec132812d01b2008c19686a880273ba40038ee704aa0024779841902a2398c02e808324f24abc7148011000601a401480131de2022c06c82631dda0a8476e40139dd2001c773825500123bcc20c81511cc6017404186bb0e5e172a008cee7036209540a88e6300123bcc20c8ee90006017406b840d085610cc7788efb01064bd49a8818280133ba40148ef9000610940098ee500123b9c0d883b108be00440318efb1ada001c13c82752702098c1168eed01a61bac37792850ef612bc3eb8ef11dbe3bec8e893e909621f5477b40d384ea05447318d0503f238a4771829d047a3bac87482ca802709842b18e0e80133be40018425076200440698d6c80073be4001800900260edc22d801101a71004101401383f63be4004800300263bc41db9400802705447318e37010a00240318efb04ba3bbc20f81511cc6017413a822d1dce4bd42cb81b1194d00267738eef000e3bcc0de80131dca002476e40139dde001c0a88e631de6004c77880031df200a40698efb04b205120dec0131de23bbc77981bd03f71a6477241bd800e054473182550289004e7778ef30822054473183a30832001c02e80131dce09e41318eed27ce3912009c0030052022c72d8ee51dde001c76e8ee7001310440a88e6308320174775832d1dda0a8472292af1c51000e77780d7000609e4206800702a2398c0098ee51dc2038c0fd8ef300123bec21781bd1de249dc0428d7126463bb20fdc1511cc63b84071840d00ba018c2118d471df63bc40429272837b05447318063085e46947794013a5ca19c43368ef9279a157c77d800900263bca098d32b049d004e338866d076e0ffc22b84d706f21534127400982a2004c73140039dde035c0fd8277081a035c0a88e6300ba000c014822d045219bc13c82411dce3b8c04181af04263b94775832d1dc2063c77680e30012095c97a8fad0e9e4d440de87d7026108a606b827904073414680826a83f7001c77781511cc6341468082031de609bc114812d085e3bc490d87470d4a07ec01f8ee3048209aa137ceef02a2398c1018ef31df6004e0098ee684d70cd47754203800e103406b806308463bec13b8ef1045a080c7728ee70b2e1ef2101c34302a2398c1c887410e8a4a148df8203053a4dcc76e420389d21d3a0fdc3a327dd001e77c81fb025a3bec0038ee50aaa3bbc2a9834701ae09e20fdc0071dca154c77c81fb045209dc77d80d70aaa0d1c77741fb9df207ec10183ad1ddd080e0038ee50aa6080a0fdc0071dca09bc2a981fb1dde080e2aa85cd1df507ee2a980071dca080c779802919aa07ec13584331df509ae778840f010a106419081511cc6017412e93231dda4bd40f6830303de16fc52741fb80d207ec06c42038aa63be401480631df61554777842505fa0ec40fdc02f0739001e2a982611afe3eb40038ef303c209dc176824f0b6e0b143df40078aa63b9c01485cd1df6098470780071dde05440098e62800f09840a88e630016001a039c1fb007e01ca0ccd1f70415060e13b822d095d05460c18ef8801f10441d08151001e4f2a0c1c2731dd105461d0844e8263057c76f400b801610cc77c88c127f5002e09880291c1d00267758ee904ae020c071829d0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12664b884a312e910ae31784770e061e347748ef507f61bc42158397068d10ee30e86510d461e3421d87f10fa61c5c4be906b1246256c2be84878a8e26ea21dc2810c3a19446c0865923be1ce44498ef927860c921cec6670f1a0bb417482f1011e0e721edc60f0f490e762cd86710cce0e742be843b09323bfc27183db15e22c942438afb163a43b2243c61915be4ea44a243db8c3a4ce41ed84870a15126623b84988a1732dc66585cb1899121e24389bf12de41ac1408bd4890f4ce4243850b1982290464481cf2279142e30e819d0a161bac2258a2087b728743758c24873b19c42cd83db087618bc23b839d0939121e30e81110f3a477c3b185f10502121c5db84a317c119fe0888dbe8b370f6c31786670daa166c3c6408f8cce19fc3518f0b09da0bc477985ab011e3f4463a4ee58b423162771c28b1129023e1788ef31e1613b404783671dc534f64df8cc1230a324a2cdc477068e1272047cf0b09ee13b417482f10cfe18dc77984770ce24d743338ee50d4612740478db906a234f430783e10b363b8a69eccd50cce1a8c23b86611bca3b8a047c4f90c6e19ac33093c502be3744047801d261614bc69e501b8c6e41e27e8cf85160d3f1e7738b2a9f73168c6394f91964a46046444f8598ca26348c28c5a963b2c7449e819d15d515c633586610ae20b02771c5a90b423b8a785c67f08ee1af277ccc89033a265a77bc1111359319e6238172928f25bc5e6918517dd19fe77985ab05e20ba4176867f128e3be433386711dfe319a4b5c5a112d62cc24a3c5a1174d19fe176867f128d126624c84c4928f1684616467f85d20bc47798671128e2d143378ef705ee19fc2768c678b42319a3dcc5a1137d19fe23b867f098a05043dc849b2352127c0e183510856470c781c3ad0aa12d162d08b30928f2b3c17682e905e216ac7798ef71e06199c7858b351676251c0ce9185168a2cde66f8b371ef7128c726c44b1c993c2e17682e905e216ac7798f0316ee2d444ad8111033a4d92781cb690ce2199c5c58eff887608c4276851308a612624b5c96b02222f2277dc40f2539319e5988cc1137e2fb45ca8c9304fe067408882f718cd3be662d898d160e2efc5b4811104fe0bdc14b870b0e1a4a643999375064a05040ce933f18c93bce7798ef78b5216846654ef188ee1c0c778883107f635fc66a4ef58c5e1272779c4770ce20bc4174836b06c60dc438183fb16061262778c47726ba1c0c99d8edd1ddf060474f4eed8812091a24cc47709313bae302849c9dd30dac23b862f0e061e341b183fb0afa1264985849c855b0ab418b4ee7991a46444da4ee583023a02771c9b1166232cc664918519153b8656d8bc517b625a48c28be49dbf04140b24edd8236048c01b400f81ce003a743c623223510ee1ee843a846f169c11b415b8062056a73ec2ef2101375e32a8dd694b314ec52c4e638cf22c52671c67919c5392627e80069c8b021c9224cdb81ba4eaa211c42319b538e6161938e8d0f13443434e3780fe3c2a719d1ff01fe19847f1865f1ec602240199313031e098c9c543d581da0f52714c6232679385e17593429c1f0bb4127451b8c3a146a704c61b2291056e00e815a9baf19849634d638b46358a6e8c6531ba120a626c88289aff0a2493d48039006077a6bac46f23c64dc40b0405580aa47ba0d1c0df034535c6106820b053a094c94e433180a60d2c1fe837c86570cac19886729adb180c7c84125824a047455c4d4f84ce083a6a3c34924a934fe30b873d0ed21e3c3e1863d0bc214f244bc4a5112d1b0632984d50d8134d605385b91c65349e1058d7f0a661542682c62d2146392475082691fa1175e2d585d69a0714bc724937b0ae533c610281c083f319e426d82ef19e207e2349c6930c79340626d851c909f042c4274cff894e21ca67cc5b90cf9329e2d686889643188477f4b1589ae145a554c5810e952a86088848a82e704440b94a918a3a480409b48fb9962051c4e048cd99a216fc66948c18c661272449cc0d022225f23f3c5a912ed1f8604a917704751f5630f862f1a6a184a3dfc08325791ef623884ed04620d2c24c47b7887a3e123d2c2bb057a099c0cc45038b56140a3bfc5211e811a7e30d869e8de311bc381805706fa1ba61a4849c8d771aec37486f10efd0a9e8f582a68eff2a142c18ab28de3363413a89d30de229823bdc44923811dae0ce87b68e5f310c3b485051df91bc629d81cf0dde077c6cc46ef839e46e2375c1cf0d511ba627e93d48d77128c54e46a98c3a2c82352cc0b0d470b1c6d142238822088a34cc2811541172e326905c8b3718841ba93268b2b3c0c7dc45418cf23822274c18b009e06220c6c05500a206320d8c1b10b2a1f5a0a8c22102a1113e34485e70a79040e08190e6886713cc18a8425093d10a630e841d889610662d48c4288270e4c31b846f0c460db41d783ad15360ef4955923f23ee00da1ffc5af0b4a332a1fdce7d1b710fe607f816087a7013c8a843cf809e02b215cc1cf05720a6a1c8d0171d0e084c80d43418c3a4632181d0af2106084c76d42fd8aa20ebc47842c58bce45fa11ac2f10311001e00385e50bc2327c11a8ca516360afe51f81cf0f4a0a5215cc8130a810a8e23c839909390a8633386711ef5090602a804b027508d658d82350c522e043138cab05460a8412042a38546) (q (ReplayFast.packedGroup 6 0x2bc2572c3491061283e42d810b08de18bc9cb8ef5075a0d2424d930b0afa11ac13e8a0f052e2bc2507cc2d0e221e3c7f48c24928f15f4474cc070dde283a069c0d3105b19c433385168fc7051c0888c668f034d2444a40d389c601bc04782f105d20bb433386ff0f021a8c4be8bab182e30346178147094e2fe42298c030b56034a3c0c08f05d2138c17882ed0f011aae0a384650d551e065a8897d17562bc460b8c0d112611940a384b9207e1dc237fc6710cce1472355d1dd27411a9659a88ad15a11a8631c82ca80df19c4333806f0a391a463528aef182a4f4c0af42ad8c6e019c03480cf093a0c6c355424381922a6c156423d95be25bc0888bcc84572b3c4ad811116ed06c602c854d19d1026e60b8af1181a224c0af406f85d2023c17882a1247206c4801822b05d2023c17882a12472090c71b81b11fe603cc11e82ed045a01bc14e8fa51e2a3f9402181af09fa3f7c2199325054a037c804812f0792095c36181331a424a149468e831fd6089c04d8e5b078a022c808406f85d2023c17882a1247206c411582431e2a08f47f2804301e613f417686710cce08b418b85171fbe13cc15280df079204cc7f5806704c201ba115c2e9011e0bc415092391ff606c633386710a2e06c41158f4504560bc43338691027908ae0d882f104560f54790422b89ea06c411582e905da08b407186ff1e0e092c36191bf250a1a8479e823d1e6a3c9c0d78d550fae3cb47a5826106351bfe17883d4845706c411591bf04961e02115c1b10dfe08aa3c0cf0704863f0237fc6ff021606c427a82f10cce04dc3c0869105d20bb41168f3d1e6a1f5c9928f4a8f031e0479e823d1e6a06bc7934781821604dc17886670d230e1441487a0845708ac099800304863e1a115ce6904863aca0d8c1b109fa0bc43388667045a08ac348816d03460a943718041007649a41258f61026639e23bfc77f12f91a467d5824b0d8646fc94686a1152204cc748809b19b60fa41cf867fa3aa4f3a156c63724861b1a0d8c08f05e20ba4176822d231e199c58a885b1efa1a1427e81b10266400c27e868510b6199c58a918f036204cc1ea8f4510b604cc27e822b9f92092c93486e3034640da0d8c3d508de19ac330813d0d2206c433f41f781ba34420d8c11b08de01a424a9193069206c40fb924908d64144868914f1eae457c0b680df045506c609e811b055a1e0476e91f703611e060168291055e06c63c08f071e963cd40d88f2c8f031e0473c8fab00764efa3c0c24b24d21b8c0d1903d204a06c480f4691827a0f547be811b08de3f7c78a80df0d2212548c9834900d21e0415687e3005a0a4480a82af1e923faa3f1c11b0cd6198476e80551f411e06330846b20291a46237867f9dea20c4165446b88de3a1c2ad88c08837106c94e439d88de46520afce571c3d023e333867126760ba4047846b02be2c944748be082bf0bb40af87e315e1057e33882ed05d20bc423b808f073a057c31b846b0cfe1a443c087e382be18dc17682e905e219c4047839d0c4a11ac33f88e9168e09fc381810b03ad1e069948ade8d23185c18b8781128a1a4457847818fc62eac3c08b508fc7185c18b869112de256c3c0c65119d51a460ce8d8722dd19fe4e08cc3166630bc5f78b97033a18745ea4509a3be141e085870288d70bb417482f1011e0e740af86250c6618dc2358b25135a2f846448b3f0ca23602235cae5209211ac328894715bd11ae235897d15e21a44606446b88d625148d3899688d706742358b43094a4f0a0afc39d05da0ba4178808f08ee19c40af84c709c6141c572904908ee1424592894515e22b7c587819d0ca220b2284c509135a2f8433f8c888a13251c32887e30ed21e043e18691181a142491b83e7235a32423f1c96f132e19442528fff234d141e17682e905e2023c1ce867102be36e457d87030216141c3f18af121922eaa3f1c2f105d21f8c4a290c912dd1f8e30b82e90fc62c9456f8acf033a2f5632882f716851f8e1748bd517c22cfc3f14bd585da06743b982cb1b052bee5998bef11d30a0432888e91131141e23b8671069619ac33086671de20d9480d4173a3ee21b20afc2f105d22bb47be839d02be2b7c5f08899128d057e57d861705d20bc457684f902be03d42618f7d09c605041ce82ed011e19443e9929917aa2bc428a884b04ae22a460f897d0c2e1e7436d87690f02226460693d7112605cc9588f610a0e3e4c0cd8efa97ab023c57d861705d20bc432887690f022bb47be84e317aa2c944a28509094a22645874bd58ca2023c17482f115f6185c3e992990282212c17a828115da13e49e28f7d08ee127444c8bd5135a1dfc4cb84a50ae2494a5eac2f11b023be43b94afb85e20ba45768f7d02820e74176808f1382330c5998c2f17de067430e86510f3a1b6c44c817319292bb623b849a95cb27045998bef192a19fe328867e95c7185c6e98ade92e30bdc9d0477f85ee256a1cec39d087718bc215c47709da126a1cec2e905e20e7404782ed08762b7c17682e905e2023c1ce843b0cce19c42158bcd087625bc2cdc59b022217ac70482968b371874285c79d0ec6455221dc6670ce210ac21d89450ca2142c587861b27522c92285cae315d22b9430d873d0f1e142c5708cdf0daa2bac3bf8aec8a1712ac3c0861b088a128c5d4850d02e2222a21dc42b0875) (ReplayFast.packedGroup 6 0x11bc254870317320d941b5835b17362e8c76e85af0eda33ac5d28d7f16690a9617482f1054a25ba3adc32721c21ccc2f28e60854b06740b2806f064e1ccc39a870d0f8a3d420b2c2e915be0a94031808f05e201bc17486710cde08b43b9876f16222c2423281470ca218e430b84890eb61d943b191db0dba1e7421f84b902ee0f041f684e3011a2c0420588bd10a605947b78af5094e36dc1dc8e6c917b4f3c429c47b23291dbe1528063011e1dcc588814710a60bb457488d90ce219ac330846f0e06046c09188bd0ede1f0c5058c1511962b1a505c85311b22ae48d68b1e8edf1c743b793a105aa2b1c2f88dfb0d7922f642988d905ea0bdc0b98ac68ee7023c58d82ed00de0a943b9819d15f505ce091846f0c6e20c460a83490c1e05cc76e4773a3e61b6c39b832715e10a96178894480df121c031806f054a3af459242a5890e018c03782f1054a3e4449d42a585da01bc578806f05e20a944a244878ce2141a142c01b1ce501be08586710e0601bc17882ed112501be142810b0c2e018c3388703090e04440378773117a4ea24cbc5a916dd22f6243810b0ce21c0c088806f117a16a451848bd811e042c14286710e06121c088806f117a16a463c48bd80c60bc445e81cf1f8d22f63a687150f9a22f42f1863c917b1d3438591db028e41cc25e85931a791dce32886ff99021bbc517406f890e0444031867102161bfc381828500de185c3b98dd30f86265c45e8b6c932f0a143b984870c2e4ea23b9c4870222018c338810b0dfe1c0c142806f0ee6070c3a687150e1a1f34399899711f622f603188d9117a1cc48d68c82932f04445b688fb833a0c9a3b9c66f0dfe1dcc445c57f1d411dce243811102161bfc338870300c616ac3b987350f8a18f4313836718ad1dce19385ab033a0d9c62a47318afe1cc2243c10b00c60bc433884870e0626b425289968e6319ac33093490a5e4a02243c2f1011e268c08582f10ce21c0c24389968dff023c17886ff0e62044424389a28e6319c4085870305e2265c37f82a500c60bc477b80630ce2042c3818c888dff18e4031867102161c0c91b46ab9cee0c92156c5a1059d0a1608586710e060ba456f82e905e20a1404782ad02222594243c46514690ab617482f10ce20bb4069828505d20bc44b1806317860a960ce8d43064d0a1633882ed05d20bc4069808f00c6042c381828517862f044b1819d0c9e1dcc17482f100c60a1408586710e060a942d48bc4854b0ba4178810b0ce21c0c0318285175e0ba41b38bb8850b12944b3811115b108ae2928a8a81a7042c4ae8ad102221c0c5ce406f85da18e414e810b059604e2031c08f05e20ba4116806f01a6121c031822b050a199c33893350216216c82486ff0d560bdc15688a3132e044c28e84fd0872114c4c685ab16860a9444542ad8216216c35582f7055a1f0c46546ab85ee19c4333894516362c3c35584e30a2d1bfe085885b1666325408889c0850b018c069822b05ee0a14243808f05e21bfc59982970e164a6447d93a08dff018c069822b011e0bc4157862905ee18f43e1871d274225140a38b1a855f18a4157422b80c60ba4243822b17de18a47b48ade8ae313cc28b423d88ca369a115c2e905e2042c42d823c80c7018c17482f1011e2d1c33386710455121e031808f05e20ba43388667090e2d1c115c22b0ae2145a115c10b10b608aa2b8c4e3159e0a044ad8b81028e1944978870b23b64a6425d84b323be164c5ca448781a6023c178857105ee121c4a28b1b028e1cc49d04487850a121c4918a3f028e4dd438f91d7052e4d8c085885b146d121e17b93970dfe34cc191906b0e6a15f438c84868dff0bdc69782ad850a1c3438e82972742042c0a3885b055915c69cb806f011e0ba4333933515be18742b88cdf0afa2edc5f58a0d03de1bfc2d08bec8dff196462186f7074e08622b8cbe70c3a28340e7919f23ae2cfc344431b8b4212aa157c28503ad0a86043824680c719c4333806310622f543338063162a13cc418834910b6046c31b8e9f0d0a11bc17482a10d460bb43358661072e35fc01b80bd0192174418d85710c1e1bfc22d83711db20abc4b4d201027920b618d935480c7018c0858a90855b31fc0888b1a80c7023c17886670d460ab403784fd105a138c4b4806318fe32c40038b1b1b164d8a031c651028e282c9788b33161e129c03185ab15fe20a45834a0b8e161c548ed87cd0972178c232863d192925a632889c1128a228c14091df1052257e2d5898c9147265c2538988855b199c35182ac907f257c66f86ef12d10ab617488a3011e0bc417482ed0ce219ac330866705424cd428e82ad19d2282c56e861d1522042c5d58be5039e0a6c38a883e952319c43338a9099d319c43338a910ce20ba4330866b05e2199c28e82ed05420ab45d58a0d15be2f9c59f8cec97572eac31b93cf08f649fc9db849c97571a1408d868b18292cfe2d48be6941f04e409e8049024d034e33082ed05d2034c57d8b3f18ce199c33882f1011e283c42d810b175630bc14b870b23b625f460b81470a2e138c25c85e303ad319e13e827f0502375459a4c159baa2b9454d4c03800e075a59fcb3f01a6180433386711d1a2f568c9851c96a34c2c4784b3f81a6147c57d82ed05d2023c42d852f266a042c59f8ba318420a042d091de967f18748594afb85da))) (q (ReplayFast.packedGroup 6 0x118c1e082d50de2126c8cb840a8337042c088870311d1057e20c841d02ca05cc3278063011e0bc417482ed0ce219ac33086670b26057c08581110e06251c3c6415f82be1e342be8a131832073c2d4869882bf051c0af92f10e161c4c94c86db109647cc17a819b181a368c3c6857d0c6611bc3818ef508d604cc73f85631dbe3faa2c9c17302ca10640a3841d00c6164c259c4b3188e40aa259c6670f1a051c327857d0c3a199c35192f10e16475c94c897109662e0a2c9c17302ca10640a3841d00c619c4333810b02221c0c2c986a30f1a2db42be8a2f05ee416464045938ce2042c381841d02ca04440b98419028e1874333819d0b2615f435193a90852265a2c9c6670f19106620e816502e6018c17482ed0cce164c20c87310c9e1e342be871a8e63193c3c686d50afa06747268a010dde2ed220ccba10c9e1b545cc844b0c3a172c20c8ba28b2710740b9864f0c660ba417686670c8a15f42c98ba30dde27fa2c9c6670c6619142be841d02e6193c03182e90b261c6e50286ef17b5164e33386330c8a15f420e817305d2193c30e8b3f0e5d10760b281730c9e18cc03182e905da199c20e8ad915a2164c322857d15b618642d4872e8b272b440ce86d51c9a2b4a20ec17302ca051c33386d500c60bb420e8af915c2067421486a3157d10760b9816500c60bb4333841d0b262bac2e5c57d0f19164e17682f100c605943338173028e107431986450afa2c7421486a315911076327841d164a18642d493a8883b186420e8ae8896716a4344442985ee1c6c4b84173811e0ba4176866702e62e7c5738a110ca21e342be86ef182105ce333816500c6023c174867102e61b54351878d0afa10a45e78b791472325c17b8804885306742148bd116f642649b2850718f110a630e819d0b524ea48768bb082e7199c56b8b110ca21a8c3c68ac50afa0bdc58985a90c3245ba0b2c2ed011e0bc40b289731272001c4d082e912ca199c48b86a30f1a253c2be82f7100a266a0b2c00700c60bc4333816502e61a8c4d541738cce0ba4178800702ca05cc32784290daa25b440488070e6226cc2d489210fe110a633382f1000e05940b9861d0852261c2e589bc8853199c351816487db19c433586610ee505ce351894282cb199c17682e905e2018c003816502e6259c49d895113560bdc3c6857d123220144d241738cce0bb417482f1000e05943278173128624cc498878d05ee15f449e85a9139505ce178800702e6256417880070cce0bb4174816512da0bdc30e864f231a0a962d089bc82e7199c178864f0daa1e342be817305490abe3778952854b244c214891a82e7187417881731306172c4d841738c9e1bba0b2c64f126a25ec3c6857d014324443f386eb12ed01be418876d0dbd001e0508165054a0a04328806f00c6023c978870b23b64a640b982af03ae178c003814723be12cc25e859319810abe97887150f9a45aa0b9c06305e226b40b2806f054a4bc438a87cd22d602860b282a505021944037808f05e219c433586610eb60284157817307da1fd41b587f9a3be1fde1b28f828feb11bc3fa87f710a625221f6d2f10e261b6c14086512776477c622836b0b5232920b9c16500de0a9405092f10e261b6c3ad808f07da4eec0b943ed80de05943ad82f1203a0a94140865123be0abc97887150f9a1fec3fc897f129a16a44c78731235a26420b9d01d18fd02863ad8165054a0a04328806f05da1ffc8ef901d02e6028416ac5a9180d05ce2d48bf28143059403782a525e21c2c94c8063011e0bb417882810ca2477c338866b0cc21c0c1b28eef014222341f68977182222940a382d505ea05ca1f6c5af0b462ffa050d2f10e261b6c38591db050219448ef82f105da18a405085a912ee30445fe814723e605dc28083ed097522365a785af1695214e41886df0ede0d246bf930a820304e4507803108f604041f38ce48fff0bb43ad8165054a0a04328806f23be1ffc1b583710b562fc23ffd01d18191d6e3ad806311b20594152806f011e4bc438a87cd10a61ffc0a38c4111920abc5bc8731235a32623ffc16500de0a9497887150f9a1d6c03188d905e226043ff82af12a21cc48d689a690a7018c178888d10a626b2446c16500de0a94140808f1805214e0b2806f054a4bc438582810e261b6c8ed875b0ca2018c8ef817718960dac42983ed087e3222429c16500c60bc41b583671f091d6e0318cb70b520594152806f21910a963ad816505d2018c152808f179e193c037885317b6221c2d583711775221e30b90be90a716a469f475b82ca0ba403182a5011e2f3c32782f112ce01bc5e18dbd175e142c2d485ab17b60d9c5dd450b8c2e142a152c2e902ca01bc15288530eb612944438b3b111318a47b4488790a60bc417482a500de05943ad84a512c6221c5e386270bed221e17482a500de0594178806310a61d6c252888d111e2ebc31c8731140609bc770475b85e20ba46de8963033a1d6a429c2a505d2059403782ed203a2e723b6c34926150a9604782e902ca01bc17686710cd619841528b9f0c9e1db44298ed71669214e04782e900de0594330866b0ce20bb41528b9f0c9e1db47878889110e214c5d286270142319c381811b02461a2c5d185a3174d214e330866b0ce20bb417482a51112221c3b9c46f1afe1dbe381883106923b723b6c889110e) (q (ReplayFast.packedGroup 6 0xebc900839f017202d48a0809d045a3e3a05ac38f0e8a46fc097409d816a43147a79139201a095c1f5816d225a1ab404e45118822003c94e80fb202913fe27f90ee8a1304cc7e54501875e06dc0328f9f22da0f9a27fd0fd001e440225bc1332071126644a81e2890f121c1a2c04b0689121e1d78eca88d7415482285552041057e0f080d702bd118629285bf096d10a632790b880a301440f1441d8ca22fba172c5830f8d08a611482e487db10bc94a83e308fe15b2192c0c101aa117a157c77f12dd0aa6422863a854f188c6a642a585ce0b7211ecb512351089e25384a514fd07d60fa904f09fe4572005c00b00f5066e520819b196d07d6280915c83e718bc2c341d18d8a27ac0cdc1cb03a10596230831682bf03cc22f414d93ea27ec25289f281a74c5410d40a189823df425f84908137064c21691ff0066484a047c1cf0d31018e2d587d2800f0bc41748671045a001c0af816501360284069896d137219441408063132a1424381810b25e21c2c38b9299047a256431582f712e2459c154936d049607cc0fa86c3250a1684113406381420ba4178800701a625b43288063011e059430e809b135605344d0872f246105ce8c383cb143d053605082f1000e034c152414786ce1632069c063000e023c050809b02ca057c17480d317be19c40a68c87028e042c0b94147993a051c140865108d608f45c4414d993a051c08893630e261b6c0cd40d3800e023c050809b02ca0ba40ce80d3054e1c3c0a642a782ca026c0698111083905369b18bd681a7034c0a682e90142001c5f7414d8ce2057c050809b033a001c04781650ca20a040a68ca9147a08f45bf862b03de0bdc153423d80de1c0c1b5810b0ff105360b2809b028e067400380a10c3a057c21493a9172e01bc1b587f681a7001c64a80a1813605940af82e90cd6198433384190142034c0a6823d055e2f32153c2a706490abe33382ed05d2057c0b2809b0cc219ac20c80a101a6053411e86a3033a051c9e186aa847b06743f1811108ca369c088819d1b2a0a6c35189ed039e2cdc888414d81a6193c04d82f10cce198433582e902be10640b286a3047a05341f6890d1292337c157414d829a24521f6c27f0c9e11941f68487096620fa243c98519be1bbc4d743ed9226247466f862b07da246a11ec6670d46026c17886610cd60ba40af8419047a243c48a890d05ee121c697423d8cce1a8c04d82f10cc219ac174815f083208f4243873312b60c8c17b896e890f0284251920901a508f64c88963096625320a6c97f19be1bbc4c740d38136023c178866705d2057c0698965133a245c35184b3129d034e05086670cc219ac174815f0832026c04780d3178231ec516819d0cce1a8c2438b6a81a7028404d819d011e199c174816502221a8c9b2909916790286047806305e2199c330866b05d2057c20c809b02ca028464c8bcf1472266463b93630e161c5c2a386a316f1028633386610cd610645f086670142269c351895105ee053448c40a18cce051c0508c830d462db49ba871f145e1c642a3409b82ca057c0038063011e0bc417482ed0cd61984333809b1742303c4ba8c1d08323014050d363022208f204dc09b011e0bb460b409b85da001c050815f184e193c0b2861d013642e4611409b85da001c0af809b0142302c613864f02ca18741b58bf70896034c6ec85bf1855034e2d58371180102860af809b05da199c330866b05d21064606409b88ca193c03182ed05e205940af82e90cce026c25180d30d22144424c8cdf01411a465d28b990d46337c59a8ba304fe18ac1f64511828e1f8c9b185010a221c2a069c00705da30ba04dc2ed05e2023c11682e9000e1204338866701361a8c3488a768137034c240809a81a7257406986a50973384c70f416585da059457843ed8b5220ca0b2c6670cc219ac17482f102be059420c8063011e0bb41f684b8883310643c643ed8cce0fb435189d513c627844eb819d028e10a21f6c6670d460fb42c9c64f0ca22b5a20cc6a30c5e11bc77a841924661bfa1f6c71b07da1ccc1938323033a0bdc56343ed8e3a164c1f68b11158e051c4b843ed833a0c9c39a87190e62337c1f68e4d09462c3a398cac90a8e2c9a1f6caf7028e0fb238dcad915aa06741938733095616a456d8cdf1ef62b4a37fc3ad2615164e30c85a91ba512e617482f11266057c49f81650cce242c351893109670bdc0a6c14d0a8d121e17b8e430a8d0fb649b819d07d91066317846f09350fb65698ae108522afa0bbc6191acd05960038b3282bf001c0af8b3305da001c0af8c2f000e057c1748bef000e023c0af8cb102ca023c031800702be05dc20c83ed188e4eea1f6c8d911aa32740a3846b07da2e22235cd9523c225c220cc17700c6001c047815f02ca0ba420c8bdf17ae2f2c20ec19d1dfa11943ae848888334bc438986db0336051c658419ba056330a0bbc00702be05940888487192905ce3818c8682bf05943198063011e0bb433886670cde05cc327841d0832057c322857d02ee066c08581110e061bfc33882ed00c605940b9841d0832199c0af866f011e05dc0cd810b0e06044431986450afa18749d482d58b5232320cdc147096505de31986450afa051c140864f0daa066c978870b0e26476c36d91f302ee023416a8a130dde306216ac64f0a02477c6b584b90976) (ReplayFast.packedGroup 6 0x38600280e0868b00141a246fd800a1dba02ac00500a91be60028edc848700141214165800a0592372c0050f010496002812483f300140fc4413800a104a081c00502051b1e0028ab88d8b001492446c3800a1bf2358c0050d8d1ab6002924c8d570014982468b800a1a2a352c005278d1a86002909e8d23001498045db800a3c322eac0051b75173e0028e168b9300147144595800a2eca2bcc005264d0c2e002830a8aef001493e4451800a11422b6c005153515a600292e88acf00149484547800a1ac229ec0051eed144600288948a1300146a240d9800a036201bc005006d11ce002847283cb07943cb4501a74e146227fc0cf059d12de6c985e324dd123624685e10bc61e447a044998b7202a41274487889230e220fc4a5059d07c631388b2834f2a149668afe819f193462840bf85d63962034c58d0aa1019e1f581f080cb07bc6e3405b81e6396a002c05b1b1a0012013c5df0bd23692002c005104900963088eea800b001487c40198b4a38b2002c06900b600141618f16800b107c43f80050fde006443b887f108638740e78d9a8033016c26d82ef0cf23d8c06780bf0032009c31086730b6e16d413b882b015e21ec1c380cd0f6621e42bf8010800b107c002806510fe016c17681690cf23d8c0128019108620a470e8871024e16ac31184d719da19cc2db887680cb121c78b4005819e02fc033806504ee1be4728806700ca033c05f82770df200640b480ab083e13f41cf83910932016c19080651ed61654071921f034e0014424449980b60b0c41544878586016a23fc6290565107e70e810b1206232c3e1870d1b2a219a17dc5bf07e106061758f5c80b7016c31b8f1700b60b1c48182fb030223ca066c6270199060645391ad0f9a1ce402d806706460bd40c082c085f743e402d863505f615fc72542fb91d6209478b805b05f60b1c453841f10be073c191873308fb1e2c386905f1f61107e41285a919da219a17dc05b00ce0bd478d81818c2211fa02dc05b21f103362d085bf0d25016e06688c506d6391c02d80cd019e02fc13c818100ce0194597836b1029060602d8f170b060b2a02dc05b09320d9478b86a11106016c0328f17019a126409b810b0596060417d80cf017e09e423e841e85f7033c05f827900ce215440c88df04fe0bec6d891de88fb016c4418f170596060417d847d0fd620044b087e488fb229c0ce88d90cea135c28e843908fa14f47a685e7103a1bac42c447d8f16346a20fc06700ca0e444108ea710290bee2d485ab116d06062c0847c81a30bc42db922a80d306040348e81093d033625b805b890e01a447881691106229c7b180d1019e033405f8019004e18bc7378279093a13f468986750c2223cc66f831d0ba61b940f187d5104a01a4033806500b60e440f7908b1d3a4224849908d083e038c17d80851a1912de240849980ca009400c8127026d12362d78896890f0b2c78b447f80d24d3223ec0d1019e01a4033862d0af110be2d085da8823186485c440f8c4e18a44fc43ed919a44da0dac60f0c0a182c3088577036a173a1efc44b08922eb21e7ce09052e17ac2f890a6820f041c0c4438f96461eac2ec43458c42195496f909e82df188c913848d00a905b629981b70aa105ae0b5816f02da3de20b5c00302d63c7a135d0530a0a456204ec37f06f616d4750400b80ca012c0db93d1013a01ec00580bd018603146bc8635068a15a41a48a9b04d6087c3d786c6868b0274025807b036e002c05e93d100ca094a094c129025d08a60fd822923f90ad6477884711fd094e31b849d11e21824308821f967234ea104c24d0cc6147205cc47f017103861f38479218d02e623e8036808301040b880e0813b0eec04e40b588221054207913a813b027405a8fc2813b02749958261017103a61618138816b02741d79201073e06dc05a80e9265608247cf8269208a154c10f82531aba3e2210fcf9922b63574094c41f0b9103a604e83af24020e7c02593d1036e019414e80e91f32450472a813503c61b2c1ae83670e8e4de48a5808b17663b8c1f68ecb1fae082a074c29d075e0e7c0db804b00ca03a47ad820b0192035c0f1835d06ce22541f080f521de04a4365874726f243da074c39f0aa6087c07482538d961d1c83e40e9890e159c14e809d00964f440db80650efa078c09a8d3701d23dc210fc0b5075e4112074c35d011222540839304816b48041d780e9013a094c05a80b9843e04e205ac39f24020ebc05c80e904a635e42438553053a039c04e804b00ca0d141ae8367027248447c480f7026a1b2c3a382b5016a10bc32983de856b41f4862912d2272103c9d94253a4020ebc129826109fd03a60db932b0412094c27f40b9a40202e499590fc817348041cf83af228202747cc8d5d0d961d1c9bc914b1caa012c03280b5836e2ecc14593d103c604e42a48367056a184c23f904a813b480404e81332241027604e80ff01ea12dc2848501053a0ebc1cf81b7009604a493486e3016a451480685051a5a068c0b48f4f01d20f3c1b381e2816b03d414e81290d961d1c07380ff036e10443ac85d51ae1027603281b7270e1424280829d075e48041cf804b093203246bc8553013a45048a584170169027604e807d011204cc2848501053a12dc1d780e70a22445204ec0c91af2154c063808701121424280829d096e)))) (q (q (ReplayFast.packedGroup 6 0x1b0431e89a1017e1f2c3c2863906d624dc711864f019e4ae462e899f033a12a494348eb817e26847c186ff8c5218f43e1870d1662365408586ff11d323a471146ff8c5218f43e1878b0f8a2264711844f18f91b0636080bf134225e43148b3104fe075c085811110b63022360c9a1183618e436080bf12f22ffc3148b310c7a09fc8c281d70f923024085874906d62fd4254844507520b2c035813e8bdb17b424446c193422ffc61089a10b5e02fc4bc8629166209fc0eb88b3021604446098899181102fe4d086290c7a1f0c38680bf0dfe2cc205fc9a118e616ac05f8e231c823d9c99c40bf93422804314863d0f9a1ce431c91e311d61b046308c591d2e37345de80bf18b91b062d58a0311d618e471186c1257123ae8f189a1140218a431e87c30e1a26ac4758c5918c218a431e87cd0e72373474b8a0491d72684314863d0f861e2c3e288eb196616bc22748eb9402268450186290c7a1f0c38689ab23c623ac2d786290c7a1f3439c8e9717c6399c6e6897e9407478c3148a03094a28267dd88b294072684314863d0f861c344d58b310c52280a502c97f1cce2ef2501d1432672399c7204a01934230b24ffc4490b5617724fdc087049d27e60e1887493e70d943de48d78afe235a004c23109da002418a49e1a27e1a5a4efd28f1c4524de2db8007126d275e2d092ee8d8316dc00386210d8102fe2db8621017d272e3d0827304a10a3609082e91aca0a3437c49c785d20a324dec64d24690a3614691cd27920fe24dcc47123ea3dfa4d7c85b1357497c59849a582ee2e424d0c64d130b1684711480193422614959880093433a5c504499d948a4acc55748eb91d6322a4cdcc8b146626660e7919e932f185c4cac5a115f9264630b8688930f14bc74349858c524792477c57f11dd02fe33d80be895712ac4ef42ad8c9a0ab24c1c64d1c4501862ca80608397271c9e081cb14a925ee04a897a93032a9c9438a8e927f468c49f497f993632842468c5c92f7111c1fa49778b4e1694532423d8a5e08f205fc655017d1236252848c92eb0bb48f842c58bbe0b124b9c39f1c79088e07182228a8f0d842a344978afe125a437c57f10dd25be33c8d0092cf13d418a415b8066056a4b2c65f1bad011e330865f008e01240c749638c3a374a4aec64d1bb9113e30c844e8d43195435045dba6ba176a4acc62f0de1254e2be8d04929b098469342c58cae0b12039c21300e5251e23a93e0928718748e247f18ca21fc2113c22715051ab698186ac8d234bb4348493f9d2e2f8a49ec5a90b422e32400c2f714dd0fee2239168844f29f411384a91529009e167802711090f861fd83e101aa3384400493b873215ea49cd339059d24de33d880c926b136c1c380ff0dcd041e336865d0c26489c08341578182055a46bc86f11ae125a499c6630cce0922490c9030c660e5c68183149233065467949178cf2147248ac6791051244e1e587a692232b1c2528ac29207125c437826925a923fe9518cc091e72e0c5b78ac9230a254a477c397269214bc566886e8f671ecc24848eb8b5e3162474c64d114e3eec7f788ad137d06d62fe81b491bf19443268a0891b3119471048d58c9a3eec2528cc091a732442528cbc91932e142528b70918b252c2d28956917b2e2c2528b76916f22dc53485a314d522de2d385b117190c2e173830a914f19345ca486f8c6621ba452c3fb1131225e44b8a7b0b4a2a0244bc5a70b6630ca153c5b9054d2256297863308de1a141b183448e3703ac18f871a911f13d458a488d8df21c0a25bc88d096d000e0888002911b17a424241bd879606f22bbc3630aed220e9d889c290ff19443268a6e90f70bc459048798b563b9240ec47b10391fbe1b187ee90ef18846e885330ba921c62d685ab15191e0e26d86790f05219e2db8dce8fbf08c489f87de90bf16842d68ab490b316842d58c6c90ab1934667483388e620ca19cc3390a2e142428e48539d4219b4331851d0a2e0eac68148498a92087a423c64d149d211610582610491210e98489d286530ca469147ef8a5e0ddc3f7483f840e1742419c6f91f0120ae3288bcc861f0c3c15b4825823204da410cc3d094a2a1a40ec63726b114c62b68dd4857718dc23787f882db183c30082bd02da0aea11ec531047920662b68037043e11ec7f1810882db05b42034815a1e62f9a403c4cf0ce5201617792d290033dfc21683fa82af0bbc26a815709d202bc37347ff827204f402490f487f711c426883fa8ff7014c0c747f98c46184c32f84908fef188c32984710c251fd673d80368fdf188c23986aa8fd70ffc635431386220c4c06c47e7800e093a3f2c4dd0fca12441af86f88fcb0dcc23945358a6e14d23f1d067026d14d630685350df21242028c24900a209323f0c68506f91f7e27687de8fab16cc3f047b386b61be23d5c28b05791e062d58d608eff0b0c0fc4773840a2dd23b7c64d19951d6e1cb88308eb311e43624487890e30c2185c30b0d211cc626c851c8e5f0bc438fc0a909c2062a38ecc4d15fe16a46768a208e3719e4009470f8e1e314a38cc679067d1c3e0678c4d16ba16a471141f991a607e467144bd8c3237ba0bac17509790876061821c8e1747f437346ff9b2a12660858cf687870bc424c416f87860922058c0eb01610016002816e84a7001412940b9800a02e210fc005043d) (q (ReplayFast.packedGroup 6 0x103e94780bf274a398c213845b018603c407984390c7216341078b2f081e0aca4eed28f1c822a4454a497b95fe111c5834225844a1472485c9dd1386276c4bd890a9537388c5bb4a959c462da2548ce411c462d7422386171c461cf43aa895b275e29b2547ce2316c129ee58084a915e528be2d585ad145e29ea546cf7503ed2a1e1bb85848d4318cc3504a83910a129c06742018bbe37b20b7c20102dd0fee54e8c5b07f630fa540ca4514d929f633c88069393168496b45b18b5e16c44e44a25939a16cc51241bf837e1a2c064820a8ab7156c4784a77810e02f40648df494eb00b4017853894df3e3428e4a6b98d2328c1e58cc88e8716b43494191a39a06443a14a65a79205820c3c1bb030d004e7d6801291930b3c46488b283cb0f2c0f24a538b5a16a44e641e5916207945914a459196471c59149b3996a26cc0ce8c22947b16b46f8445188a246aa51ac5a1201d28c61e9851c8207040c24d48c98c4e18a44644a2f89522a22516c6191f4d064616e81912399287e2d685a9156128661db851c942702fc2e68b5b07d9284606b910894171cf46c9878f1abd28165f08c1f05ee2e2a501d061192516168c4824887db16141f6484d9c462e42359c6b3109928061c984a0913b20f4110889c92ef318c4bb49e18b5616a463449b98cea191a403c653100d26c689a8ec9074644aa4d7c61919cd26ae2df8cc6934b4be431e4049809246824cec3490fc124de49b8b52836b0e640da499b8b9a0c0a4ccc34923851d6684e8759006d2606019837e92ff112c2238a2292ef30d42248c48927f412c00a924b241e45f249bc44916b1248626b8dce86771d3c6ab833a9223423c767906e91e7095412e825b2181000681780011e7d0896079822491d73b0489083a3222923a651483cb1479231606b9296916f1bcc10d442b8c6e10aa44bc65309aa2c82298c68b0a6120066278ab707f631ba37fc47113720d2c26546c79a821b1c35544998c4e234a0dec5ab16c905362d688b2817f02fc5ca80bf0c9a16840de878b029a1bfc24c857f12411e2e1678b77094e2d723c2c4ed046211dc4f044998b42193497c88b288ab129c8c041bd817e0534326885b021616844438ace82f302ac22a851c82e73ce4443414d829a05e40b980bf0c720ab41b38b54829b05e405f864d0c7206f43c289110b461bac0a641bd82f205cc05f864d0c2e19043e187690b4622dc56488f316de12646de417982e60dc437f41738dfe193405f8173055a1e2c2d280bf0c2e1cf434a863916aa22cc31388c9092e16f42ec4173817e1bfc8f1864d100225dc45982cf0bc6225c0bc810b11320dac0b98b5309522d820b9c64d0c2e05cc4a88a67037a2de20bcc6170f3a1b6c4438ac7158224c40bc8a52900302fc37f91e3100223a44628b6109520dac5a948c59132193430b85a50f3a22cc46287570bc60dac0b9895116f20f2c90a8d5882e7193430b85a50f3a1d5c254817316ad23a6326810b0b42231645988870c4e2b1c56584a911de2afa44bcb4d09520dac5a44801817e478c32682cf0c82169446287cd16962d843e5c73911f51e2e5af84a516c105e60ce81788f0b481c5b746ff817e26922fbc8bd059d02fe4d08b3110ea02fc0e3862904fe075c37f85f7123e044451945f793422cc413f862903ae042c42d85f6817f2684598827f0c5202fc0eb810b0dfe17dc496811111d51bfe4d08b31017e18a437f863d0f861f343868739100218a413f81d70216399c720929b1c451bfe53a86290c7a1f0c38686fe8bef17dc4d080bf166218a431e87c30e1a1f3439c880114ea1bfe9598a188bef268405f86ff166218a431e87c30ea61c34053878b0f961e144748897256616cc49b8371123e22b42fb8c84926f30f42fb898a912f2a9c4969185033a2a641b8836b112e12a44c048e9934202fc59886290c7a09fc0eb810b0f861c340538e2311d24acc49b893f134202fc59886290c7a1f0c386827f03ae042c71188e92566247a49fc8ad146524de31489a10c7a1f0c3868b31017e09fc0eb810b014e388c47492b30c9e28ec4d08b3104fe18a40eb810b113123a6553892d1546461444c8a988f1729d460d8979230a30241b88bff266602541b5930717e91bfe314878b0c7a1f0c38680bf13422cc413f81d702161bfc4748937136222b442d8c8a926f09fc31481d7021618f43e1870d1ad224b445688eb90b62a62474c8e90c5218f43e1870d14b2267237fc9a1017e1e2c59888e904fe18a40eb810b0c7a1f0c38686ff014e23ac4d888ad1e3a322a475cd69154e24b48c28f1d153123a6314863d0f861c343e6873910011bfe4d080bf16621e2c45588e9014e1bfa474c8ab0c5218f43e687390f861c3449f887f1c451e2e4d088e91841113e31e87c30f8a1e2c22748e9934202fc8b18a748d83021c6f540bf8d8202fc4d08629166209fc474837103ae4c3c4df48e993422cc413f80bf0d8218a431e81d70f861c3447588e90222266a474c9b10c5218f43e1870d11d22cc2475c629166209fc0eb810b1e3923a64cc891e8d83268405f86c10c5218f43e1870d166224dc2d586290c7a1f0c38688e88d831b04314863d0f861c344d089ae8d83268405f88eb13161b0463048eb8b5623aa360c6290bee1b02475c0bf0c5218f43e1870d11d623a249bc98b115a3162475c8eb0c52) (ReplayFast.packedGroup 6 0x21c2b6816d044a261a0b6c6210b1a0ef419a816c83f716dc127413b86c60ddc310865302b6383423889270d561c2a075c34d027600a407680eb0011047626f880481d7121c08e80eb1af904769ad9383014e188408e87e908ea07ec7198de50c6e1e9208ec4df05de0cb4373818f023a08a2243cd9706c60ddc2b68876827703b41a680290cf2137c1778621277a04ec2db8dcf112e412c112c015065a052209dc34d0cf200a426f822501d900a6076876100520024138906702764ce408582cf10f236f45a240298c720d34004829d01da1d84138906723aa12bc1778655050e0c1c0148de508c619043e1875d090a21e47ca8487088e316a014c5b7258621142c68d5b058600a2257c5b7045a0bbc310867909b61e0c53e86ad0dda25940118701002a1c1c7af81af245e0bfc36787290da612bc97d877c90a70b0c0244807a44e4f3a024c139009204f21a6c0ed0ec216dc176834c8fdf14bc0cb87530fdd1eee053893881db03b43b0478b8ffe4e923b0c0091a161ba23a9c28919e112863ac80370c220e64250470b8b1a356a37fc46f0c6e18fa374d28f12711ab631085510c0e19ca33fd04b002903b62db80ec82db05b42a8463b89b624d438545f785861c620c8c2870322184a2e7c67f02770b0c09d454b858604f21a6c2710812093a0abc34d0dd102e693f8510816316dc17784df0c42195405c40098162478c00481bd02ae229c2fb4157816202fc31084db02ae152c2db8dcf1cfa412c43e454ba51e0024453878b1166189497c84ff8afe214a0abc0b1017e0bbc33c889702ae188453e87610b3e194c00488a70a9613fc1c380571166189497c923310a60272195c36f06ba173a05cc36306ee09241958690801302e400486290c2e18f43e18a270ed2193c3268a3a8bb7168443f40098c7602c405f80090bb64ce405c8629144e22ca2edc5b709aa39f4178815d0d5a13a437f837b069a176a31dc0b10012029c05c8629251e237c45940098162188426d80090b6e02fc6e78e7d19c625bc30384271a72356a2bbc3770aed11fe31d863c8013002423f471b9c821a2231dce410f8a264227fcd7d01861c6a05cc753017218a4497863b017202c405f88070b6e18848258e7d10fa1e0c31c84ff111648da27fc0b1017e201c2db862109fe02e48258e7d0c5218f443e87830c76129495c87c30eba09fc30b893108ca1eec244851f0216356c11981369263326c5228c98925f21e444288b28c7702e405880bf100e16dc310904b1cfa18a443e87830b6e18ec43c892f1116316c15982ad090d24be50186928c7718ec3e1875d10e6317c720918290fb181c00a8d5b0466052497f81968173201c05886290c2e18f43e2887d017e02e499c86891217168448549278b6e1a2c0528e0e921716ac639487f8b562ef205cc4d50b6e39f41788897276a057435692c309d202e42ed487d8162135432985b70c42373c05f4807900e11fe23f933513bd201e27f862910fa002431c84ff08fe4f54947887f2561002605884ff0c5218f43e1870d017e36540858009070d11fe05880a7017e25bc21c928f08fd1d8605384db05de057449784e917d225ba356c4d5264205741b7835d0d021ab42b4819506123d923a9d1e3016114ae2538afe816302c43a9880716ee229c0de852b0a162b3a295c8a7037a185c4ab89311296243429589270d1222cc0e392228a5702fc31082ed0b6e29f44a7846507961d8429589548ec316dc4458949094e1d8414748078ea606f405886390c2e201c5b68b7316be11243268dd911920b3c2de849716a906f62d081bc900f201c3a9890b158e3fbc20f490b82224614443864d170d201e3a98957129625442d084a508923e523a9c0b10c2e18a431e87c50ea621e47dd86888ea718a431e87c30e1a13fc456895f09fe18a431e87c30e1a22b43e286170ea649c448f475389fe18a431e87c30e1a22b405f87530cf21f1413f86210c2e4b344c1892d05da16dc4038d61133d1d4e31480b10ea621e450447538c5218f43e1870d09fe22b44af84ff0c5218f43e1870d115a263427f86290c7a1f0c38688ad0f921a543e2861724e227fc4d444ff966216843148fef1165103e0888da711590ab622382b281630dac0584185855a2cc2058c0b10b6e02fc1768a8681db0bb412440b181da13fc30b80b10952033c0c28b53126e47020c2c4a9019e28bc71140b181da115c0c284ff121602c4207875314ce2d844a88b59038e111c04a8f248ea718a431e87c30e1a4acc61e89f0881f29ec2078ac713b611fa27fc0ed251e061427f80ed0ea5242e0c280ed251e278c27f890b13e327c425480cf1c46298a4f8ca670c523da4711810b0c9e226454f490b81da115c0e38d9920da242c2548e23126d242e6cc890b1c462d62485cd99088e2a3a27fc457121627c427f844b1c9e0b3a4f8ca6714fe2a2495884471c9d278e22b86170ea629ec95689db888e4bdc57c490b838e146a3a9ca5709fe0b3c3a985df25ee0aca3a9cb01088e3e52207c5ab16010616076884308ae0614207864f0bbe17ac06781d712fe042c7278899095228e2207c2cf1c4627d425489f0830b210c4f189db030a1d4c48540ed86d602fc73193a5084e116c07980ed1ce2103a4eec5b704a1103e05f93a51cc6109c22d80bd081e225405f93a5274e135c4a386ff13b9))) (q (ReplayFast.packedGroup 6 0x2c3a214c36106ea15b220fc111191910662e688cd2209104e13a858f20e103b6076896927490cf66f980cb0192031c04580890d46196c3328667067a4d5c41643e18c320f82208c46f1afe1bf219fc6630cde0cfa1ffcd2906f90fee29089ae87c3282c2f385e90f2214fa1edc177236e3e9c59881d51569072e29d81ca8767021c12643b188e61eca1bfc04d06fd0546525815114190dee08c8188869b100420189650f050d2e02a8339806a4252189d2f1109e212a186c1930a010a060ef808e84ef141c44441a78b520a020c8c92d23022a620a9c1530012069c6354153834e002413b8153061a064442d810b04e10c360048f8284ef16ac00481a7136a323413b8b2a85a717142ab42018c2e1ccc39a82010ed1069e16985a9034e2c1a169c5af0503185c22785e10bbe37ba076c0ed0ffe012448b86710e3109de0888271910e177c2f581d684df00cc40e42518a6e1d4a00dc65323a200542188f8b0cb6197c0ca851d0cc21954131934b065a0ce430585ff063e0af400d83b3077a0ec47ed85630b1908be30f8418845316ac44842278c3210a2103c413106107ee2bf890283eb1944208417389c607d208bc27f050227b2047c1fb23c605cc0a98009040e023c08b81cf044e319462d8c73094a148c2d184e4844f073c1ff82270a4613948bf86291a1622f2113ccc1091a324a103c173001231ac3b78cb7191a0ffc20f41fb82e6054c00481fb044e29220fdc00903f6064467683ff1f710646635876f196e0ffc1678e23116612a45c88627032231320fdcf8507fe33b43b781fb136905ce0b98207044f05dc527420782a609bc0b9c153001205cc63583ff0ede388c3bf8b9082e7002463583ff0ede26d40b9876f03f7142c646408f840e07ec515808f177d07ee0fd8a37091a2902103c5af145631945df8c5b039e430a0fdc5af19d9069e6768a2a83231d6c663416d9f0622ca0a9cb31001204b60bb8b2a82570b1430b91b5058a14fc2f088b2822f28dc520848d145501a66d48dc5042633ea014c5b11449009e33c8516801300240148069004e04b4310852f06ee0d8c08b85b714ee412c2b6888b1ab649ac4c38007002a272c95b81490e0e48948f1812b0812492a096c0690a5e009c2db888b005200240038635049e014c1bd858504920d2404f8279025a081c2bd412185e2225a08fc053049d009e013836b00d200a413a80270a5e00248f188310dbe49ac058839b09c6047c27d91cb018e419c3f7411fa6724a3c45985e30c2e216c724810b110e2cc48c38b06822f194c70684710d55009e0348027023e4a3c004863509fe235430b84970b7a37c2013c11f00d24a3c0048027022e4ce430b87690d1222cc3d691d70bca0fec25381a71441045e31a86210caa0a1c17580a709b6045a08fc009004e4a3c3dd928f0fbe08a2080c5ab1525009e034928f001218d42978621004e222c24b83e70cba19bc2de847703224cd48814027a51e14bc310802702021f7c6e54101a51e185c54188b30bca228c3b487ad07f6360429540278c821f0c3ae8027096e0b3c6e88287105501a6080812105e216dc014800902de047c53b80690c7219ec44b836f06ba15b40fd847b02da054c9a041fb86de0d742b685110d1607020b6c63708f618fa090c11f06d601a408080a702421ba208fc10123c618e40348029020219ec08f82f1112e372c32087c30eba390416788590c4e21e4439910f0b56317208fd28f014e4ce4167816d09321a4a034c10123c60024014810100d2047c0fd9339251e01a400487df044e138c18a83ab093d089e30b88b30bc6189c927930d1c9107ee0148101251e00240a782eb09b6185c3ef8e41086633f418992e7021607ea0b7c16f1089047e1788db306de047c6ad88f10d160ebc412411f86de0d741788db30ada16dc3108545075a094c0b781c0820f047c3fd40698c72089c03493390c2e4a3c39e88b30d2a041a114ce41059d089e08082eb00120a1c32a863709b6188408bc34f022e47643fd41fb910e1da43e191bc820304041b5810100de0022080c10103f6235424c890b116507ee00487df121607ea034c5b7047a01a2080c10110f22d1442c91810c4e16ac887898a844b224c5784027804e0b3c327864d162e426c44241fb9c8222cc31389bb165a142c648412189322084090416d9406129c76a412191aa22ca083c62710010406117926f0c9a3fbc7dd9181137d00a6004802902020bbc090852f06de222c31a866d0ea6382c1ae86210ada041c288413b840a0b02090c009005204ec2db82c30c4218dc2a58163024104ee0048101005204ec18682c305de188431b854b02c601e4090827714b904ee09d938882a3054452741638c1a181c1ed413b85860adc8fc8f5a82430eec2a8410180520dac004802901db0b0c08040eb86ee0d8c29840b1914a22641a583e0805300244298009005203ac07680b109be38e40908947046903b600482c3024204743f6813e81d700240148e3901d6342c41886ff227e2292075c2c30f1500a600480290b6e0bb412880eb1cfa029403d854a81d700a400485b705da09441c285ce805318e400480291a16185c0758c3b15ea089c5d782c305020b4c17a816281d7002433c82c30bee19c43ff851c80530d3417780ed001218e401484df01d616dc138906706ee0d8c09d904b03f6) (q (ReplayFast.packedGroup 6 0x4644668c75008215e40c941198c66340a020d0490fda04cc63885cd119a01046a78fa305ba12da084c00f05fa00340078367001204244378cd106320ebc2e68150821316dc21b90da81ff001c4ee40b582e609ac8ae400f801621bc02583af0a9e003c06480cb1c06174c003882f0d824d7c08488f6801f153c2a4835d06d60d9c007800b10de003431087bb02d60e7c03c83b9075e06fc025800b016a189c08c800b0386042407f82c31fde21d44534119a51e04642bc847e816b4a3c0e18855016a259c8cd831509e60364093827504da08049978c28824f1e0c093813905864be41e341bf9afa233400580410266449a020cb19119a3344824804107a2370c18a81be84074a3c6ec8a3d040506fe66187a718e9064e230817f889237620b5c00b10de173208cc2750596436a07fd28f03e102d69478cd1165a234c28d400f8c420034005886f001e02d41d7804b00ce17341658108816b012c1d78067017e3342007c6210a9e0dac1b3800b10de00340074067805600c4129404188d602d48a38f9b00823d62007c3af08f6002c9a6849f271a1814007813301fe04643db80070b9a019c084c1510631019e66881090e32019a084d1cd12323abc5c9406791a64402007c3af271a18142ff849f08f64d3403c83b9006600ac025800b00d6042409c843d00ce003c0b5406792de373c279830b097d003e019847b271a181408484c30b9a0f44042843d032618942ff80f50062070c0338409047e17540bf84fb0652103423580b5037e451c8578fd322be23cc00741bf81ce0abc84840678b9a0f440df863d08d61f2437a8067016b42ac8ad85552281019e1e88085016a039c03382af1e5e42b410b83eb0a0a288a157c25d0aaa35247e74067a28e42bc7cd8fd300ce3d620dfc5cd119a41548a390af1f363f4c8ad8f59082e019e1a1806682d7334442a8859119105469c29126801b18bc0a8938d02a21e34331862f272e00340b5800b058105ae9ca855106de06fa006c151272e18bc1b587c70f1a199c331867710de0b7c099849f093a0dec308847707720d9c3f6800d058e0cdc22785cd251e39048e686590e7205ac157832312f905ae18b83c91b0a05ac9ee8a050a0a11aa16fc1510c5e4e5c160c49f06ce0efc21387b308b90546317815115da05443c686670cc618bc1b586770aea0b7c17a849b272246a4231847b0aa20dec1b383af06de4a3c24492c5058112269e1861b1c821e743b1869d091115d60a8878d0cce198c33b862f272e126c9c8847b06f64734053913285bf05443c686670cc619dc31782df093611ec1bd827521c90dee36086e485bf1e3433b832f062d05461c983950f1a196c31793970c42124c0a882df09f6031c9dc80550a92489a16fc3af0f1a1994249935d0c4218bc32d81510ec215242889227026d05462498397072a1e3433386650cb6198c1b58677272e15d47818367075e0dbc307837b272e1f1c3178621058e4dfc0a88d25204604da0a8d1cb09f63904227840905be4dbc1278b2f08ea05443e9437b87260e542ea84fb018e064c1bd80368aeb14cc7814265818609942ba425980ba09621a5c4b11b690b4666d80dd05a10c6684b813d04e6421a180c3a50686105c7828cda85ff0fa41bc42f79bc60d2a12cd251207508de11b88510e09050e17b8818804716dc011836702861e841de41438cc20ef49de824c8047198432985b7045a153412786b50046100c13980151ebe1c0438386ed02860bd417f81af06320c04369859704b2017c3df471f99ee0bc438f80ff01120f0c1b087ba8627187432885ab00c6196494c8312903333dc0858d3125e10f3e30d83ce86271c5418945ed8ec617b2385c0e31a1906a607181a88b2b26c42ca870a8987130c9c943a390320e8c74783a11d210e8e1d183a5209920668208e8b074e410a2cac3a7074a44a21e3c63d0f8a185c4598ca702010b261e38595059249d452f4595948e0b245584021903200843708033006a20742ca8f5e903b008437081969033008401980351aae165400a46e18caa01ec062920d0dc106d601781b50eb1200630b8800900b18b496c48018cb2487445947ff8afa4e5a3fdc75d0e1a404a3f7c1ef1d4a4aca3f4cd1727611ae60e382370d724b4209dc6110c0604ea3ddc1db03b200da03ac0e300e9072e0e593c115d6071c53947b3893a127c23b91ca8f5715f46ad47a5952e47b4585411f80b2047a3b8c4930fb1148e29191710ee21e1c7ce4791862e0052356c6790c421ab20f4c61d03d11e2e5918e991b291d8624a849303751d4e68c8b7c8e53478c78e84088e173b0c1d08ec68dd3035c98c46cf803a2602356c5b522e51a2e31889b887b718641ed463f913a23e2305c4750d1114360ce850c88c332ec64e8ff908c232fa121c36f06ba090c28845f785e216e405484e1262d05ae0b58fdd02d636847b645cf880e0b722d8c3630df11516310836106ea151440c4547a69200dc0ed854684871404121820a8aaf0764128453b86ee11ca295c4111af5142e0dd85848a0f20c41c986f88a0318dc3d544ff999229ac45841f986c620ca076c1f901d9139626b86fc896f334c95a8cd10a4a2572257c37100111266208806e891b160c19744878c3a27920a8c79b02a1107e4da841f165505460a889d2889f186c22744758b5a16844e7444f8c3a) (ReplayFast.packedGroup 6 0x44464843e58c32121a010c02126250f469788be083eb246c48781f512390bf617e89f4879b3d4c75f43c98e9a2f821e3c6ef14410ee67c190ff19a233347a687871ac232c21c7ce411f0643fc0a98cd1145a1f4c3cd84fe870700c401587e50d9d055e310927f0c6e055c01b40b186ca02c2039c5a100e50ae608881cf05360ae42f6871286f7475c3e28d8905290cf60e387f0817716b405d4337819e1bba194c653244a3472185c4db10f50c260e184ae85fb27bc0ce890c85bf198c12742dd89723652033c01d00cd0b5e163813885a70b1c19e41638c02058a168c62312410b1629b8772858314bc3d542b38c661282157c5cd07d90a3e29b81c082f3194c49f404f809e05e20b1c5f902c509c62d5828e84db16941f742398b5a08e20dac6550a5e18842db934903921a843ac8287036909ae329802107c90966332865b0931090e38186650f19088e2d5880084431694400421987821e9a10bc5ad1509080e30e8ca7038e428200cc525003107ee1b0854681a7034c3a641f1838e034c96641eb8b5609c2006c5830019075626b895883a7310c21c8e5c83a3136467c41c980b215420dfcf291e5e084c73541af8d0a07e20d6d10d220e0e9475c419f8b661a220c9c2c50edd05ce310912e8127024c4ea89c503aa27da0b5c1d114924f7c559415b9212066c0ce81ca82a330ac0bb8c22827f0d7c3fa413b985e330c0ce89c0826b0c640a88cd0825f13dc340412b86ce0022094c62110cd049e173830905c104662da86530c421c7c0538783160a02fa076c2c301d904265c985bf172903ee26c90e881ef1ec47df40cd85ea04ea05dc61d0289010e11085a70c9a185c88187d30cb245e44598201188617042e192990f361c242f085e5064e167411c82d700861f6a048c5a9039e1bac2f58ec480e716fc1c7403d839e16a46c788b6802f011400b803d00bf16a4095404583a2005e0ef8275002e405c87f803d002e072c19387350f8a18f42ef80cd254d005e00b858f073e161c01e81df04ea011402f80731d2a0edc1d6906d20d2088c7d74073839601cc0e489cd03a62792039c13700e6036c07380df01c6067c7588e650336013c22980ae80e70e7c2a98091017601cc73a8eb71d5a157c0978e9d0d921b2c0d6868f0e8e3e5c0ff40738aa640ec039869b24ba03dc2af812f1f8903de0978fb48177154c2ae85631d6e01cc8494091873e154c0488e7502520e5c7564091873e40ec34d925d073e0eb404893731f790246923855327d9017e0ef829d0c520b2c31e9065027e3aa43e487cd0396042c02e803f01c640ec34a873911124aa41918a5b10ae16b434980bb22d1011600b83bb0b1d005e048803d21fe077c13a907121b637fc0e582cb002e01145248fc301ee04cc02f40f783be3f0c83881c91d6a2cbc10280e3053a03dc914807081ef37fc0ef9071074e12a42538c4303361e9447084e480bf43fc09b806b0aa6017c066c5ad1565017e32c918d1886440c37b841501ce108410c404584ea40ba00bc1df20e2005c19387350f8a18f43138aad20522c9a00bc29d1bfe033400b8a4314a607c200bc1df20e2005c55681c7164d005e86d8eb502663e247e18135237e03dc02f81df20e201146ff8627235a1f243e086f5043207ac0a68a5b10720f3414980171e7e149c3d087ed0be60d9423387a4819b436c0ef907100d6017401f80e3026e3f0c08580fb03ce0ac487290b70106095c08480cd14b62c9c2d686270d260acc2e283a704b103360d781c7155a189c8d680cd03ae1f243df85ef0f320b4a084ca4314a6495c31385c50d2503ee0358b2f2122290c79b862723c9024601e82751bf244c4167407d89b2136c0a9403d83be0b242098a1f21fe00f404882751b3203ec03e86a913d101f627e839f1b321aa4577885d10c201f207dca5f0dd62742048c1df059209d4209803d09fa0e7c50f90ff1562291c47288e3184601f66cc865922f2463451e8c430e721bdc3848257082a10e4193821b047635bc385809104b100f613a81df0592104c1cf8d99143e43fc32c873d00fa03ec39c86f70e121c5434a8ab11652291c65a8327043608ec14d905b033a00f207dc27503be0b246cc8a1f236d02e62d085ad154d01f650d8aef0dde308a01ec03d05a1016e02d886f002201f4121863703720af203ec05b06320a74007808900fa021c0458f471d8242f488c900501ba095405c8fcb224e03ec20d40b98196032402d886f0ba5016e008839f036e016c2a9839711ae0a7405c80890116446488a9005071a1d148df877d1f9502e6310805b0a5e00440db88d7001e052405c405b80223e7c6bc80c9036e090a008c00d06ce00245288011001e07ec3c440418d5638d2008c3670012003c00680110c42194c23b88cd0b9a0c0c8828fad04c218dc0cc401186ce002400688cd00221734882401186ce00240068cad00820044007935b27064674181894d00b6198c336836b0a3a113c1014041801a0d9c0048011001e4d240038d5b0b6e0dbc288851f0a5e33444228109011a16140ad804118e2293451488e90b7e0e0c2cc4041919a266a007c00d001e0d9c00480410023021c00881098b6e1f9a008c0871b2e004441e4041801e0d9c004800d073e04241dc83af06de0dac1ae849f11e215446ad86630cda19bc9cc904909c623c463886211632))))) (q (q (q (ReplayFast.packedGroup 6 0x127c4cc849a80ab226442d801d23961f8a022c0450022478c1e98385003a11bc93183491182127c02a84ed017e0ee202ad1e3003a004405f8c5302760e8a022d1e3070a021c00e801108de216c44c8729070634641ea8053239600dc1a486970e1e162c0be402d8022001c74382910372092200fc007054e00745908958803b007c1ad836d000e1a4423783e723c602c41b2802d06d60db400e80070b0a198c117838e805b007c1ad836d000e1a4400e836b08de0db43118d2b0c5e18941b291e301624cd40e1836b005a2784319862f19a20dac1fd8ccc805b4cd40b6402b8ad20b8a00fd1e306ca004400f92bf008a00ac00f92bf008a01548f1836502a60dac008800700f200b406480cb1aca02d42e8860f1b1a355c41190cf19a22204473896110c501e608d835b06da007400886f90ad2172403c40b5a1e2352c776407991e2353c0e0405586da478c1b2800701ea1c0a022c46f07ce007c95f835b06d60db48f183650022001c02283bb023e015442d8703113213ec05a80cb118a4aac03c4055823e01141db801f257e0dac1b691e30022015409288c5062e4e9427d4125938e078a02ac11b008a0d6c1b5801d08de188c70681f300a9047e022801f06d6432c2c34079884e00da022c01f06d6011424f889910b64afc1b691e30022001c27d88c503c63ea42134045808a1f1c00f92bf06b60dac23791e3003a0d9400880070c46123c08d82f70c0a48146f1811f00f20e1424f8b03113e0494131824d067e02fc09a412580220c7c06c83530519047e09e8045803e11bc08f8eeb0089047e95f836b23c60d94008885b0e06226424f80b589f6472c5088409065a200a022c35b06d60074311846f030e18bc31281c3003e0db48f1800702660efc6ef8f73093e1424126859f0832064c459401f86d60db41b28011227e351c1d683af003e259c0ca81370d0e39047c180b4803f007c1d783ad06d60d941b68d47227e0d6c8f1801d0022001c3118ddf008a00c40dc87611aea1a1c8e681651c82483467993a50812200c7c180b50e05040e0d38a48816b042c05a8b8b0d5e2c92022c6f9026d007e1d783ad072e478c1b2801102a6007c022802d01920a849da8211063a1e34196907710450116008836523c60e5400f802b072e341c1b68007008a0ec407ac66d0b0901161cb836506da001c1d6835b0ad2478c0a983af227e007431180310b0a0b8c3318d750f1a4f64466830314a100ae9068cf31dd9007e8f1836502a60e541cb8d07075e0eb42378011032a126c31788cd0842294200ec3650022001c32e865f116a39ec1ad91e3111a1614329904b002a19540bc81b719e63d7c1d792be80230044071802b10621b7c218801d00de0e6400f865b0ca6006c9898f8b24961f842018730803f18dc23786230376378c7d486c2803b1b7c418843123c60044071802b0c6e11bc311836507ce0e4c0c3865b0c0e194c32f801b26261fe47c58a312495004602291e30022054c418834908de040c1f38b19003a188c31b802b01c603d42838cd1075e0eac1d689e1000e43fc1de82071baa47dc161801f10da198c17a93a302a228b44d98b428207004441880e31a324e7414283490df200dc0268136802311bc1b285b91a520dcc00840f5810e29d49888612803b0d94071802b0c6e001c23786230e060d6c15d814b0cda197c1b6801d13f6172400f4011800e27ec015863708de127435e83492616004400d8248802311bc3118dd50d8e049400840e38056038c6ea836b0479038e32f836b0c0e0ddc01186530cb616dc015800708de0aec825801500de02749a682b107361af400d8f8b0766492c518857703b24b8a04ec1490f5e01ea022cd8d005618dc2378623008a1a8c16982c7057a196c8fb86fc803f14e40c3801f0b09011633286a280570a24003802b09ca02f406480ed275900ae0228289051600ac0638e0d0dfd01160038e7b0cda047a015cae5006d00760088637026e0ebc9c640118066007401580310c6e1be4022801123aa1b3c04e80e30266104c08140e388f60a2c0188d9f02e5027600e802b00620b14011843c802311ec145801d005600c431b849b214a4e341d58011013a21b47d483890a92055c6e8919b1f1502760158031003a0384145809d080e1b4204ec0110c6e4e341d7809d0c42152493f832902910276018801d03c6004631b938d075a0cbc1d7802b00620074070804500661be404e82c3002207f4071820b018609840558247002d038e1f48011073e0a2c07a803110da005c11680071f66406474d845301c636dc131829f037e33d2022c031005600cc37c828b003a18dc0e1836f02660b1c161938d0206104c07083ad002207f4227886d008a001c2dc845304c60a7c3f344538b720142227c1c3003a00c410580c304c202ac1238044882718dc9c6847b05161b3c13784131bc90dbe0e1809c82e705cc672409d85161404019801d006200ac37c8637271a040c218937d19ca0e5c04e42c58c4210a4424400f8c420e5c2bf836700ce0d741b782c5001e46ec2888789017a117221bca3518e21c7c94f4427837229948e9442186063eb4882441b9f5a0922209c01b032d02b6237849d0eda126a055c0ab015a001c35a40139a9e004a206c62b0f2a250c2ac846323f5011e37d80470dc10e0e1c1939c87df3cac1f843ed9376) (q (ReplayFast.packedGroup 6 0x51c6528091147d051e07a8cb101de1234622413b801a329209ac0ef188a03d46588581065d049619385a9039e363c39940f5963603bc62280b5194a0d9c05a8ca50012070c62f8e41044232ba077c0f5196203bc0d38ca481df03d465880ef0c821f0c3868125026a070c8cf8b1a826b049451f80f5196203bc32087c30e1a002458d92b3028d049607a8cb101de2c6c09a8009024a268c8c0837118fd049607a8cb1026a00240928cab01de19043e486950e3e2a9494483f0826b03d465880ef0c821f0c3868b1b03861d345ec812519562e046858c17147e03d465880ef0c821f2437a821503ce2e043e1870d0e9a2f641438627250504965c08553147e03d465880ef0c821f0c386813b024a2c6c00484af18fe46044d1871f154a342c09a413b982e2c6c51f80f5196203bc32087cd0e721f2437a87c30e1a0c8c09d81c3038e00240a3c4af154a31fc38f9181134504ee10a874d0366096c182816703fd04960e180f5196203bc32087c30e1a2c6c3a68d0b17b103d6092813b0cea172c07a413b824a03bc58d813b220215f407a413b824a327c2258a3f1b1a03bc1cf815f1c9e455c377857d1949049609280f4826b4b445ec4125947e32ac09a8c9f1be604945c0413581de112c09a8aa50b5a17743d68d8d04ea37e46fb8768826b112c27e8cab147e03bc1cf8d8d026a43ec9b786e909f6499c5c08fad23d104d660b84fd01de0e7c22b815f0e3e268c0ce902c81df03bc65884a7095231fc64f885b1636042c0d38ca506e207ac62f40ef81de03d605a8ca481df28fc0778b8101ea31fc2518c9f0cea172c655812580e632ba07ac0ef1702363460b88d10c5e11bc8f183711346317c58d85ab088e1874742876b17b2327c96f81ae81df187c4688df30c620b1c1978c9f0c8e128c32d86650a5631fa05acb1b147e1bbc2f385eb057d02c61a883590af5028e83380ef21b5026e7518ecd0aaa3b6a042c1470b0d020e26d86790dce0c3431d408181520e1a03fd1c915fd018604d88fd00c20204042807f01061e7c3d187c50eae1dd431e864111da178c31388f5014622ec8b888cf0d1a1e1446d40a380c20d9c1b888af094e231a041c64d00c2185c04280830b4216742f0931e8137069c03040878f86185c6c84061810e01844204087904e021c0e38868810f21a430e807f0106060c2f580f480c3021c0308081010a01fc467880b0136231c21f87770dba02d204dc9050136236c33a80610162135c00f409b80c2202c0518087120a0204042807f119e22a422c819d0dae05d48ed84630976138c317849a810f21a409a8905014622a4043867511b611640ce86db0e6e0c9a043c08711420ba405188a9026a026c46d8459024a1b6446391d70ebe404a04dc08711420ba448280610162026a09ac06110150496221880c810f018440581251132042c0434125810201fc463813b0e461b6c05ac56b10d1026e267844321d1018648280a3013602d403080a6816b018442088a10102020c43492eb104d01860308125010202148f1814880c304d403081550e5d018609a872f026a02d4030889b02a2352a030c92902b202d409a82f10c3e34d40a5806100b20b7a0a5c3f7010a052a09ac1250269054603f8083058e3cc2043c08710d10496092871f010a020c47687dd11f9049626a80b505e2062c09288da829701fc0418f328293228446788c7087e1ddc392813b9f9a21a205ac0a9016a04d60408085026a236a05ac0b509aa236c09d80a90292112445d41498102020c7f8413b884636e205ac13b11b6057405480b48277236c0548081010a04d603f88bb23c6233c463868d09ce10fa092c15d016b22ec47e808500fe1a343a8879b253216ac04080830b3a411c450409b824a0bc405a9261010a020c6ed873f01363782092c675010a01fc041812524c2343c6ed922101361462092c869016a0bac420807f010622847e687210d6e08e207ac07f010608e42d69176816b110c91540b19fc64982051cd8d1209021e3668fcc808b0f44592402d805a0c541ce802d89ae00b4003801106e200743de904b00aa0d8c2db868510b6478c237862309ea46641fc804526161254297850b244e1b0401b4045817e2c646388007008a04941708b5b18a6021c39e875518ea32c466983cb04e1021e7158e270742386a022c0bf010e0e140b282e116b61654629402d808a27cc2dc801d005a0cc41fb83d923a2127a016c011003a478c02289f310b602c405a84f507f2001c342835f010e05943e884f30146036402a82a70b72135c05f8b5b055e14d4319885b003a188c913802d239e099205ac04506be27cc42d801d002211bc24d8079272218cc508828d142502c60088055008a16e400384d70c46102c8cc839c80ab19543c8404580220b2c02a91e3003a00442378045273a047c93280b1017e03d405a870e81eb08c400380f4824b001c50890f1257e116c6a5820881eb127c27a81611dd6473205ac31716b6441c0d6910d074202d488540b1a3c6004405f813a808b0154022801d24c901160228f1900aa007481980f5206a0fac058811f20620e8481b411f8692498a07ac01d01ea40c44ce845681eb40cc00e8457008a3c6400e9037016a0c0474440b581e210cc22d40b1989a069c61a4055a3c60074237889900aa127c03c834907360df402c838e80f3) (ReplayFast.packedGroup 6 0x784310861f0b1e37f40b6814500d204042fa85fd057a0cb478d416d828a04040b685630bf64d320b6c14500d20b0c70a41458c4205b40d38b2b172227e4034814502da069c3108b9111961f0c3868b2b0c46323445689b50786023a0b6c6210c3e05b470a858f03c30804080416d8c3e188466685a9166629440e780690bfa0cb4152869917dd051630f816d028a2ccc5288b97157a468c388878f1069051631081df0c3e0b2466b8a1f0c2a291c5948ab1028a2e3a0b6c6210263069c5c8816b01b721d4595406983fe036c0b686e90cd219ac360936f0c3e040431085f90bf6098c9f981e1053e04c476c80691fce46ba0ffc61f01b60b2c702816d0c4217f49b58b5b034e4f6a0b6c61f059618840ef816b1b39036e2fe80db04c6098443640db853a04040f08279053e1ea406d81ff0402033c8058e53216238542b782b11cbe38c46a9841504be05b2100c5fb07cd07fe2fd83e700d3187c3108017045a188c067858f1ca6347c67d897300d20bfc54641018c42187c2c381010c3e17344668e5e83e716fc665413b93563312080c5cd1cbe04046678621034e26aa080c5bf0c42069c66540f989b60402067ca2115fe03e409d8207019e4e5c627857d0dde313207cc20701f20b1c10381ff100a07ca0ffcc4d14420cdc57f40f9840e36345fc8aff189608044c4821103fe2d7413f81f301f2081c067883b272908462d485ab042e313438f8c36840308042d08c5084031874067939a83e7313c09dcc510aa62bfc30e8ed50b4226543d685d88203195408040f995fe08445fc866d0cde19740f98c4d0cc62c84542820101f219b4337865d03e631343318b21150a16d461b8c510c3a033c11b87d5233e2edc4c491d702761e0410fc15d016903e6336866f0cba07cc626866316422a142da8c3718a218742cf80cf16ba28840e3821f0faa0a1c4c4822f160a17c405a917b1ab207a407c93b0845f19bc68b8d1484431e3c35f421f98a22bfc5db86b9150908466c6820684174bdc592420798a6081c6284209861221d2103c617019e16844ca88b30f8618a40128b5c8403071c51041ff83e63132077c679024203bc18541fd82ba135409389750d4907ce06783c683e309d483241ed935222b45c34185894a46140c241eb94aa23ec49241e78c2e1da432b81c18c9a05f45984043894e010a0dfc6170ed205f42c941b383861da45a2874d0bb506be30b8f830ed1021631c8009010a356a05cc0b9094a3c4a0c9cb450b42071c0c84187a5ba21cc7894167814623aa0abcb451e2227220a4c025134904d61e48b24820f279c3a68a0680fb155c2978287269e1954310807d043d021e043802482030bac87440e18b5a0cf203fcfb11026052203bd1df0be21a7a002c3630df214cc002855080cf1364011812880bf00943e186170ed2193c09a4025804a017c42d810b002218f42f285e100ce01dc5598f9d0f261c54008829714c101de033802500be216c085863d0bca177c2f08077165616b425e40778b5a477a033c02500220dc41b584af038601dc542806715fd01de012801100ee2984080817c80ef009431e85df0c2e019c58391e3088e241c4a240678c7a177c30b837b194d017e012801100be061c55584af0b5a070c0be8b2480bf017c01286410952019c3ad871c80cf017c01280110c7a177c30b8371095e003c61b81c3150a064c57f405f804a190431e8627197a069c2548cc706d6313a021c4a91911009631e86270bbe17843208025192246f42538c4f00be010c663405f8b5212f2021c12b0c7a189c2ef81c31002168466740258086001c03b863d0c4a059c01282a300ce0e6c03f85b70d82017c310852f00fa1aac1a2931300464adc066c45b2335017e2fd86090c1a11ec249807d00be0aca03fc641004a01fc31e85df019a0b540d740cd894e0332033c63d0c4a0094151807702ce010c31c938d093e4d3447884f300ce01f42c78156819b0f1c626407d83b60dd400440678bf6001c0ab858f0b6e1b04129805f8f760942012c397004a11e49a6402582ce010c02f8067000e27ec1cb863d0c4a00949c6807d006e0814147407d80fa041c1b4815280cf059c03e83970cc6127c47884f31432055a02fc06703860ad40e1805f0386019c1cb8077184a4d34595837b00b21cd407080cd0645019e1cb8043000e01dc31085b70256019c1ae86c10f7506be6468a3719da2c3a0b3c6410c7a177c31c9237001e059c2528c8d035b28dc0cfc6ef161d059e65b8a410dde2c92021d29b008618f42ef85e500ee19040be81c30c2e1a248eb8639002e310c0958167094e0e9c54e81f1146d059e54292cd1441010e94d86170c7a177c39e8695040201dc14e8a6115e2219459893b1147a0c9c8b480430b861054073830503da059a03bc2c301da190431e86270c4a18e491b88d3072e0f9c24f938d08ee11e49a98d6d1f1608148dd80770a95064e1bd819e830f069c65b418380b214c20bfc1c302fb20042ef85eb252505e6310880680c30184686417580c20aaa0b9c061248105b60308d2082cf018497a415987be2f8202dc57f00b5055e31a8b75107e15ca0a8d0570415052e2d5861d02fd052637781cf17b9051e7cf841a827749b469940f58a7616c42484027899e13b401340ef804619fa05ac0f5196203bc62280b5027504d658d81351956))) (q (ReplayFast.packedGroup 6 0x1c340d38c2516560c8c12c82f503022f9a04ac0bf004a1f0c0d3876f035d000e0018617108e293c4e985a7137a22cc3e18629004a27f2001c003003a0252001c003146e211c52784a50471025600880008007040c00183710165000e04a8923020e000c01287c30c2e26545194107820e000c01287fb0f85041e4238003004a1f0c5a284aa812b069c52480950e3e02ce00180250f8a185c05980b50f0228aa059ca410856000a04aca41000600943e1870d012a002442181c3016614bc083811704a209f414a89ea820f210c7b3805e8167290404a88430012136c00180250f8a185c08380b302ba1c6a083c0090386000c01287c30e1a04840834117800600940df87c281670bac0c68d08812b0d9c067809506e2046405a8249146d025646f8617000600943e2860a800702fc0018a410cf211d44f58095105205fc04740958252084a001c003017e290408188df00ce023c0e189eb0c2e045c14a8715144e1962001c003017e290432a82a5011e04a44f54003817e055c520816d05ce1954356808f13d628ac05989d313fa248c04a82090f6e000c51b4157817e29044f5815702db020448a828082af19e495d808f0253070c43a89fc824300943e4869513a60bec52740ef8172055a06dcde314ed033626280b4813732440f78a36810710ac02f407585163392036c1a71f8d015e5958ab30d72292201fc0db172100e65e590c91619004e01c80130ffa015c1bc4039802619e426d85b702521c7c0908271010603bc04f80a500722314066403985860272009c679122a1dfc26d839f0ffa13f411682ef02d20c8415581a50dc64aa4009806d0f9e06a403a816d025200e401f8a19070200d419c833b1e5209144a0401382d213f419082ab034a1b8c93b877f09b6245c1cf867909b648047ec8a1907563b34768838d0aa6004c2e6809a8557136c48b86790556480450c8e92855719e426d806d02da05a4116839f0f9e136c50c8f23048a40ba154c61d0fa50a9e2d0864d109908862db82e9050e07649718d0b02dd01e61108079199908863268c950c361c7c4e085a11666196438a8d0b115a2e5a03ccb330b461934110916500f10a962dc84d902d90a8600380d2853f248c2078465053310ec05a4297839627bc50a89d911ba285a12cc74d03860f0a103c64d040d01a60348258808301a4020429180d21dc2147c0690ec10a3603485f6851301a4208419980d20662142c0690ac109fe034878284f301a469a427780d233e2138c0690a8109960348e7e84c301a48c5425f80d24dfa12dc06924fd09460348dd083bb01a491341bb80d2159a0dcc0690cf905c6034853c82db01a46e7416780d247da0b0c0691c6904c6034835481eb01a41a740f380d21f62078c0690375034e0348672814701a4309409383d21abc04940799da6334a025d29b00bd002e73380b48003002c051821300021cb402580bf01a6077403d82ed105e03148e5847300f1034e005808109a2383407a400b84260004005804b23c6070c0408639019e00c401a853303720764370807b0186030406280f101a611c426887f72386096c381813302cd034e720816106e23d94947817d200e22ca051c2130002012c040863900f603c49d2854d01450006040837123c6084c0e18081019e09441b1854d0002115c05f80f3026212a4592816d074e25fc75a8333065a034c3488be082db15341de8b250a9a0d8c2a781c302da19c42478f9921fa454c19686911eaa413c5f0817112be1fc20b6c06902d904c604082130a9a000422b813122ad05b619a90fc8263084c0e1820b0c821f0c3868f110262229c0de88b281e70204109854d0002115c0678ec122420e9c8924001817e135c04082130a9a478c0b68679274a02cc2b8845b01e6000212dc0691c0e07742c681b90d8909461bb80808427020425780810012084c38f80cf04a2029c021933925360b3a129cf130ed1061e3ae8617030e1da2128c069017e00241a6896e8493129c2878cfe846f033c2538f131535084e040800906e202040678213046e193425382398c820c6c3e1423796ee033c04089a104272cc4649928b0c7a1f0438b87c90e921f0c3ae870d017e0024253918112ae247c959827f0322019c4d484850916112c43a846908ce044c1d481c5042605d20ebcb731466323c5018a8a82a7134c05a41318bca18a414a8ace8103020405f411d92c62f9a040c081026104065c8816b10e9020608081a7019e075c040811d02a6070c11b84a910ea2e0a11bc1530386069c7888b90823b02040d381d70202047426e8277172104760d38ee68103075c08081a7019e2e4465b84a922d61f0c3868081015204746468cf70e5e482408580b525e205745f34081819e32dc8b587c30eba1c342548629011e070c154829917ce042c8f18e67191a33fc05a405780d219e417685b90102462c054872f00ae4c6c40f41d7828a19e408081a7019e2e44314863d0f861c340eb8c6b03a2205404041d7834e2e443148ccb0b420ab20a2c67905da04040d38b9104fe18a443a81d70386042c20f814502a5028e16580a284630d8c1bb856c845f07fc68d421785d64352108c447019d081e2d0807683a301a40e8420192be1da20ffc1cf08f907e61b8815283c30074067416d83b607642db82d1116a07e20a2d1751f0104060d38b2a80d3) (q (ReplayFast.packedGroup 6 0x135405a417589a202d20b8c477016905b632980b4826304c414841638a9a1d4a01cc5a90bb100be017803882bb18cc15141579b1a0b4a0a8cdb909f501060208198809f013c537413f89ba04fa037c28900dd053651b89fd053e27aa0a4c19b039645bc4844145964a2f840cd87f0827711140674039806a1f92000c001007104d60008ccc80f3000403c412f80023342095c001059104a6000863e824300044bb411d80024b6a08cc00113c1045e000841c820f0004466410380022d6a080c001163103be0008a3481c7000443140bf8002202205cc001120102ce00084ac811f00045b3408780022942042c001185d020e0008c74810300045f7407d8002330a03ac001192901b60008bca80cf00044b6405f8002270202dc00118e1015e34491d704b1012e0008a5925763332022c00119a5010e0a08234807f000421b403180022e5a013c001157900960008b32801f07cc09d40098caa0a1c0514003841a353c49440018006478c0008003007e038c0018009007e07e40018e0d0ca6000401f843d2406060a004c00900960002004c0010006038c01f40018006000400e800f25f200fc001800106ca00240e1928f0085003e01f800300020d940188008800700fc013800f0006009402b864d008a2d145928ebd059d011601f800f0006009402b85b7008a070c2d0817c80af16dc02281c325162cc431e87c30e1a05f443a829b16e606f4088871f12ad01164458212804b00fc0078003004e009402282131662070c077817c804b193401f8003001e009c2d08025008b04ac018c8d7036e21ba012c639246e0b3a001c00f004e00c499c8003004a217c46440258006015c013803f0c2e1c7c01281490f8626544db81851971000e02b80312672003c013803f0006011438f802502921f0c4eb88ff1661011697c805b008a2aea02dd33925f2053202bc031007e05243e193390c2e1c340334031801e4be401f805700621c7c00481c3008606f443a8b448063009c0a487c30e1a00c40078617132a2cc495181ec80af003c013800302921f0c053861700ae1da405c819301dd015e386806c808b02045404043838222ca018c61702921f0c0188fbb04a500c601381490f921a543cc8c89001e00fc0018a0316ee009438f85d718ae08ac62c4025801e2ddc0a487c90f321f0438b87c30e1a003c97c8003132e075c5988993191e17bc2938529233e073414181ef02e9003e0078d0b00ad003e0188027004a1f0c386803f00be01d402d8043094a033c09a8be1008a003c14993630906269c3f989a880eb00fc02b80250f8600c402f93390e1a185c12987690b6e21e44ca8bc9117e1d3497881c302160b0c03a86351d4210a42a28205057901d602b807d007d016e001803f00ae00943e1803100be460499c870d0c2e016c2da8dbd0ed225ac3a692d10386020c176837513f601d403ec0850586058a03ac023004a1f0c3ae852f0c6a096c2148f3b02e1016e30b82008063015c1618027004a1f0c01f807d00862354067805b006201d426a932108ee021c38f80090f760e4c9a640878c2e02e43b44075807e009c03e8043019e016c05f88d5004a1f0c386861700ea0dd400481c303b6021a03ac03f004e01f446a8043019e016c05f808f06ba01d2047c043019e00943e1870d0c2e04ac0e181d9010f04d4252825280eb01f401f80270086033c02d803100ae05448dd830f09f618dc9c882bc806300c403a407d804a1f0c01f8617011e390403e80bf0166390404340bf80ae0bbc013803f014e0a1c11085cf1f6d01f6013803f00b602fc03e80a6817f033c05a80250f861d7438680bf038633fc91d40bf9c8200943e1803f00121c7c0c3408f80ae00fc7fb9339004a1f0c30b808f01674a6c3b4408f9fee4ce4043c0250f861c3430b871f00cf06cc004405f968a2b8a02bc639004e02fc01f867b00ce16dc0438057004a1f0c30b805f0ed2134c0dc9338810f019c013803f168a023c05f85a1010e25e460d918501c63032047c0270b4233042d080bf004a1f3439c8327007e019c043819d137d021e2d585a10e3e31ca041c617132a0642033c0bf004a1f0c38680030c2e4a6c0414057804a023c3e14027804e00fc1b8803f00ae4a6c01380030c2e019c3e1870d01071da4036c5eb0c9a2aec9668fee80cf009431e864106ce177c11b4057804e00fc03380bf0106009c01f8067017e00943e180570e3e185c3dc8b4500da26546494027810e1f7c01340959aa2033a047c0090386079a013c087004e02fa043c03f0012070c7208087011e16ac1118e23159d023e5b4898518e5021e01287c30c2e021c4ca8c72810f16ac02f40818b7e1d0a036c03f08aa0d9c067405786ca038c000403f834e015c01f876f02d620045954057a26200fe01f80250f86069c4cb8cca807f00fc02b8145017d015e0d38cb700da015c25481e080af069c036876f059e1fac1b28011010100fe04a81a71996015c0098cb7007e02cc0d3808680af069c5958ccb012a015c08090eb17cd00fe0d38ccb0b422cac04a803f004a3fdc08e87c2807f13f426a81a7165602545c8810111961f0c386803f015209645f3815d042e040c6b9403f834e025404781c3007d040e09781fc8167069c15340958c72005c04a80bf034e02cc043c0b51996168404340b3817e00943e687390f86) (ReplayFast.packedGroup 6 0x10c409881a7018e162401483e51b1a05742b4873d0cb2024c00d81450d2a1ce48b481ea802304f4002801508de16442c480a30236048c31786f1093612740ae8431002201b40dd83fd24324e7c0a8406d800a005423785910b120574051862f0936127421880110c86013c52983e503be048c6c68009032e03cc056856911be4bcc0a4806d013a42d2008c08901160042051c04f0236048c2378591002a042c002862f1b1a19d423684d703aa4e6401787310b12065c20080fb05e606ec408881b1aee203a027c00503be046c23785910c5e363424080a309fa19d423684d7111e013c9cc8b1509e605fc24e827507ae4df4488839101661d9c39d925d0dc605ac7f0824b03463c02051c0af000a05ac05140af9b1a09d2051c00503be028c0999064814700140ef811b002a18bc004846f0dda028c83680af02c2059c064813f043902be00a862f08de2cbc7288643093612742188131015b10c42378591002a00146c6811f091e0fdc200832501a6054416c82f2814700140ef801501462444052c1af1d29028e376846f0c5e002412f816102ce03240ae86f8813b3dac0d7906c80db27344e289c31ac6273a00ac62f08de0054034878c802b0074002862f03be363413a846f02460d94455810b0012196c333835b002a01b4321813307ce097c59783e50d22211c14b809305ea220a036c65b003a001431781df1b1a09d423783651156002455487c704be0eec728884707b6292200ac62f08de00543e38069875a127200ac6750cb60074002862f03be363413a846f0b220d9445580090c8604cc1f3825f165e0f9446f92f3052e05148b781f4800b18bc6c680150b9615f429786630cb6199c12180050aa21b04703401586d618bc056400980d2002400a857d1af5006e0ac90c9041500561978009801201a407686df106210c48f18d0b01420b0c1b8836b06ee0d8c09c8b03091e01b4008c0c702a10026004811b0029002631b846f013a01a411e800923c6004415d8231017e04a445c40158c6e11bc04e8069047a002441886df06e2028c0b6801b034a00540cb92b720cd028e04e8069047a11bc31b80a304fa04040858371002203ac35991df01c502761b5806980de055c3518831065e0eb4034406f808a05dc09a406d90620d24358809d00dd019e033811100d9027e27080830b56136c26f807502fa186c27080830c9e08046214079804a01e405281c7010d01e605285ad0caa027c13f8078813f027c32782eb004a021430e8bd30cb200c41438739106d00fe00c80a7007e012c00c85ba807f195413f803e8097198c00c804a814b0064013409f843e19540be809f011602f406380c90196053c0cc827f0d49027e0be809f02e2064a04fc0790caa09fc175817d0032027c05a818b09d2473406c856901860634057409f85d63f5203cc019014d00fe00c8016805b06a49184019808a006403c8013013e087c0aa8141007e04d40528d4b113600b405840a58032027c16d80790026087c0aa8655029e0c4431b80a5002616e4054889b01ea1144374834a814b01e4009802d007e04d400c821f028202c204fc079002600b49b58019043e07f401f8019043e04d404f80450c32168c6b0409f807e009400c827d043e050409a861923ae011414a8d5903860f0c041401985d60b8439780790032136c17584e8803301e401f8013013e03bc0ca8435020e053c175802b266e473418e86050c1e099c012893b0032011204fc72f00f2004c26d82eb0316027c99b8a11014a116c18a40a580f2136c17584e9014a004c0a791cd02ca181450040a588f201e4009814f05d636bc052802a820f00fc0f98119026a0114080864a80f301e4041807d007e04d430c8107024e05f408081710432064a093c07900fa011404183cb007e04d432780830c321e9a083c21f028201e401f8135008a478c058c083039601d203cc2790cf6478c03c8044807f1c7c02280250c9a1874058803f00fa244c041403f808a1934058871f007e049c0a781070106009430e879d0eea06040a092fd112a01d20c0c03f01620114093864d004a187432c8739010a0c8c17a8d6123ae136c71f823524be00c2083c0b1004a011438f803f003304bc08380830c9a159400c40d985d64734170819504f502c6093814f05d6195410f817d03f22c8433d8185030e13a40c5809f01b248f48e682e100561844302843504c6099c0c980b1020e0b2c86e41278026076410f817d03f2049c4ba818103061a920fec46500e906860d084e704d9076638f801303b20484022803f03f90766102812f0b6e222c0ec88ef05d60c1c9ab832a840b342c022871f0106021c0f280308403112403e41fd810609b43ab87b50bb9076e0ed911683f305f410f82eb033202d4045835709d200aa0ccc21f02fa06620f9c21f0e5d07b608b808502064ec20f3cb23010d0786012811100bd069621681a483b7447c25a900083af087c1758188839b04d40e78024819b05c406641cb88ca148a038c39f00e107061cf838a819f110406741bf8742033a0dec44d019d06e61d280ce8367112c06741af874e033a0d4c4a3019d069e25884fa834b12c41f1419b896247f205ac4c70169066626480b48327132c05a4191899a02d20c6c3dd0169061e27780b4830b13c405a418389ee02d20c0c4f9016905fe27680b482fb)))) (q (q (ReplayFast.packedGroup 6 0x3afc86b936f047e4c947a1910b01ba00ec3eb921700e1004e00080130c5a201432386630cce013c3d08051049e005c13a90d680a33ff40ef404f800a0004009874b223a3afc0dc91130ac60c6405b9123100a154c0d88cd920ea0f340298e3b1e861a0c34d81f680270004708804f000a3354028912119de06c406a84310c5e368c33280cd03b6015423d8105002501560008da30cce3f6c1eb819b02f60b7c0534051809e419c0628cee809f444c88e81b91d7e4484022c27321ad010600b81f0802b01044f58045002a2924026c5a90b35005600089eb008a044400a8a41001a06a41038a4e808b005c000892313d6187450e8847008a199c00382eb13a64ec435192f2808b000452789eb108e1684022800d149218746e440458002005c50e801514820114491884713d6187452785a10cb21c940d482070216062416b814113fa25c4506802d043d012e00b81df02d609d48374045808a012c4914045802e0004332804d13d600545208a1d0c3a337c52485a9008a28ac3e58e2f02a5013600b89eb022200545208a1d0352013451581531c3e1f2c3b2404d835204ec55091e70a19012e00a8a4109c205f4515804b0b5600b2025c00102fa199436a8cdf1496089c5244015809e29240268a2b13d6012c00a91e3146d0056000804f1492013451589eb0096293c70093690872138c00a817e809f00040068041000219d42e58a4b009a28ac2d5804f108e3372027c2110d2a10bc527404d8002005c6f989fd13d619d450e8005029a380420083f7080603e402a8a0d062e4bcc13089d304ea14b440b91b08097248c02080458b5e166a020c005146d00c6002802f804e00bc0188c89164a18741e7810b00823194008864f0ca205f40eb8be0808301043268cc08083005c60f871f15560fa401881690c3a19649d88739064e496c01f40318b5a16ac555871f18c900be5928cb7022a150a013cb25135a001400e8111079e1684660401f8b560252008c5ab0021007600e8c8d004e28dc5878b770002005c0068c0d0c5e1874461802f003e322401287ff0c9e026c64886af17a60aa46218df1081a17142e3810d021e07140de852702e500be2d08c92804f000400682c7100a09bc507401d803a3224012864f0359009614c8000803b005c606819d0039007e0d9876a803b2c3c0928a3680371fbc4ad40199fb6000200bcd8d0001004e07a828526b100461088c4280132b3c59689eb03ca2c1a000c005004a0024008801300ce0002008c01d00210026166801300120002009c02700320204043804b0216009c00c8117002e004c30e801b0fe2073438f8075008201f404180310402052c2de8045003e125c017404b804e0064000c01b079e0002013c011004e021c0708080808303a400bc075002e009400d81e1079d00fe30e86590e2a1d345e9804c802f006c01f8017010a01d4041861b0082009c08093b105ea012c04082eb19f9012e0288041803a020401290c902160bc404f811719ba1d540c78189011a050428a804501ee165c1f94017804a005c020804b02d2006c4b187330f5a0d9c04280b9004e0c9c17c804e802f005c025d0490082006c025802480a3021c01380450d720092020c0410101013e8b480e70366033c030404d8e7a1adc0f491790476044c12b80df01320c1439386a68097194402b4041809601e201fc03f0032004201fc025007e18740f68026807f02140818081004a027c01f80411032023a020c2f1013e0c4a01fc2f102860c4c041402f8ca21f4c94c86890ebe1cf43aa802d0352140c1148ba915421e9c1fa8d9301be138c08983c1078a13ac231877903224a340a08f09012d00a602881b7126500860c98b030169007e02289950f2e079c097401d804a001400c805f00ea166c00dc5a1008900561e581a08023009400880a70c3a011401f80790b6a19b4331864d000a01d4041851700c6138c0bf91db11b100460138025000a040404382030013078403a4005800a01bc004870300220dc4002808280230014008800902ea193c42d8371024216ac00a8b250c3a310a00ac00502ea193c012861d0ef500261b880050012042c02d8101004a1abc018401188de0f9c002801d06ca0474097836b026a161c2908005026a186409581df0a7e36ac8da400588de18bc008824300d2004412180050b1211bc460801110b63c7422b800504861c0c0b1866d08de36341a483ff009a014c3f3827502d641bc052906c802300540028d8d0012004400d867509ae075458a8277003e13cc18b8020803711bc00d88c11b1a0014008801b01b6046c091846f0b2218bc1cc849b005206ec050402988de18bc24d8d8d000a004400d80db07320e6c09180070b220054004802b062e4c4c132802f005244fc2dc8331049d00be060936f0156091a014c1a702ea054200dc46f002a18bc00d802f26b1006e00a80050c5e162432286650de100466c68275000a013c1f281df0236048c2378591002a18bc6c680090146004432286630cca294c24d849d0de210c41a48dc119de06ec18b88df25e6052483d40118146013c00281df0236048c2378591002a18bc6c68009003600442c486e1259601ec2ad815d017a030c878804103764bcc81389d305fa056c7f68e248037028c027846f0b22048c00a810b000a18bc004865f02ea1374327849b093a) (q (ReplayFast.packedGroup 6 0x16dc00682f100de154c14e81ef028e011c04e887b0082115c0be90a9035201b40f28062803f001400a801f00360084050878b007500762d5859a80370074014801b12b6006c00a801d00e626fa00dc0330042000c00a8029003616dc006855305e21c7c0a3801f03de011c04e8b2102fa193c00681ef0c3a00440028457006202e462d81a92151007e010861d005200945ca401b8052006a00ec0330042000c00a8029003600340b4861d003a1ccc3d688fb003e00945ca84b318e6009c0e88bec804b1684012401d800a05a43fd801c8037005401780531721000e00a80350086000c014801b0041010e0028021000600d40e3801d02220a6c38886f50052154c8b081c702120fba01ac02914da01cc55d4003805200cc02c8015005e154c010861d006a00340218a6d00a207bc2598a712576000c5498db10021010e00a80210c3a1fbc2d68025172900d655987ef172100ce01a800a805f008404880148043005400580211656017c5968029159e01cc59840258c9a16fc6f8402182ee2cc200cc05b0015003e00c80248017002c598812d000a002c00a8067166216840148acf161e186c0398b2d1d0a2b7c7f7886b0a5e02cc3318667012607241a485690fd206d4530400b809a003c0058015005237fc02c93490e9e0084032885480430154007c00b0c9a179c00a807f1995002e0028015005e002c3778c8c80170054377800b002a003c017804d017600a465b8045156634cc5e9909905ea023c7c189b5125233dc20283c280170054007802f00660084026861d0052070c0b581cf196e011484c89b507863e0c63587d306821abc00891db011e042c058800b0cca332c02192fc806700bc02680150066073c029c073199500ce00a81ef26621bcc10a402f801e0034029934900520154106804d005e008c03c8053009a01549a48029041a00bc38f823d006500be002802f0172115c8ab90ab0352026a019c00500a6356c0e185b7009a020c33280550c3a05e48cf87150cb200cc00285b70106199c04f802f03f602e422b9157035221e2019c137000a475401987a1076a4b243d940558b6e013400a802900ea14bc05980ad0126196c33381c30692027c3dd81dd233e1c4437a813700d6086a029c00f00b244040068005009a00540178005035202ec54e404d809a00a4453404d805201342d08b94809b00a400a800f0dde2e445c5861d00521dec6218b6906ce06ca024c0770bd217ac70c40418366084403640098112002201ac081001100a604280088033193c00c80290c3616a40578c4309b225ea014cb2b00330024042804d0222119403e83cf081e36b42d58b63168216b40e88a68802f193c0124009802a002400c80c10156005c02c808b0132001c3318041063200a45968ff5198d00a60f780350051010672293cc806b0adc9a2809680532b3c0488b9080432cb43778cc680330124004c009010e016c03a805300fa001401880a7002a43646f481a901690026010801921b200248698035017900260df81b900124804754401980420064596801500ae331c2d48de90dd500660108019005217340644019875a015406b80c3018e436405f80090032117a014c05504d200a400c807a8053022c333866300ae00a4020407ba1ba033486c4055819603141078d7900f6028c02a85cd21ba4364832816b00ae033601880050352280a065d0db01960eec063c5890f42033486c8005003203fc01780c703661aec2d68de7188503363958009003202e2065c5cd21b2436c06483ad017b02f42128cee81930c6486e855521a501060ef816b0081031e02c8de8818b083c6bc807b1266014a060c05b010d02fe0d781bf19de3aea05ec009035e3aa205cc1b3006102de03e80fd2616144a05ac19f1919000607c80008167172c00040b18daa0002057c1d3000102b61608000802f005c37440ab802e4dba053c8050001029600b815e81471a2c00040a1802e089204fc0170d810276068800081330b940004097802e4c92049c9530001023e00b93da811b005c9ee408b9b460002044d2c10001021e3a58000810b0b1c00040838c8a0002040c643000101f633a800080f718c400040798c5e000203ac62d000101c600b8b4a80df005c606406d802e2fea034c017062d019e00b8af080c7005c60d405f8afa000202dc5810001016600b827480af160c00040558c920002029c6470001014600b8a78809f005c5a64045802e309201dc017185900de00b8c28806b00041a48233018a0d1c2be800506fd00360068000805738040004013803a263a007d3970001002600080130042160c2c0800920ea00540159123006a073c0074035800200ac89180130042160459685bf166100ae0008013004216042e640218f8e0002004d1210012127c00983ad2241002600080131fb618bc2c180091c2224ac88b8021051e09040f1402183be08b400480131c22444c02c84170686078c0e081ab036e03c43a090bb06321304942825527c9002600087c70002004c2c1802b20ea05ac0158013002a002418c83bb07990026000802b00262aa40048007006d0026000802b20ea004c2c18aa90cc619b42dc86470b9a180c3189123041a003c01a81cf004200245984037802e05bc0a3402b8002004c2c18de306723ea40ef8059005600dc0d590bb008a005c11680132002) (ReplayFast.packedGroup 4 0x252000c00f00520044005805f000616d426c800700b20d8405b800500020234034801c800b001c008800f0016017c010801500062adc00280170405007600890e321be06e40138eaa800f004426c800f0046001c0124013801e002c02f800300350046014800f0016017c010861d000600dc00d8b93006206a40d990991376004c00e8c6f08ae393c0084013801e002c02f8003006206cc00d81a9011a01a487180a52269003e0108015001e179c03f876e801f00b40158013001e05a4010801f0c3a004401781df00b205ac55990170b5a00fc9d8402f821633dc635402d8056005400780210c3a00441018ab305e231ac01685b9015202ac126402b80421bbc00a4013801e008400a80130b5208bc21c81b3005600ba002c00507d900be0028c88805b00cc146402780664e62012c0331641007601992ba803700146484013800a3232007c01b000a004c0078021136a0074635400f803626d4002801b002600940d4800f196d0096002801b002600840888049004a012c019811105ba05b4024859f02a60a82012c0291279007e022801b80423fd400a400980520022001c01b005e011401480330006007c38f800d004a21ec004c00904d500960028015001a006c001801f0e3e0094038806f0b56136c0be802d009d009601980050e3e))) (q (ReplayFast.packedGroup 2 0x141420a82b900c1001e0008005002a00640108003007a331a002c00d0003003c005805f0006000442c80030002003c005805f00120044002809d002600842cd89ba800b001c000800f0016017c0018871000a2ada003c029001e002c02f8003172500160078021002a0004005805f00064acc63787110d2a) (q (ReplayFast.packedGroup 1 0x1c002801b0b5200540e783e0800b00146634007800a331c0038015000a00840e7801b003e01742d481ff045e1bcc39987ad01ca0854193803904ba) (ReplayFast.packedGroup 0 0x400c80030042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39569 : (runProg 6 (evenMask 217) (s39569,get4 s39569 0) p39569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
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
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h15 h24 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h90 h98 h107 h108 h117 h120 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R Z7357 u28 28),(R u1 Z3 1)⟩,⟨Z954,(R Z5103 u84 84),Z954,Z954⟩,⟨(R u98 Z1962 98),Z5606,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2955 121),(R (R Z6528 u24 24) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R Z7557 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5254 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,Z5768,Z2136,Z2136⟩,⟨Z3319,Z6773,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4729 u63 63) u127 127),(R (R (R Z7728 u24 24) u52 52) u108 108),(R u65 Z421 65)⟩,⟨(R (R Z1577 u15 15) u63 63),(R Z5366 u90 90),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2461,Z6030,Z2461,Z2461⟩,⟨Z3524,(R Z6903 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z695,Z4995,Z695,Z695⟩,⟨(R u98 Z1763 98),(R (R Z5487 u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2700,(R (R Z6308 u24 24) u80 80),Z2700,Z2700⟩,⟨Z3759,Z7102,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4182 u84 84),(R (R Z7421 u52 52) u80 80),(R u65 Z23 65)⟩,⟨Z1032,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z5639 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6578,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z288,(R (R Z4419 u63 63) u127 127),(R Z7619 u108 108),Z288⟩,⟨Z1358,Z5287,Z1358,Z1358⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z5824 u117 117),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3355,Z6813,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z479 76),(R Z4919 u84 84),(R (R Z7761 u28 28) u52 52),(R u76 Z479 76)⟩,⟨Z1606,(R (R Z5399 u90 90) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6100,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R (R Z6942 u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5034,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1823,Z5514,Z1823,Z1823⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6368,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3806,(R Z7181 u75 75),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4251 u63 63) u127 127),(R Z7469 u80 80),(R u1 Z40 1)⟩,⟨Z1115,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1115,Z1115⟩,⟨(R u56 Z2036 56),Z5680,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6652,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R Z7659 u85 85),(R u71 Z320 71)⟩,⟨(R Z1393 u75 75),(R Z5316 u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2334,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2334,Z2334⟩,⟨Z3422,(R (R Z6846 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R Z4948 u90 90) u117 117),(R Z7825 u52 52),Z599⟩,⟨Z1659,Z5425,Z1659,Z1659⟩,⟨(R (R Z2584 u34 34) u52 52),(R Z6184 u75 75),(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,⟨Z3644,(R Z6995 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z5056 u63 63) u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨(R u56 Z2828 56),Z6432,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3858,(R (R (R Z7244 u24 24) u75 75) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4307 u90 90),(R Z7506 u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z5734 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3199 126),(R Z6712 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4680 u117 117),(R Z7699 u24 24),(R u7 Z338 7)⟩,⟨(R Z1497 u85 85),(R Z5340 u90 90),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u126 Z2394 126),Z5968,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,(R Z6886 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z647,Z4968,Z647,Z647⟩,⟨(R u98 Z1744 98),Z5457,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2647,(R Z6248 u85 85),Z2647,Z2647⟩,⟨Z3712,(R (R Z7049 u75 75) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5080 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5571 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6484 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3881,(R Z7309 u24 24),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R Z7366 u108 108),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R (R Z5111 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1969 98),(R Z5613 u117 117),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u121 Z2959 121),(R Z6544 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4372,(R Z7579 u24 24),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5261,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u34 34) u46 46),(R (R Z5773 u63 63) u127 127),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3323,(R (R Z6783 u28 28) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z436 u75 75),(R Z4904 u84 84),(R Z7735 u28 28),(R Z436 u75 75)⟩,⟨Z1581,(R Z5375 u90 90),Z1581,Z1581⟩,⟨(R (R Z2477 u46 46) u64 64),Z6040,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3534,Z6919,Z3534,Z3534⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5001 u63 63) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1777,Z5492,Z1777,Z1777⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6316 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3765,(R (R Z7126 u24 24) u52 52),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4192 u90 90),(R (R Z7437 u24 24) u80 80),(R u65 Z27 65)⟩,⟨Z1047,(R Z5146 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R Z5646 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),Z6584,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,(R (R Z4467 u63 63) u127 127),(R Z7623 u108 108),Z293⟩,⟨(R Z1364 u28 28),Z5296,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z5830,Z2259,Z2259⟩,⟨Z3373,(R (R Z6829 u24 24) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4929,Z7777,(R (R Z514 u12 12) u15 15)⟩,⟨Z1633,(R Z5406 u90 90),Z1633,Z1633⟩,⟨(R u57 Z2522 57),Z6120,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3609,(R Z6957 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z784 u12 12),(R Z5038 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5519,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6394 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3825,(R (R Z7196 u75 75) u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4266 u90 90),(R (R Z7477 u52 52) u80 80),(R u65 Z63 65)⟩,⟨(R Z1124 u85 85),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u56 Z2044 56),Z5691,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3121 u108 108),(R Z6668 u52 52),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z325 71),Z4624,(R (R Z7674 u85 85) u108 108),(R u71 Z325 71)⟩,⟨(R u76 Z1439 76),(R Z5321 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,(R Z5858 u117 117),Z2345,Z2345⟩,⟨Z3428,(R Z6852 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z618,Z4954,Z7834,Z618⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5431,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2596 98),(R Z6200 u75 75),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3656,Z7003,Z3656,Z3656⟩⟩,⟨⟨Z876,(R Z5062 u84 84),Z876,Z876⟩,⟨Z1877,(R Z5547 u117 117),Z1877,Z1877⟩,⟨Z2837,(R Z6444 u52 52),Z2837,Z2837⟩,⟨Z3862,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7515 u24 24),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5216,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z5741,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3204 126),(R Z6727 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4689 u63 63) u127 127),(R Z7713 u24 24),(R u71 Z361 71)⟩,⟨(R u126 Z1535 126),(R Z5345 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2426 u15 15) u43 43) u63 63),(R Z5984 u85 85),(R (R (R Z2426 u15 15) u43 43) u63 63),(R (R (R Z2426 u15 15) u43 43) u63 63)⟩,⟨Z3498,(R Z6890 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z652,Z4973,Z652,Z652⟩,⟨(R u98 Z1751 98),(R (R Z5463 u63 63) u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2655,Z6268,Z2655,Z2655⟩,⟨Z3727,Z7059,Z3727,Z3727⟩⟩,⟨⟨Z919,(R (R Z5086 u84 84) u90 90),Z919,Z919⟩,⟨Z1924,(R Z5577 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R (R Z6495 u24 24) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4056,Z7326,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4128 u84 84) u90 90),(R Z7384 u108 108),(R u1 Z15 1)⟩,⟨Z969,(R Z5119 u84 84),Z969,Z969⟩,⟨(R u7 Z1984 7),Z5626,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6552 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z264,Z4390,(R (R Z7586 u24 24) u52 52),Z264⟩,⟨(R Z1282 u90 90),Z5266,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),(R (R Z5782 u63 63) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3328,(R (R Z6789 u80 80) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4908 u84 84),(R Z7748 u28 28),Z459⟩,⟨Z1590,(R Z5390 u90 90),Z1590,Z1590⟩,⟨Z2488,(R Z6060 u24 24),Z2488,Z2488⟩,⟨Z3568,Z6926,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R (R Z5498 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2723,(R Z6340 u80 80),Z2723,Z2723⟩,⟨Z3782,Z7158,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,(R (R Z7446 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z1083,(R Z5151 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2021 71),Z5653,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R Z6594 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z297,Z4516,(R (R Z7636 u24 24) u85 85),Z297⟩,⟨Z1372,Z5301,Z1372,Z1372⟩,⟨Z2295,(R (R Z5837 u63 63) u127 127),Z2295,Z2295⟩,⟨Z3382,(R Z6834 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z4937 u90 90),(R Z7785 u52 52),(R (R Z519 u15 15) u43 43)⟩,⟨Z1641,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6144,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R (R Z6972 u28 28) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1850,Z5524,Z1850,Z1850⟩,⟨(R u62 Z2790 62),(R Z6407 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3829,(R Z7209 u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4284 u90 90),(R (R (R Z7484 u52 52) u80 80) u108 108),(R u65 Z67 65)⟩,⟨Z1128,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1128,Z1128⟩,⟨Z2058,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6680,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4648 u63 63) u127 127),(R (R (R Z7683 u52 52) u85 85) u108 108),(R u71 Z329 71)⟩,⟨Z1464,(R Z5327 u90 90),Z1464,Z1464⟩,⟨(R u126 Z2380 126),(R (R Z5868 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,(R Z6872 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z625 u15 15),Z4959,(R Z7839 u108 108),(R Z625 u15 15)⟩,⟨(R u65 Z1698 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6224 u75 75),Z2608,Z2608⟩,⟨Z3671,Z7022,Z3671,Z3671⟩⟩,⟨⟨Z880,(R Z5071 u84 84),Z880,Z880⟩,⟨Z1893,Z5560,Z1893,Z1893⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6460 u85 85),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3868,(R Z7278 u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4326,(R (R Z7520 u24 24) u52 52),(R Z163 u12 12)⟩,⟨Z1222,(R (R Z5234 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2115 121),(R Z5748 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3209 126),(R Z6748 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4702,(R Z7718 u24 24),(R u71 Z367 71)⟩,⟨(R u126 Z1546 126),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2431,Z6005,Z2431,Z2431⟩,⟨Z3505,Z6895,Z3505,Z3505⟩⟩,⟨⟨Z663,Z4979,Z663,Z663⟩,⟨(R u98 Z1755 98),Z5468,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2659,Z6276,Z2659,Z2659⟩,⟨Z3737,(R Z7066 u52 52),Z3737,Z3737⟩⟩,⟨⟨Z928,(R Z5090 u84 84),Z928,Z928⟩,⟨(R Z1948 u46 46),Z5587,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2947 57),(R Z6512 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4064,(R Z7338 u85 85),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4166 u84 84),(R (R Z7409 u52 52) u80 80),(R u65 Z19 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5123 u84 84) u117 117),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5632,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z269,(R Z4406 u117 117),Z7599,Z269⟩,⟨(R Z1312 u28 28),(R Z5273 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z5818,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3341,Z6800,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z467 76),(R Z4914 u84 84),(R (R Z7757 u28 28) u52 52),(R u76 Z467 76)⟩,⟨(R Z1602 u127 127),(R Z5395 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2504 u80 80),Z6080,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3575,(R (R Z6936 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z772,Z5029,Z772,Z772⟩,⟨(R u107 Z1805 107),Z5509,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2740,(R Z6359 u24 24),Z2740,Z2740⟩,⟨Z3789,(R Z7165 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4231,(R (R (R Z7451 u28 28) u52 52) u80 80),Z35⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5165 u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2030,Z5665,Z2030,Z2030⟩,⟨Z3071,Z6636,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4540 u117 117),(R (R Z7646 u28 28) u85 85),(R u7 Z316 7)⟩,⟨Z1389,(R Z5308 u117 117),Z1389,Z1389⟩,⟨(R Z2318 u46 46),(R Z5843 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3388,(R Z6839 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108),(R Z4944 u90 90),(R Z7821 u52 52),(R (R (R u76 (R Z595 u75 75) 76) u80 80) u108 108)⟩,⟨(R Z1655 u80 80),Z5420,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2556 u117 117),Z6168,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R Z6985 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),Z5049,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1857 98),Z5532,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u126 Z2818 126),Z6424,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R (R (R Z7227 u24 24) u75 75) u85 85),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4294 u90 90),(R Z7490 u24 24),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1145 7),(R Z5201 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,(R Z5713 u117 117),Z2078,Z2078⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6700 u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4670 u63 63) u127 127),(R (R (R Z7693 u24 24) u28 28) u108 108),(R u71 Z333 71)⟩,⟨Z1479,(R Z5333 u90 90),Z1479,Z1479⟩,⟨(R u126 Z2388 126),Z5902,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3454,(R (R Z6879 u52 52) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z631,Z4964,(R Z7846 u52 52),Z631⟩,⟨(R u65 Z1704 65),Z5447,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R Z6236 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R Z7036 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z897,(R (R Z5075 u84 84) u90 90),Z897,Z897⟩,⟨Z1898,(R (R Z5565 u63 63) u127 127),Z1898,Z1898⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R Z6471 u85 85),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,⟨Z3876,(R Z7298 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4350,Z7533,(R u76 Z185 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5246 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5762,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3306 126),(R (R Z6760 u75 75) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u117 117),(R Z7722 u24 24),(R u1 Z392 1)⟩,⟨Z1555,(R Z5356 u90 90),Z1555,Z1555⟩,⟨(R u107 Z2440 107),Z6020,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,(R Z6899 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4987 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 Z1759 98),Z5481,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2664,Z6292,Z2664,Z2664⟩,⟨Z3752,(R Z7077 u80 80),Z3752,Z3752⟩⟩,⟨⟨Z940,(R Z5097 u84 84),Z940,Z940⟩,⟨Z1952,(R (R Z5597 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u121 Z2951 121),(R (R Z6519 u24 24) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4082,(R Z7347 u24 24),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4105 u117 117),(R (R Z7358 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z956,(R Z5105 u84 84),Z956,Z956⟩,⟨(R u98 Z1963 98),(R (R Z5607 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2956 121),(R Z6532 u24 24),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4366 u63 63) u127 127),(R Z7566 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1245 57),Z5256,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2140,Z5769,Z2140,Z2140⟩,⟨Z3320,(R Z6775 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4730 u63 63) u127 127),(R (R Z7729 u24 24) u108 108),(R u65 Z422 65)⟩,⟨(R (R Z1578 u15 15) u63 63),(R (R Z5369 u90 90) u117 117),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2463,Z6031,Z2463,Z2463⟩,⟨Z3525,(R (R Z6906 u24 24) u75 75),Z3525,Z3525⟩⟩,⟨⟨Z696,Z4996,Z696,Z696⟩,⟨(R u98 Z1764 98),Z5488,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2706,(R (R Z6311 u28 28) u80 80),Z2706,Z2706⟩,⟨Z3760,(R Z7112 u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4184 u84 84),(R (R Z7428 u80 80) u85 85),(R u65 Z24 65)⟩,⟨Z1038,(R Z5141 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5641,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6579,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4420 u63 63) u127 127),Z7620,Z289⟩,⟨Z1359,(R Z5288 u117 117),Z1359,Z1359⟩,⟨Z2253,Z5826,Z2253,Z2253⟩,⟨Z3357,(R Z6816 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7762 u28 28),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6104 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R (R Z6944 u52 52) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R (R Z5035 u63 63) u127 127),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨(R u62 Z2777 62),Z6376,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3808,(R Z7182 u75 75),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4254 u90 90),(R (R Z7470 u80 80) u108 108),(R u1 Z41 1)⟩,⟨Z1116,(R Z5178 u84 84),Z1116,Z1116⟩,⟨(R u56 Z2038 56),(R Z5683 u117 117),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3115,Z6656,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4585 u63 63) u127 127),(R Z7667 u85 85),(R u71 Z321 71)⟩,⟨(R u76 Z1426 76),(R Z5317 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2336,(R (R Z5852 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3424,Z6849,Z3424,Z3424⟩⟩,⟨⟨Z605,(R Z4950 u90 90),(R Z7827 u108 108),Z605⟩,⟨(R u1 Z1672 1),(R Z5427 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u34 34) u52 52),(R (R Z6188 u75 75) u85 85),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3645,(R Z6996 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z864,(R (R Z5057 u84 84) u90 90),Z864,Z864⟩,⟨Z1873,Z5544,Z1873,Z1873⟩,⟨(R u56 Z2829 56),Z6440,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3859,(R (R (R Z7246 u24 24) u52 52) u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4308 u90 90),(R (R Z7510 u52 52) u85 85),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z5210,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5736,Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z6713,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4685,(R (R Z7701 u24 24) u108 108),(R u7 Z339 7)⟩,⟨(R Z1498 u85 85),(R Z5341 u90 90),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,(R Z5972 u80 80),Z2401,Z2401⟩,⟨Z3471,Z6887,Z3471,Z3471⟩⟩,⟨⟨Z649,Z4969,Z649,Z649⟩,⟨(R u98 Z1746 98),Z5458,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2649,(R Z6252 u24 24),Z2649,Z2649⟩,⟨Z3713,Z7055,Z3713,Z3713⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5573 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z6488 u52 52) u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3958 u117 117),Z7314,(R Z3958 u117 117),(R Z3958 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4119 u63 63) u127 127),(R Z7379 u108 108),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5113 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z5615,Z1974,Z1974⟩,⟨(R u121 Z2960 121),(R Z6545 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4380,(R Z7581 u24 24),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5262,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z5775 u117 117),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3324,(R Z6786 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z440,(R (R Z4905 u84 84) u90 90),(R Z7736 u28 28),Z440⟩,⟨Z1582,(R Z5376 u90 90),Z1582,Z1582⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6044 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3563,(R Z6920 u85 85),Z3563,Z3563⟩⟩,⟨⟨(R Z702 u80 80),(R Z5008 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1787 u43 43),(R (R Z5493 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2716 u84 84),(R Z6324 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3776,(R Z7131 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4194,(R (R Z7438 u24 24) u80 80),(R u65 Z28 65)⟩,⟨Z1049,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5648 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z6585 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,Z4474,(R Z7625 u52 52),Z294⟩,⟨(R Z1365 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z5831 u63 63) u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3375,(R Z6830 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),Z4931,(R Z7778 u108 108),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨Z1634,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1634,Z1634⟩,⟨(R u57 Z2524 57),(R Z6124 u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,Z6965,Z3610,Z3610⟩⟩,⟨⟨Z811,Z5040,Z811,Z811⟩,⟨(R u98 Z1845 98),(R (R Z5520 u63 63) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6395 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3826,(R (R (R Z7198 u75 75) u80 80) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4270 u90 90),(R Z7478 u80 80),(R u65 Z64 65)⟩,⟨(R Z1125 u85 85),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u56 Z2047 56),(R (R Z5692 u63 63) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z326 71),(R Z4636 u117 117),(R Z7675 u85 85),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5322 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2346,Z2346⟩,⟨Z3430,Z6864,Z3430,Z3430⟩⟩,⟨⟨(R Z620 u15 15),Z4955,(R Z7835 u52 52),(R Z620 u15 15)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5432,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2598 98),(R Z6208 u75 75),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3663,(R Z7005 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z877,(R Z5066 u84 84),Z877,Z877⟩,⟨Z1879,Z5549,Z1879,Z1879⟩,⟨(R Z2851 u63 63),Z6448,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3863,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7516 u24 24),Z141⟩,⟨(R u71 Z1175 71),(R Z5218 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),(R Z6729 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4690 u63 63) u127 127),(R (R Z7714 u24 24) u108 108),(R u71 Z363 71)⟩,⟨(R u126 Z1536 126),(R Z5346 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2427 u15 15) u43 43) u63 63),(R Z5988 u24 24),(R (R (R Z2427 u15 15) u43 43) u63 63),(R (R (R Z2427 u15 15) u43 43) u63 63)⟩,⟨Z3500,(R Z6891 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z653,(R Z4975 u117 117),Z653,Z653⟩,⟨(R u98 Z1752 98),Z5465,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2656,Z6269,Z2656,Z2656⟩,⟨Z3732,Z7062,Z3732,Z3732⟩⟩,⟨⟨Z921,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z921,Z921⟩,⟨Z1928,(R (R Z5580 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2944 57),(R (R Z6496 u24 24) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4058 u90 90),(R Z7328 u108 108),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4136 u84 84),(R Z7386 u52 52),(R u1 Z16 1)⟩,⟨Z973,(R Z5120 u84 84),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z5628 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6560 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z266,Z4392,(R Z7587 u24 24),Z266⟩,⟨Z1296,(R (R Z5267 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u107 Z2226 107),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,(R (R Z6791 u52 52) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z460,(R Z4909 u84 84),(R Z7749 u28 28),Z460⟩,⟨Z1591,(R Z5391 u90 90),Z1591,Z1591⟩,⟨(R Z2501 u108 108),(R Z6064 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,Z6927,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),(R Z5017 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1793 107),(R (R Z5502 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2729,(R Z6348 u80 80),Z2729,Z2729⟩,⟨Z3783,(R Z7159 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R (R Z7447 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z1086,(R (R Z5153 u84 84) u117 117),Z1086,Z1086⟩,⟨(R u71 Z2022 71),(R Z5659 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6596 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z298,Z4524,(R (R Z7637 u24 24) u85 85),Z298⟩,⟨Z1374,(R (R Z5302 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2308,(R Z5839 u117 117),Z2308,Z2308⟩,⟨Z3384,(R (R Z6835 u24 24) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z586 76),(R Z4938 u90 90),Z7786,(R u76 Z586 76)⟩,⟨Z1643,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1643,Z1643⟩,⟨(R u121 Z2542 121),Z6148,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z6976 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z825 1),Z5045,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1851,Z5525,Z1851,Z1851⟩,⟨(R u62 Z2792 62),(R Z6408 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3830,(R (R Z7213 u52 52) u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4288 u90 90),(R (R Z7486 u52 52) u80 80),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1129,(R Z5193 u90 90),Z1129,Z1129⟩,⟨Z2067,(R (R Z5707 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6682 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4660 u117 117),(R (R Z7690 u24 24) u28 28),(R u71 Z330 71)⟩,⟨(R Z1469 u30 30),(R Z5328 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2382 126),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z6874 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z626,Z4960,(R Z7842 u52 52),Z626⟩,⟨(R u65 Z1700 65),Z5443,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z6226 u52 52) u75 75),Z2613,Z2613⟩,⟨Z3672,Z7026,Z3672,Z3672⟩⟩,⟨⟨Z881,(R (R (R Z5072 u63 63) u84 84) u127 127),Z881,Z881⟩,⟨Z1894,Z5561,Z1894,Z1894⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6468 u85 85),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3873,(R (R Z7292 u52 52) u75 75),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z164,Z4328,(R Z7525 u28 28),Z164⟩,⟨(R Z1229 u84 84),Z5241,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3210 126),(R Z6750 u75 75),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4706 u63 63) u127 127),(R (R Z7719 u24 24) u108 108),(R u71 Z370 71)⟩,⟨(R Z1547 u90 90),(R Z5352 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 Z2432 107),Z6007,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3509,Z6896,Z3509,Z3509⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4983,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1756 98),(R Z5469 u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2660,(R Z6280 u108 108),Z2660,Z2660⟩,⟨Z3738,(R (R Z7070 u80 80) u85 85),Z3738,Z3738⟩⟩,⟨⟨Z932,(R Z5092 u84 84),Z932,Z932⟩,⟨(R (R Z1949 u34 34) u46 46),Z5592,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z2948 57),(R Z6515 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4068,(R (R Z7339 u85 85) u108 108),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4168 u84 84),(R (R Z7412 u24 24) u80 80),(R u65 Z20 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5125 u84 84),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5634 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6573,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z270,(R Z4408 u117 117),Z7612,Z270⟩,⟨(R (R Z1314 u28 28) u30 30),Z5275,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z5819 u117 117),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3351,(R Z6804 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z470 76),(R Z4915 u84 84),(R Z7758 u28 28),(R u76 Z470 76)⟩,⟨(R Z1603 u127 127),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6084,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3589,(R Z6937 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z773,Z5030,Z773,Z773⟩,⟨(R u107 Z1808 107),Z5510,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2741,(R Z6360 u24 24),Z2741,Z2741⟩,⟨Z3801,(R Z7172 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),(R Z7455 u80 80),(R u1 Z36 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5168 u84 84) u117 117),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2031,(R Z5668 u117 117),Z2031,Z2031⟩,⟨(R (R Z3092 u52 52) u64 64),Z6644,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4551 u63 63) u127 127),(R (R Z7647 u28 28) u85 85),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1390 u75 75),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2319 u46 46),Z5845,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3390,(R Z6841 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u108 108),(R Z4945 u90 90),Z7822,(R (R u76 (R Z596 u75 75) 76) u108 108)⟩,⟨(R Z1656 u80 80),Z5421,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2560,(R Z6172 u75 75),Z2560,Z2560⟩,⟨Z3620,(R Z6986 u24 24),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5050 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1860 98),Z5535,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6425,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3835,(R (R Z7232 u75 75) u85 85),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4300 u90 90) u117 117),Z7495,Z88⟩,⟨(R u7 Z1146 7),(R Z5202 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R (R Z5716 u63 63) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6704 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z334,(R (R Z4671 u63 63) u127 127),(R (R (R Z7695 u24 24) u28 28) u52 52),Z334⟩,⟨Z1485,(R Z5334 u90 90),Z1485,Z1485⟩,⟨(R u126 Z2390 126),Z5930,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,(R Z6883 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z632,(R (R Z4965 u63 63) u127 127),(R Z7848 u52 52),Z632⟩,⟨(R u98 Z1740 98),Z5452,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2642,Z6240,Z2642,Z2642⟩,⟨Z3707,(R Z7037 u75 75),Z3707,Z3707⟩⟩,⟨⟨Z909,(R (R Z5076 u84 84) u90 90),Z909,Z909⟩,⟨Z1899,Z5566,Z1899,Z1899⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z6472 u85 85),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,⟨Z3877,(R Z7301 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4354 u117 117),(R Z7537 u52 52),(R Z190 u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5247,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5763,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6765,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7723 u24 24) u108 108),(R u1 Z398 1)⟩,⟨Z1558,(R Z5357 u90 90),Z1558,Z1558⟩,⟨(R Z2451 u127 127),(R Z6022 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨(R u98 Z1760 98),Z5482,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2665,(R Z6296 u80 80),Z2665,Z2665⟩,⟨Z3754,(R (R Z7078 u80 80) u108 108),Z3754,Z3754⟩⟩,⟨⟨Z941,(R Z5100 u84 84),Z941,Z941⟩,⟨Z1954,Z5601,Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z6524 u24 24),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4084,(R (R Z7349 u24 24) u108 108),Z4084,Z4084⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4108 u117 117),(R (R Z7360 u28 28) u52 52),(R u1 Z5 1)⟩,⟨Z958,(R Z5108 u84 84),Z958,Z958⟩,⟨Z1965,Z5610,Z1965,Z1965⟩,⟨(R u121 Z2957 121),(R Z6534 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4368 u63 63) u127 127),(R Z7572 u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5257 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z5770 u117 117),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3321,(R Z6777 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4731 u63 63) u127 127),(R (R Z7732 u24 24) u52 52),(R u65 Z430 65)⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z5371 u90 90),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2472,Z6032,Z2472,Z2472⟩,⟨Z3530,(R Z6911 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R Z699 u80 80),Z4997,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨(R Z2713 u120 120),(R (R Z6312 u28 28) u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3762,(R Z7122 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z7430 u80 80) u85 85) u108 108),(R u65 Z25 65)⟩,⟨Z1044,(R Z5142 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R (R Z5642 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨Z290,Z4448,(R Z7621 u52 52),Z290⟩,⟨Z1360,(R (R Z5291 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2254,(R (R Z5827 u63 63) u127 127),Z2254,Z2254⟩,⟨Z3359,(R (R Z6818 u24 24) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z484,(R Z4921 u90 90),(R (R (R Z7764 u28 28) u52 52) u108 108),Z484⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6108,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z6954,Z3596,Z3596⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),Z5036,(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R u62 Z2780 62),Z6380,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3820,(R (R Z7184 u75 75) u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4256 u90 90),(R (R Z7472 u52 52) u80 80),(R u1 Z43 1)⟩,⟨Z1118,(R (R Z5179 u84 84) u117 117),Z1118,Z1118⟩,⟨Z2041,(R (R Z5686 u63 63) u127 127),Z2041,Z2041⟩,⟨(R Z3118 u108 108),(R Z6660 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4586 u63 63) u127 127),(R (R Z7671 u52 52) u85 85),(R u71 Z322 71)⟩,⟨Z1427,(R Z5319 u90 90),Z1427,Z1427⟩,⟨Z2342,(R Z5853 u117 117),Z2342,Z2342⟩,⟨Z3425,Z6850,Z3425,Z3425⟩⟩,⟨⟨Z606,(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z7828 u52 52) u108 108),Z606⟩,⟨(R u1 Z1674 1),Z5429,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u98 Z2589 98),(R (R Z6192 u24 24) u75 75),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3647,(R (R Z6997 u28 28) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z866,(R Z5058 u84 84),Z866,Z866⟩,⟨Z1874,Z5545,Z1874,Z1874⟩,⟨(R u56 Z2831 56),(R Z6442 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3860,(R (R Z7247 u24 24) u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7512 u24 24) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z5211,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R (R Z5737 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3202 126),(R Z6720 u24 24),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4687,(R (R Z7703 u24 24) u52 52),(R u7 Z341 7)⟩,⟨(R Z1499 u85 85),(R Z5342 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z5976,Z2403,Z2403⟩,⟨Z3472,Z6888,Z3472,Z3472⟩⟩,⟨⟨Z650,Z4971,Z650,Z650⟩,⟨(R u98 Z1749 98),(R Z5460 u117 117),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2651,(R Z6256 u28 28),Z2651,Z2651⟩,⟨Z3715,(R Z7056 u85 85),Z3715,Z3715⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z5575,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),(R Z6492 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4050 u84 84),(R Z7316 u108 108),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4120 u63 63) u127 127),(R Z7381 u52 52),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R (R Z5616 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6546 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4382,(R Z7582 u24 24),Z247⟩,⟨(R u121 Z1279 121),Z5263,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u98 Z2171 98),(R (R Z5778 u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3325,(R Z6787 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z446,(R Z4906 u84 84),(R (R Z7737 u28 28) u108 108),Z446⟩,⟨Z1584,(R Z5380 u90 90),Z1584,Z1584⟩,⟨(R (R Z2480 u46 46) u64 64),Z6052,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,(R Z6921 u24 24),Z3564,Z3564⟩⟩,⟨⟨Z703,(R (R Z5011 u63 63) u127 127),Z703,Z703⟩,⟨Z1788,(R Z5495 u117 117),Z1788,Z1788⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6328 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3778,Z7139,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4196,(R (R (R Z7440 u24 24) u80 80) u108 108),(R u65 Z29 65)⟩,⟨Z1076,(R Z5149 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6588 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,(R (R Z4510 u63 63) u127 127),(R (R Z7628 u52 52) u108 108),Z295⟩,⟨Z1368,Z5298,Z1368,Z1368⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z5833 u117 117),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3376,(R Z6832 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4933 u117 117),(R Z7780 u52 52),(R (R Z517 u12 12) u43 43)⟩,⟨Z1637,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1637,Z1637⟩,⟨Z2530,(R Z6128 u24 24),Z2530,Z2530⟩,⟨Z3611,(R Z6967 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5041 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1847 98),Z5521,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6400,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3827,(R (R Z7203 u75 75) u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4272 u90 90),(R (R Z7479 u80 80) u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1126 u85 85),(R (R Z5188 u84 84) u117 117),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u56 Z2049 56),(R (R Z5697 u63 63) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6674 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4646 u63 63) u127 127),(R (R Z7676 u52 52) u85 85),(R u71 Z327 71)⟩,⟨Z1447,(R (R Z5323 u90 90) u117 117),Z1447,Z1447⟩,⟨Z2347,(R (R Z5862 u63 63) u127 127),Z2347,Z2347⟩,⟨Z3441,(R Z6867 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R Z621 u15 15),Z4956,(R Z7837 u108 108),(R Z621 u15 15)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5436,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2602 98),(R Z6212 u75 75),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3665,Z7016,Z3665,Z3665⟩⟩,⟨⟨Z878,(R Z5067 u84 84),Z878,Z878⟩,⟨Z1885,(R (R Z5550 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6452 u24 24) u85 85),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3864,(R Z7259 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,Z4313,(R Z7517 u24 24),Z160⟩,⟨(R Z1177 u85 85),(R (R Z5221 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u57 Z2102 57),(R Z5743 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3207 126),Z6732,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4691 u63 63) u127 127),(R Z7715 u24 24),(R u71 Z364 71)⟩,⟨(R u126 Z1541 126),(R Z5347 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),(R Z5992 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,Z6892,Z3501,Z3501⟩⟩,⟨⟨Z654,Z4977,Z654,Z654⟩,⟨(R u98 Z1753 98),Z5466,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2657,Z6271,Z2657,Z2657⟩,⟨Z3733,Z7063,Z3733,Z3733⟩⟩,⟨⟨Z922,(R Z5088 u84 84),Z922,Z922⟩,⟨Z1934,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1934,Z1934⟩,⟨(R u57 Z2945 57),(R Z6500 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4060 u90 90),(R (R Z7332 u24 24) u85 85),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4150 u84 84),(R (R Z7393 u52 52) u108 108),(R u1 Z17 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5121 u84 84),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1987 7),Z5630,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2965,(R (R Z6562 u28 28) u52 52),Z2965,Z2965⟩⟩,⟨⟨Z267,Z4400,(R Z7591 u28 28),Z267⟩,⟨(R (R Z1310 u28 28) u30 30),Z5270,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2232 107),(R (R Z5788 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3335,(R Z6795 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R Z461 u12 12),(R Z4911 u84 84),(R (R Z7752 u28 28) u52 52),(R Z461 u12 12)⟩,⟨Z1600,(R Z5392 u90 90),Z1600,Z1600⟩,⟨(R (R Z2502 u80 80) u108 108),Z6068,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3570,(R Z6928 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),Z5019,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1796 107),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2732,Z6352,Z2732,Z2732⟩,⟨Z3784,Z7160,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4224,(R (R Z7448 u28 28) u80 80),(R u65 Z33 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5155 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u71 Z2023 71),Z5661,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6600,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4528,(R (R (R Z7639 u24 24) u85 85) u108 108),(R u7 Z305 7)⟩,⟨Z1376,(R Z5303 u117 117),Z1376,Z1376⟩,⟨Z2310,Z5841,Z2310,Z2310⟩,⟨Z3385,(R (R Z6837 u24 24) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z4939 u90 90),(R Z7787 u108 108),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨Z1650,Z5418,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R (R Z6978 u85 85) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5046 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1854,Z5526,Z1854,Z1854⟩,⟨(R u126 Z2815 126),(R Z6412 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3831,(R (R Z7216 u24 24) u75 75),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4290 u90 90),(R (R Z7488 u52 52) u80 80),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5195 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z5710,Z2071,Z2071⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6684 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4668,(R (R Z7691 u24 24) u28 28),(R u71 Z331 71)⟩,⟨(R Z1470 u30 30),(R Z5330 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2384 126),Z5890,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,(R Z6876 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z628,Z4961,(R Z7843 u108 108),Z628⟩,⟨(R u65 Z1701 65),Z5444,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R Z6228 u52 52) u75 75),Z2632,Z2632⟩,⟨Z3675,(R Z7029 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z882,(R (R Z5073 u84 84) u90 90),Z882,Z882⟩,⟨Z1895,(R Z5562 u117 117),Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6469 u85 85),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3874,(R Z7294 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4340,(R Z7526 u28 28),(R Z166 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5243 u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R (R Z6753 u24 24) u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R (R Z4707 u63 63) u127 127),(R Z7720 u24 24),Z387⟩,⟨Z1553,(R Z5353 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6008,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3512,(R Z6897 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4984,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1757 98),Z5471,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2661,Z6284,Z2661,Z2661⟩,⟨Z3739,(R Z7073 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z935,(R Z5095 u84 84),Z935,Z935⟩,⟨(R (R Z1950 u34 34) u46 46),(R Z5594 u117 117),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 Z2949 121),(R Z6516 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4074,(R (R Z7341 u52 52) u85 85),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4170 u84 84),(R Z7417 u80 80),(R u65 Z21 65)⟩,⟨Z1025,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z5636,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6576,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z271,Z4416,(R Z7616 u52 52),Z271⟩,⟨Z1341,(R (R Z5276 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z5821,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3352,(R Z6807 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z473,(R Z4916 u84 84),(R (R Z7759 u28 28) u108 108),Z473⟩,⟨(R Z1604 u127 127),(R Z5397 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6092,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3591,(R Z6940 u80 80),Z3591,Z3591⟩⟩,⟨⟨Z774,Z5031,Z774,Z774⟩,⟨Z1814,Z5511,Z1814,Z1814⟩,⟨Z2744,(R Z6362 u28 28),Z2744,Z2744⟩,⟨Z3803,(R (R Z7173 u75 75) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R (R Z7457 u80 80) u108 108),(R u1 Z37 1)⟩,⟨Z1113,(R Z5170 u84 84),Z1113,Z1113⟩,⟨Z2032,Z5670,Z2032,Z2032⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6646 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4564,(R (R (R Z7650 u28 28) u52 52) u85 85),(R u71 Z318 71)⟩,⟨(R Z1391 u75 75),(R (R Z5312 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2320 u46 46),(R (R Z5846 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,(R Z6842 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108),(R Z4946 u90 90),(R Z7823 u108 108),(R (R (R u76 (R Z597 u75 75) 76) u80 80) u108 108)⟩,⟨(R Z1657 u80 80),Z5423,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2581 u34 34) u52 52),(R (R Z6176 u75 75) u80 80),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3627,(R (R Z6988 u24 24) u108 108),Z3627,Z3627⟩⟩,⟨⟨(R u65 Z851 65),(R Z5052 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,(R Z5538 u117 117),Z1863,Z1863⟩,⟨Z2825,Z6427,Z2825,Z2825⟩,⟨Z3837,(R (R Z7241 u24 24) u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4305 u90 90),(R Z7503 u85 85),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R Z5728 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3197 126),Z6708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4672 u63 63) u127 127),(R (R Z7696 u24 24) u28 28),(R u7 Z335 7)⟩,⟨(R Z1495 u85 85),(R Z5338 u90 90),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u126 Z2391 126),Z5956,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z6884 u75 75),Z3458,Z3458⟩⟩,⟨⟨Z635,Z4966,(R (R Z7849 u52 52) u108 108),Z635⟩,⟨(R u98 Z1741 98),(R (R Z5453 u63 63) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2645,Z6244,Z2645,Z2645⟩,⟨Z3708,(R (R Z7038 u75 75) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,(R Z5568 u117 117),Z1902,Z1902⟩,⟨(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R Z6476 u85 85),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩,⟨Z3878,(R Z7302 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z194,(R Z4356 u117 117),(R Z7550 u52 52),Z194⟩,⟨Z1235,Z5248,Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5764 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6767 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7725 u24 24) u52 52),(R u1 Z405 1)⟩,⟨Z1564,(R Z5361 u90 90),Z1564,Z1564⟩,⟨Z2454,(R Z6024 u52 52),Z2454,Z2454⟩,⟨Z3521,(R Z6901 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z684,(R (R Z4990 u63 63) u127 127),Z684,Z684⟩,⟨(R u98 Z1761 98),(R Z5484 u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2694,(R Z6300 u80 80),Z2694,Z2694⟩,⟨Z3756,Z7090,Z3756,Z3756⟩⟩,⟨⟨Z942,(R (R (R Z5101 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R u98 Z1957 98),Z5602,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2953 121),(R (R Z6526 u24 24) u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4092,(R (R Z7351 u24 24) u52 52),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,Z7364,(R u1 Z6 1)⟩,⟨Z961,(R Z5110 u84 84),Z961,Z961⟩,⟨Z1966,Z5611,Z1966,Z1966⟩,⟨(R u121 Z2958 121),(R Z6536 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4370,(R (R Z7578 u24 24) u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),Z5258,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2159 u46 46),Z5772,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3322,(R (R Z6782 u24 24) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4732 u63 63) u127 127),(R Z7734 u28 28),(R u65 Z431 65)⟩,⟨Z1580,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6036 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3531,(R (R Z6913 u75 75) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R Z700 u80 80),Z5000,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1771,(R Z5490 u117 117),Z1771,Z1771⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6315 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,(R (R Z7124 u24 24) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7435 u24 24) u80 80),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z5144 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6581,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z291,(R (R Z4466 u63 63) u127 127),Z7622,Z291⟩,⟨(R Z1363 u28 28),(R Z5294 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z5828 u117 117),Z2256,Z2256⟩,⟨Z3372,(R Z6823 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R Z491 u90 90),Z4922,(R (R Z7768 u28 28) u52 52),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5403 u90 90),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),(R Z6112 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3606,(R Z6955 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z5037,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1836,(R Z5517 u117 117),Z1836,Z1836⟩,⟨(R u62 Z2781 62),Z6392,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R (R Z7186 u52 52) u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4260 u90 90),(R Z7474 u80 80),(R u65 Z62 65)⟩,⟨(R Z1123 u85 85),(R Z5181 u84 84),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u56 Z2042 56),(R Z5689 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3120 u108 108),Z6664,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4587 u63 63) u127 127),(R Z7673 u85 85),(R u71 Z324 71)⟩,⟨(R u76 Z1430 76),(R Z5320 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2344,(R (R Z5856 u63 63) u127 127),Z2344,Z2344⟩,⟨Z3427,Z6851,Z3427,Z3427⟩⟩,⟨⟨Z609,Z4952,(R Z7832 u52 52),Z609⟩,⟨(R Z1680 u34 34),(R (R Z5430 u63 63) u127 127),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u98 Z2592 98),(R (R Z6196 u28 28) u75 75),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3651,(R (R Z6999 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z875,(R Z5060 u84 84),Z875,Z875⟩,⟨Z1876,Z5546,Z1876,Z1876⟩,⟨(R u56 Z2832 56),(R Z6443 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3861,(R (R Z7251 u28 28) u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7513 u24 24),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z5215,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z5739 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3203 126),Z6725,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R Z7712 u24 24),(R u7 Z343 7)⟩,⟨(R u126 Z1530 126),(R Z5344 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2425 u15 15) u63 63),Z5980,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3489,(R Z6889 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z651,Z4972,Z651,Z651⟩,⟨(R u98 Z1750 98),Z5462,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2652,Z6260,Z2652,Z2652⟩,⟨Z3725,(R Z7057 u24 24),Z3725,Z3725⟩⟩,⟨⟨Z917,(R (R Z5083 u84 84) u90 90),Z917,Z917⟩,⟨(R Z1923 u117 117),(R (R Z5576 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),(R (R Z6493 u24 24) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4052 u84 84),(R Z7321 u24 24),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4124 u84 84),Z7383,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R Z5117 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z5625,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6548 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z259,Z4384,(R (R Z7584 u24 24) u108 108),Z259⟩,⟨(R u121 Z1280 121),(R Z5264 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u98 Z2180 98),(R Z5779 u117 117),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3326,(R Z6788 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z457,(R Z4907 u84 84),(R (R Z7739 u28 28) u52 52),Z457⟩,⟨Z1585,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1585,Z1585⟩,⟨Z2482,(R Z6056 u85 85),Z2482,Z2482⟩,⟨Z3566,Z6923,Z3566,Z3566⟩⟩,⟨⟨(R Z704 u80 80),Z5015,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1790 u43 43),Z5497,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6332 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3780,Z7153,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4200,(R (R (R Z7442 u24 24) u52 52) u80 80),(R u65 Z30 65)⟩,⟨Z1082,(R Z5150 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6592,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z296,(R (R Z4511 u63 63) u127 127),(R Z7632 u52 52),Z296⟩,⟨Z1369,(R Z5299 u117 117),Z1369,Z1369⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3378,(R Z6833 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R (R Z4936 u63 63) u127 127),Z7782,(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨Z1639,(R (R Z5413 u90 90) u117 117),Z1639,Z1639⟩,⟨(R u121 Z2535 121),Z6136,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z6969 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),Z5042,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1848 98),Z5522,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u62 Z2789 62),(R Z6404 u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3828,(R (R Z7204 u24 24) u75 75),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4276 u90 90),(R (R Z7481 u52 52) u80 80),(R u65 Z66 65)⟩,⟨(R Z1127 u85 85),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2052,(R (R Z5701 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6675 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4647 u63 63) u127 127),(R Z7677 u85 85),(R u71 Z328 71)⟩,⟨Z1461,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R u126 Z2377 126),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z6869,Z3443,Z3443⟩⟩,⟨⟨(R Z623 u15 15),Z4958,(R (R Z7838 u52 52) u108 108),(R Z623 u15 15)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5437,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2605 98),(R Z6216 u75 75),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3666,(R Z7020 u52 52),Z3666,Z3666⟩⟩,⟨⟨Z879,(R (R Z5069 u84 84) u117 117),Z879,Z879⟩,⟨Z1888,Z5559,Z1888,Z1888⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6456 u28 28) u85 85),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3866,(R (R Z7276 u52 52) u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4316,(R (R Z7518 u24 24) u108 108),(R Z162 u12 12)⟩,⟨Z1210,(R Z5231 u117 117),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5746 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3208 126),Z6742,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4692 u63 63) u127 127),(R (R Z7716 u24 24) u52 52),(R u71 Z366 71)⟩,⟨(R u126 Z1542 126),(R Z5350 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,Z5996,Z2429,Z2429⟩,⟨Z3503,Z6894,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z4978 u63 63) u127 127),Z657,Z657⟩,⟨(R u98 Z1754 98),Z5467,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3735,(R Z7064 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z926,(R Z5089 u84 84),Z926,Z926⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5586 u63 63) u127 127),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u57 Z2946 57),(R Z6508 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4062,(R Z7337 u85 85),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4160 u84 84),(R (R Z7400 u24 24) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5122 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6564 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z268,(R Z4405 u117 117),(R (R Z7595 u28 28) u52 52),Z268⟩,⟨(R (R Z1311 u28 28) u30 30),Z5271,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5817,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3337,Z6799,Z3337,Z3337⟩⟩,⟨⟨(R Z462 u12 12),(R Z4913 u84 84),(R Z7754 u28 28),(R Z462 u12 12)⟩,⟨(R Z1601 u127 127),(R (R Z5393 u90 90) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6076,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3572,(R (R Z6934 u80 80) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5020 u63 63) u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R u107 Z1799 107),(R (R Z5508 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,(R Z6356 u85 85),Z2735,Z2735⟩,⟨Z3786,Z7162,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4228,(R (R (R Z7449 u28 28) u80 80) u108 108),(R u65 Z34 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2024,(R (R Z5662 u63 63) u127 127),Z2024,Z2024⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6632,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4530,(R (R (R Z7641 u24 24) u52 52) u85 85),(R u7 Z306 7)⟩,⟨(R Z1388 u75 75),(R (R Z5306 u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2316 u46 46),(R (R Z5842 u63 63) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3386,(R Z6838 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108),(R Z4940 u90 90),(R Z7796 u52 52),(R (R (R u76 (R Z594 u75 75) 76) u80 80) u108 108)⟩,⟨(R Z1653 u80 80),Z5419,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2548 121),(R Z6164 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z6983 u24 24),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z840 65),(R Z5047 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1856 98),(R (R Z5531 u63 63) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u126 Z2816 126),Z6416,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3832,(R Z7221 u75 75),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4291 u90 90),(R Z7489 u85 85),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1143 7),(R Z5197 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),Z5712,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3181 62),Z6688,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4669 u63 63) u127 127),(R (R Z7692 u24 24) u28 28),(R u71 Z332 71)⟩,⟨(R Z1472 u30 30),(R Z5332 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),Z5899,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z6877,Z3451,Z3451⟩⟩,⟨⟨Z629,(R Z4962 u117 117),(R (R Z7844 u52 52) u108 108),Z629⟩,⟨(R u65 Z1703 65),Z5446,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z6232 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3677,(R (R Z7032 u52 52) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z887,(R (R Z5074 u84 84) u90 90),Z887,Z887⟩,⟨Z1897,Z5564,Z1897,Z1897⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6470 u85 85),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3875,(R (R Z7295 u80 80) u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4346,(R (R Z7529 u28 28) u52 52),(R u76 Z182 76)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5245,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5761,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3303 126),(R Z6758 u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4708 u63 63) u127 127),(R (R Z7721 u24 24) u52 52),(R u1 Z389 1)⟩,⟨Z1554,(R Z5355 u90 90),Z1554,Z1554⟩,⟨(R u107 Z2438 107),Z6012,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3515,Z6898,Z3515,Z3515⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4985,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1758 98),(R (R Z5472 u63 63) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2663,(R Z6288 u52 52),Z2663,Z2663⟩,⟨Z3741,(R Z7076 u80 80),Z3741,Z3741⟩⟩,⟨⟨Z938,(R Z5096 u84 84),Z938,Z938⟩,⟨(R u98 Z1951 98),Z5596,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2950 121),(R (R Z6517 u24 24) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4076,(R Z7346 u24 24),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4176 u84 84) u117 117),(R (R Z7419 u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z1027,(R Z5128 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6577,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4418 u63 63) u127 127),Z7618,Z287⟩,⟨Z1352,Z5285,Z1352,Z1352⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z5822 u63 63) u127 127),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3353,Z6812,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4917 u84 84) u117 117),(R Z7760 u28 28),(R u76 Z477 76)⟩,⟨(R Z1605 u127 127),(R Z5398 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2507,(R Z6094 u52 52),Z2507,Z2507⟩,⟨Z3593,(R Z6941 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z778,(R Z5032 u117 117),Z778,Z778⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨Z2772,(R Z6364 u28 28),Z2772,Z2772⟩,⟨Z3805,(R Z7174 u75 75),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4250 u63 63) u127 127),(R Z7468 u80 80),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨Z2035,(R (R Z5671 u63 63) u127 127),Z2035,Z2035⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6648 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4576 u117 117),(R Z7654 u85 85),(R u71 Z319 71)⟩,⟨(R Z1392 u75 75),(R Z5315 u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2325,(R Z5848 u117 117),Z2325,Z2325⟩,⟨Z3413,(R Z6843 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z4947 u90 90),Z7824,(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R Z1658 u80 80),Z5424,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2582 u52 52),(R Z6180 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3642,(R (R Z6990 u24 24) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u108 108),(R (R Z5541 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2826 56),Z6428,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3854,(R (R Z7242 u24 24) u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u90 90),(R Z7505 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5206 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),(R (R Z5731 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6710 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4674,(R Z7698 u24 24),(R u7 Z336 7)⟩,⟨Z1496,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1496,Z1496⟩,⟨(R u126 Z2393 126),(R Z5964 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z6885,Z3469,Z3469⟩⟩,⟨⟨Z646,Z4967,(R (R Z7851 u52 52) u108 108),Z646⟩,⟨(R u98 Z1743 98),Z5454,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2646,(R Z6245 u85 85),Z2646,Z2646⟩,⟨Z3710,(R Z7047 u75 75),Z3710,Z3710⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1919,Z5570,Z1919,Z1919⟩,⟨(R u57 Z2938 57),(R (R Z6480 u85 85) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3879,(R (R Z7303 u80 80) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R Z7555 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),Z5251,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z6768 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z7727 u24 24) u108 108),(R u65 Z418 65)⟩,⟨(R Z1574 u15 15),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2459,Z6028,Z2459,Z2459⟩,⟨Z3522,(R (R Z6902 u75 75) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z687,Z4992,Z687,Z687⟩,⟨(R u98 Z1762 98),Z5486,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2695,(R (R Z6304 u80 80) u85 85),Z2695,Z2695⟩,⟨Z3757,Z7101,Z3757,Z3757⟩⟩,⟨⟨Z943,(R Z5102 u84 84),Z943,Z943⟩,⟨(R u98 Z1961 98),(R Z5604 u117 117),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2954 121),(R (R Z6527 u24 24) u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4096,(R Z7356 u28 28),Z4096,Z4096⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39569 ok39569)
