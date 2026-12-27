import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s41375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495776267) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 105557948629050) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 16845176864) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856929895) (lf 972858889278324756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 106507) (lf 8855464059666025971736) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 1117009263874179144) (lf 12416589961) (lf 12416589961)) (node (lf 15906480269) (lf 134702926594110) (lf 15906480269) (lf 15906480269)) (node (lf 974903) (lf 96764002959392) (lf 974903) (lf 974903))) (node (node (lf 3422773267) (lf 810742495758942252) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605713) (lf 1130496974085505032) (lf 35737416605713) (lf 35737416605713)) (node (lf 999917878626533526) (lf 666607513789169672) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293455) (lf 1071961172301643838) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462613) (lf 918833287144243252) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120764056) (lf 1103490770289606676) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 57181383442500) (lf 7305766411889671651336) (lf 57181383442500) (lf 57181383442500)) (lf 3309929))) (node (node (node (lf 1597573) (lf 9150359763266782461976) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 112157300195386) (lf 6644129827) (lf 6644129827)) (node (lf 12027736542807803314182) (lf 1130525563267301412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080995317645164718) (lf 8191246162823429537812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 918820095555379332) (lf 8486313007608072929308) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95669055742114) (lf 9150539935839179931724) (lf 95669055742114) (lf 95669055742114)) (node (lf 14966972615) (lf 1130514569895690302) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 828753601907441700) (lf 2056411) (lf 2056411))) (node (node (lf 46732801155093) (lf 1116987273641410604) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 134699302060040) (lf 16174686381) (lf 16174686381)) (node (lf 14564368537) (lf 7305586267904576503816) (lf 14564368537) (lf 14564368537)) (lf 3178785)) (node (node (lf 50029725442067) (lf 1080962874132480052) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 1130507970141470742) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 999873891047030792) (lf 57731273252903) (lf 57731273252903)) (lf 1116976279532273688))) (node (node (node (lf 2483200005) (lf 1116976278525100056) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 1117019159478976570) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745161) (lf 1130525563401519142) (lf 57730333745161) (lf 57730333745161)) (node (lf 974947) (lf 7010528442413815775254) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 981870486714007580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1117009263874359380) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1103512763743715396) (lf 14295916739) (lf 14295916739)) (node (lf 2105593) (lf 999900283486847014) (lf 2105593) (lf 2105593))) (node (node (lf 99516339626117) (lf 1026915280154820652) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 1103478675124649996) (lf 12148170899) (lf 12148170899)) (node (lf 50033282596890) (lf 1071931485487104008) (lf 50033282596890) (lf 50033282596890)) (lf 3244331)) (node (node (lf 18143888236565) (lf 981890277923356726) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 1130494776270176282) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1071983720075411622) (lf 8781316788803793485836) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060286522))) (node (node (node (lf 319495) (lf 1116976278525247512) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 1026926275271098432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593524939) (lf 1130534359763107882) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056419) (lf 855768595756744730) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 8043735265026314502172) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1117019159479009382) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109380) (lf 1103503968992739416) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178761) (lf 1071961177267748926) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 98963160514612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 1130485979774369812) (lf 34638307680295) (lf 34638307680295)) (node (lf 2105567) (lf 7305676339897124077576) (lf 2105567) (lf 2105567)) (lf 3227975)) (node (node (lf 6375612447) (lf 1026937269984591926) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 138000118136864) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757368004680) (lf 7453376395475658784780) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 126452897726536)))) (node (node (node (node (lf 286727) (lf 702645109585575960) (lf 286727) (lf 286727)) (node (lf 10625473221738958618640) (lf 1026926274868150330) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311429) (lf 1130496975964553252) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211047) (lf 828753600833699860) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 1080947480969691160) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 1117012562409111624) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 138001998348358) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 122058139484192) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 9150395803058917769260) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 138001058430984) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568218308758) (lf 7305577260705321746440) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227925) (lf 972885278631592004) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007063) (lf 8486457135990288580660) (lf 119309428007063) (lf 119309428007063)) (node (lf 32439015923739) (lf 1130525562193559572) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909316706469) (lf 7969876220142187741192) (lf 125909316706469) (lf 125909316706469)) (lf 3309935))) (node (node (node (lf 1335443) (lf 8412526029114077249560) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 1080980466318344250) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1130496976098770982) (lf 15503777987) (lf 15503777987)) (node (lf 1974385) (lf 999880488116797460) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 85765799723036) (lf 139275) (lf 139275)) (node (lf 11678343330) (lf 1035940071595622476) (lf 11678343330) (lf 11678343330)) (node (lf 16174932173) (lf 134702925938750) (lf 16174932173) (lf 16174932173)) (node (lf 2105581) (lf 7231979450987862016036) (lf 2105581) (lf 2105581))) (node (node (lf 83418980732527781374738436) (lf 9150449846254446313516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 1103463281961631756) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 8781325793804024987656) (lf 16711885013) (lf 16711885013)) (lf 3293473)) (node (node (lf 85231410240267290920763402) (lf 4832313398) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12886466718) (lf 1130512368188047382) (lf 12886466718) (lf 12886466718)) (node (lf 65428391780391) (lf 6051198665889813790732) (lf 65428391780391) (lf 65428391780391)) (lf 98965106786356))) (node (node (node (lf 10000343173) (lf 83569997725720) (lf 10000343173) (lf 10000343173)) (node (lf 12148121765) (lf 954868679756546112) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 1130534359494672422) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 864776895194464284) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1035947768177016922) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728659) (lf 1130522267014070342) (lf 1728659) (lf 1728659)) (node (lf 2105537) (lf 7969786166841337839658) (lf 2105537) (lf 2105537))) (node (node (lf 6641530511650192507012) (lf 8855473077860397006892) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557179428) (lf 1103489670241091596) (lf 3557179428) (lf 3557179428)) (node (lf 1126021967331868826) (lf 7453223270889304653832) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211569)) (node (node (lf 15944663597068) (lf 1116998268757737526) (lf 15944663597068) (lf 15944663597068)) (node (lf 1597507) (lf 1130507970409906202) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 855760899175350284) (lf 62129454243941) (lf 62129454243941)) (lf 9060565050))) (node (node (node (lf 1368199) (lf 9150503878454858579992) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 9150620994035402981440) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1103489672657010736) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7969786158045244817434) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 9150539909450900865052) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 1130480481410842632) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070629994644) (lf 1130534362850115672) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293449) (lf 999907981276201030) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 8855301945472603127860) (lf 1253401) (lf 1253401)) (node (lf 65425170161687) (lf 1103472078591655956) (lf 65425170161687) (lf 65425170161687)) (node (lf 6913040483) (lf 7453277314084833198088) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 4228112407) (lf 1035947767908483126) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 138001460477984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 60480320979018) (lf 675621310113693716) (lf 60480320979018) (lf 60480320979018)) (lf 136347495497739)))) (node (node (node (node (lf 548875) (lf 8486204919017992585240) (lf 548875) (lf 548875)) (node (lf 10625612834976674545680) (lf 1116998268757737530) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1026932878448541828) (lf 138001058660388) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960527) (lf 972878684514615316) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 774704902646890524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 1117018059967332424) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 138003608961118) (lf 7449862223) (lf 7449862223)) (node (lf 8121139304) (lf 891820483057057824) (lf 8121139304) (lf 8121139304))) (node (node (lf 14161207443) (lf 94565113970732) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333661712) (lf 1130511267736879112) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426865689) (lf 666607518621007880) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 972886378143219782) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007049) (lf 981883681927544884) (lf 119309428007049) (lf 119309428007049)) (node (lf 32438948806682) (lf 1130488178931875862) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099004218327990436) (lf 7969885227341442498568) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3219847))) (node (node (node (lf 1089541) (lf 9150395792063801491480) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 119853881704506) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 1130507971215212582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584202800) (lf 101165136347158) (lf 7584202800) (lf 7584202800))) (node (node (lf 647185) (lf 1026906483658768412) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 9150566961834990714964) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174915729) (lf 1130512371275055172) (lf 16174915729) (lf 16174915729)) (node (lf 7986864191) (lf 828755801064947750) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516339626131) (lf 1116987273641525292) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 1130488178260787212) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 828747002958528520) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 120407194837147) (lf 125351036928054) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 1103503964563554326) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (lf 4832280583))) (node (node (node (lf 11074117765) (lf 8043645190834743672856) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 1116998268757803072) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1130507971483648042) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 8191237156723686408214) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 954848888547246108) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 9150666044325327929434) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 138001997692998) (lf 48933972369429) (lf 48933972369429)) (node (lf 3219847) (lf 7231979454286396899370) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957683957892) (lf 9150666019036560490540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 1103492968776024076) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087631) (lf 6272640657369000624136) (lf 6376087631) (lf 6376087631)) (lf 3244351)) (node (node (lf 10537353364) (lf 125351037042742) (lf 10537353364) (lf 10537353364)) (node (lf 5570617411) (lf 1130512368456482842) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243913) (lf 7969759128750899150860) (lf 62129454243913) (lf 62129454243913)) (lf 105562176553024))) (node (node (node (lf 9739988966106397196292) (lf 954846691000483864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 954875276826345544) (lf 12416508069) (lf 12416508069)) (node (lf 5167939596) (lf 1130514568956166192) (lf 5167939596) (lf 5167939596)) (node (lf 2007269) (lf 882790196339834906) (lf 2007269) (lf 2007269))) (node (node (lf 1450129) (lf 8486529180390187106332) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 1130485978969063432) (lf 12819226795) (lf 12819226795)) (node (lf 16577667271) (lf 134706147213416) (lf 16577667271) (lf 16577667271)) (node (lf 3244301) (lf 118759604682840) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 981883680853655604) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526453) (lf 1130496974890811412) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 882806691161735176) (lf 15369789635) (lf 15369789635)) (lf 3227993)) (node (node (lf 12819095707) (lf 125351439925302) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 138001997414432) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 675621314945531924) (lf 16175177957) (lf 16175177957)) (lf 1035947770123173978)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194189957278826520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 126450682888250) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1130512369127571492) (lf 1630279) (lf 1630279)) (node (lf 132507192058063) (lf 7305793440084505690132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 131948912394312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 138004682702958) (lf 1958095) (lf 1958095)) (node (lf 1153058410315284664) (lf 108858631045152) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220629) (lf 94562832302124) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 1130514566271811592) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248486395928) (lf 6272568599774962565128) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162395)) (node (node (lf 972878684850651272) (lf 8855464075059188760628) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592315) (lf 1130496975025029142) (lf 4362592315) (lf 4362592315)) (node (lf 57731273482279) (lf 7969903241739952013320) (lf 57731273482279) (lf 57731273482279)) (lf 981868290710913048))) (node (node (node (lf 4630585349) (lf 954846689523843096) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 1080989262411497530) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 1130512369261789222) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194289) (lf 82470351667222) (lf 16175194289) (lf 16175194289))) (node (node (lf 647175) (lf 1116978477548355612) (lf 647175) (lf 647175)) (node (lf 97318390292621) (lf 1035944469642133588) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130522266879852612) (lf 6107603027) (lf 6107603027)) (node (lf 7919747134) (lf 882806693175001126) (lf 7919747134) (lf 7919747134))) (node (node (lf 117108525703317) (lf 8486484153190006341676) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 1130493675819008012) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 882780298318970888) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 119857371906203) (lf 136347495383094) (lf 119857371906203) (lf 119857371906203)) (node (lf 4362584096) (lf 1130534358420930582) (lf 4362584096) (lf 4362584096)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191)) (lf 136347495350279))) (node (node (node (lf 13221798021) (lf 1026904284635660312) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8855392024062220468288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1103500667370799146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 909809595080851478) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 85769021095964) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1080989262411546724) (lf 7449485359) (lf 7449485359)) (node (lf 46734747664404) (lf 1130525565817438282) (lf 46734747664404) (lf 46734747664404)) (node (lf 3285391) (lf 909831590682116158) (lf 3285391) (lf 3285391))) (node (node (lf 10256524826167014998022) (lf 1080962874132054068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319124) (lf 1130525561656688652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (lf 3227973)) (node (node (lf 1302559) (lf 136347495497782) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 137999044902938) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 855760901994168332) (lf 66527500738633) (lf 66527500738633)) (lf 116553870278663))) (node (node (node (lf 9740205143287027277830) (lf 8855419023669752184856) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 1026937269984591944) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871749) (lf 1130525564072607792) (lf 130305886871749) (lf 130305886871749)) (node (lf 991351) (lf 891802890870751264) (lf 991351) (lf 991351))) (node (node (lf 5570207763) (lf 8855473069064303984668) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 1103472077786349576) (lf 16040583343) (lf 16040583343)) (node (lf 16577716423) (lf 7453115184498247565320) (lf 16577716423) (lf 16577716423)) (node (lf 3162383) (lf 882809987549134910) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233365) (lf 1080962874132201524) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526425) (lf 138001058529300) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 999900281473581064) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 14966841503) (lf 1080990361923141686) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 138003205521440) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676909) (lf 855765297221861396) (lf 15906676909) (lf 15906676909)) (lf 1117018059967332363))))) (node (node (node (node (node (lf 155653) (lf 1117024657037197323) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 918839882200645690) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377182403) (lf 138004682096672) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211051) (lf 999880487445200916) (lf 7584211051) (lf 7584211051))) (node (node (lf 221195) (lf 9150611964845915668504) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 1026940568519524424) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062962225558880396) (lf 138001461477438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 104465953177632) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 8412526040109193527340) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 1103478674856214536) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568621060246) (lf 828743704423596040) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3326223) (lf 7969885260326791331908) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507029) (lf 9150503893848021368884) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576115755) (lf 1130512368053829652) (lf 34638576115755) (lf 34638576115755)) (node (lf 57181383442468) (lf 7969849198544423469064) (lf 57181383442468) (lf 57181383442468)) (lf 3342697))) (node (node (node (lf 1204359) (lf 810731500642664472) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 1117004865827602490) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 134701181108260) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131957436039342) (lf 891794097059708948) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 918828891648401540) (lf 810733701947621404) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95669055742114) (lf 9150566957436944203852) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 1103500668712976446) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 7969759141945038684196) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 864785691287486508) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 137997836943368) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040025) (lf 7453160220494521352200) (lf 2040025) (lf 2040025)) (lf 3211553)) (node (node (lf 50031738724379) (lf 1116991671688314932) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 1103489670912180246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808365607) (lf 5534689831825006821388) (lf 61029808365607) (lf 61029808365607)) (lf 864776894657298439))) (node (node (node (lf 4630683653) (lf 864774695634288664) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 131948912394298) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 134701315325990) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7305703369191469744150) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 85769020981276) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 9150666041026793046100) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 1130534361507938372) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 101166210678822) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525670533) (lf 8855464070661142249516) (lf 117108525670533) (lf 117108525670533)) (node (lf 98968060313746) (lf 1130500272888872972) (lf 98968060313746) (lf 98968060313746)) (node (lf 122610245066907) (lf 6125057697579801018376) (lf 122610245066907) (lf 122610245066907)) (lf 3260715)) (node (node (lf 18143888236557) (lf 1026926274868150326) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441922744) (lf 1130496975293464602) (lf 140750441922744) (lf 140750441922744)) (node (lf 1108012517094375590) (lf 675616916899020812) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 119855827861562))) (node (node (node (lf 581639) (lf 8412634115505134338072) (lf 581639) (lf 581639)) (node (lf 10847144912192639614982) (lf 9150611986836148224064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119860459299010) (lf 134702523875376) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056403) (lf 891797393312579610) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 8412670146501176623132) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 9150666050922397696102) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 134704670769240) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211529) (lf 891820490707484740) (lf 3211529) (lf 3211529))) (node (node (lf 10268893331) (lf 1116991671687921716) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680279) (lf 1130488178797658132) (lf 34638307680279) (lf 34638307680279)) (node (lf 2105561) (lf 7969759126551875895304) (lf 2105561) (lf 2105561)) (lf 3260743)) (node (node (lf 2080595991) (lf 1035944469373550646) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 138000520839200) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 891789699013197836) (lf 61030076801099) (lf 61030076801099)) (lf 131950455947336)))) (node (node (node (node (lf 548871) (lf 7822122132363240767512) (lf 548871) (lf 548871)) (node (lf 10625612834976808796184) (lf 1035933474257109050) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125908377182341) (lf 1103478676735262756) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584211023) (lf 7453250299084138692628) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740152582149) (lf 1116976278525526040) (lf 24740152582149) (lf 24740152582149)) (node (lf 101166882275464) (lf 1035953265466703944) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 134703731900490) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 12348882976) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 864785690750533676) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 1103486371437723656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 7453151213295266594824) (lf 1777753) (lf 1777753)) (node (lf 3326229) (lf 999906876395864132) (lf 3326229) (lf 3326229))) (node (node (lf 101715094446217) (lf 954862084163272756) (lf 101715094446217) (lf 101715094446217)) (node (lf 34088820293674) (lf 134700107366420) (lf 34088820293674) (lf 34088820293674)) (node (lf 130307497435301) (lf 8191237149027105013768) (lf 130307497435301) (lf 130307497435301)) (lf 3342703))) (node (node (node (lf 1597587) (lf 8486313005409049673752) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1117009263874179130) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1130500274633703462) (lf 15503843527) (lf 15503843527)) (node (lf 62129856913457) (lf 828747003898052630) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139271) (lf 864776894657511452) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 8855473095452583051340) (lf 1417261) (lf 1417261)) (node (lf 1974479) (lf 138001460822078) (lf 1974479) (lf 1974479)) (node (lf 2007277) (lf 8781505953182282924068) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657363) (lf 954857684640268332) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817457) (lf 1130484879725854732) (lf 16174817457) (lf 16174817457)) (node (lf 14564368537) (lf 6051225685288554807304) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 85232590831888008332066826) (lf 112155286782006) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 1130514567211335702) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (lf 98965107064884))) (node (node (node (lf 11074084997) (lf 1080947480969297944) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 1026926274868215872) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 1103478677137915946) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 101165136936982) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 8043645193033766928412) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 8855473103149164445786) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569923) (lf 1103503967784779846) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 855785095679164458) (lf 3162371) (lf 3162371))) (node (node (lf 7822122132367603810436) (lf 9150620983040286703660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557179412) (lf 1130511268005314572) (lf 3557179412) (lf 3557179412)) (node (lf 1126021967331803290) (lf 7969732104954111623176) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244337)) (node (node (lf 17594132365324) (lf 112155286896694) (lf 17594132365324) (lf 17594132365324)) (node (lf 4765294659) (lf 1103489671180615706) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 891789696731185164) (lf 66527500755045) (lf 66527500755045)) (lf 7114014731))) (node (node (node (lf 1630343) (lf 8043735262827291246616) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 1080969471202246720) (lf 15503581351) (lf 15503581351)) (node (lf 5167988804) (lf 1130511270421233712) (lf 5167988804) (lf 5167988804)) (node (lf 1728691) (lf 792718203792261146) (lf 1728691) (lf 1728691))) (node (node (lf 1187981) (lf 8486484144393913319452) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 1103463281693196296) (lf 12819243183) (lf 12819243183)) (node (lf 14564352199) (lf 134705073422430) (lf 14564352199) (lf 14564352199)) (node (lf 3326217) (lf 108864000032838) (lf 3326217) (lf 3326217))) (node (node (lf 18143619768341) (lf 9150449850652492824628) (lf 18143619768341) (lf 18143619768341)) (node (lf 531458844581576742) (lf 1130493676355878932) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 7181475939) (lf 7969786148149640167432) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 6375596055) (lf 119853881704502) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 134703328296992) (lf 1613893) (lf 1613893)) (node (lf 60480320978986) (lf 828744804740546580) (lf 60480320978986) (lf 60480320978986)) (lf 954875280248963148)))) (node (node (node (node (lf 286739) (lf 8855139800492854706200) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 116553870278714) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1130507971080994852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927759) (lf 101165002719252) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 8043555121041219354652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 126450951569480) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695947) (lf 16443179112) (lf 1695947) (lf 1695947)) (node (lf 8121139288) (lf 999906875724562464) (lf 8121139288) (lf 8121139288))) (node (node (lf 12013756563) (lf 1080958476085542956) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1103490769484300296) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 5682272789415183171592) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277079) (lf 999907975907491910) (lf 3277079) (lf 3277079))) (node (node (lf 972861642219094152) (lf 9150566944242804670516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 137998775877654) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 8191246156226359771144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 702645113813434392))) (node (node (node (lf 872488965) (lf 83566776467480) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1080983764853276730) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 1103489671985922086) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584153648) (lf 882787994900365334) (lf 7584153648) (lf 7584153648))) (node (node (lf 385035) (lf 1035913683047727132) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 8486529211176512684116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974417) (lf 1103492972534120516) (lf 1974417) (lf 1974417)) (node (lf 7986733119) (lf 828759099599880230) (lf 7986733119) (lf 7986733119))) (node (node (lf 117108525670547) (lf 8486457131592242069548) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 134699569905676) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905995) (lf 7305604282303086018568) (lf 52232909905995) (lf 52232909905995)) (lf 3211559)) (node (node (lf 120407060603027) (lf 126450682773558) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 1130525562327777302) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (lf 9060286518))) (node (node (node (lf 13221601413) (lf 8855301930079440338968) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 9150503900445091135552) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 1130511270018580522) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 882787997316579350) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 981870486714122268) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 1035953265735155812) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1103512763877933126) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957885309060) (lf 98960878780468) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 1130514566540247052) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576312102422429726) (lf 6494001586253917896712) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3277119)) (node (node (lf 10537353356) (lf 126450682888246) (lf 10537353356) (lf 10537353356)) (node (lf 5570650179) (lf 1130514567479771162) (lf 5570650179) (lf 5570650179)) (node (lf 66527500755017) (lf 7969786150348663422988) (lf 66527500755017) (lf 66527500755017)) (lf 105560230330375))) (node (node (node (lf 79791760533807327459983364) (lf 8855392002071987912728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 1035940071326974024) (lf 11208532105) (lf 11208532105)) (node (lf 13758980293) (lf 1103500667773452336) (lf 13758980293) (lf 13758980293)) (node (lf 2007253) (lf 7969885237237047148570) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 8855464061865049227292) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 1130488177992351752) (lf 16040452267) (lf 16040452267)) (node (lf 14564253847) (lf 138004682096744) (lf 14564253847) (lf 14564253847)) (node (lf 3260685) (lf 130854232637544) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233367) (lf 1026919677798449204) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288703129) (lf 1103478675661520916) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789603) (lf 891813890416492552) (lf 15369789603) (lf 15369789603)) (lf 3277145)) (node (node (lf 14966579355) (lf 1080989262411497526) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 134703730999328) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 693635708623208468) (lf 16175177933) (lf 16175177933)) (lf 119853881704455)))) (node (node (node (node (lf 1106053) (lf 8412490000317058220056) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 131948912115770) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 1130514568150859812) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192058031) (lf 882786897804951572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 810733699665920028) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 136347495776328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 1103489673596534846) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 111057654333472) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004465171) (lf 981879282807029804) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174686383) (lf 1103500665089097736) (lf 16174686383) (lf 16174686383)) (node (lf 12691900403601361141784) (lf 6493929528659879837704) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195163)) (node (node (lf 1269787) (lf 9150611980239078457396) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 1130500273559961622) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616135) (lf 909801898499457032) (lf 61029942616135) (lf 61029942616135)) (lf 1026904286984699928))) (node (node (node (lf 1409392645) (lf 1026904284635512856) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 1117018059967332410) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 1130514568285077542) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177905) (lf 1071939182068498454) (lf 16175177905) (lf 16175177905))) (node (node (lf 385055) (lf 864776894657544220) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8855473099850629562452) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 1103503967650562116) (lf 5704933395) (lf 5704933395)) (node (lf 7919616062) (lf 891813892429758502) (lf 7919616062) (lf 7919616062))) (node (node (lf 99516071190661) (lf 981879283881033772) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 1130494775330652172) (lf 3959873587) (lf 3959873587)) (node (lf 51683154083914) (lf 891787497707929608) (lf 51683154083914) (lf 51683154083914)) (lf 3326247)) (node (node (lf 119857237680274) (lf 105557948629046) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115691389105) (lf 134700509429786) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 7969660049559096819724) (lf 135805189808295) (lf 135805189808295)) (lf 136347495350283))) (node (node (node (lf 1105927) (lf 1035911484024619032) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 9150539929242110165056) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1130522265135022122) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 972859989864153110) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1080949679992668188) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1117018059967381604) (lf 3154468903) (lf 3154468903)) (node (lf 48384216432660) (lf 134703731245130) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293443) (lf 972881985465417790) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856673923090) (lf 1116991671687888948) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 9002839869819446395028) (lf 134699570495500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827023) (lf 747672311913824264) (lf 1827023) (lf 1827023)) (lf 3342661)) (node (node (lf 2214846491) (lf 1026932871938015286) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1130534358689366042) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642313) (lf 8781505939988143390732) (lf 66528037642313) (lf 66528037642313)) (lf 116557292929096))) (node (node (node (lf 10268778629) (lf 9150566928849641881624) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 1035944469373550664) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 134701986414640) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 101166210138144) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 1130493675550572552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966907031) (lf 7969624018563054534664) (lf 14966907031) (lf 14966907031)) (node (lf 3211535) (lf 891817186803892286) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 1116991671688036404) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711688377) (lf 1103486372243030036) (lf 16711688377) (lf 16711688377)) (node (lf 57731139264581) (lf 101164197412872) (lf 57731139264581) (lf 57731139264581)) (lf 3318163)) (node (node (lf 999903581552459926) (lf 1117019159478976566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926090784102505085681668) (lf 134705073340448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906480301) (lf 882786895388737556) (lf 15906480301) (lf 15906480301)) (lf 1080990361923141643))))) (node (node (node (node (node (lf 286725) (lf 6641530511643681980440) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 954868679756480570) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929871) (lf 81370840039444) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 8855473066865280729112) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 1035947767908483144) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 134703329247300) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 108863999754272) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 8486313016404165951532) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 1130500272620437512) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108004269683425430) (lf 7010429355525432049672) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178773) (lf 8191246189211708604484) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462601) (lf 8043735278220454035508) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115739) (lf 1130514567077117972) (lf 34638576115739) (lf 34638576115739)) (node (lf 55531914428452) (lf 855758702970912776) (lf 55531914428452) (lf 55531914428452)) (lf 3244399))) (node (node (node (lf 1335431) (lf 7822230218754297856024) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 1026937269984591930) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 137999715991588) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080995317645164718) (lf 7969903248337021779988) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 918828892453732493) (lf 8855247889082935050268) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11678351531) (lf 8486529206778466173004) (lf 11678351531) (lf 11678351531)) (node (lf 16040845519) (lf 1130522266477199422) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 7969786163542802956324) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122309) (lf 8043645201829859950636) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607917) (lf 1103512759717183496) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777817) (lf 7969669054559328321544) (lf 1777817) (lf 1777817)) (lf 3244321)) (node (node (lf 50031738740763) (lf 9150666023434607001652) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935485086) (lf 1130511268676403222) (lf 105565935485086) (lf 105565935485086)) (node (lf 56631493189671) (lf 5682263784414951669772) (lf 56631493189671) (lf 56631493189671)) (lf 94567060275244))) (node (node (node (lf 4630814725) (lf 83567716024344) (lf 4630814725) (lf 4630814725)) (node (lf 15369281699) (lf 136347495776314) (lf 15369281699) (lf 15369281699)) (node (lf 50033081294923) (lf 137999850209318) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 7969786155846221561878) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 1080949679992553500) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 8855464095949909688410) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794259) (lf 1130514570432561222) (lf 1794259) (lf 1794259)) (node (lf 2105585) (lf 1071957877524906022) (lf 2105585) (lf 2105585))) (node (node (lf 117110136348821) (lf 9150611975841031946284) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 134702523580428) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 6272631650169745866760) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 15944730714125) (lf 1035933474257109046) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750441922736) (lf 1130500273828397082) (lf 140750441922736) (lf 140750441922736)) (node (lf 1108016365720617126) (lf 7010456379322219577356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 126450682773515))) (node (node (node (lf 1122439) (lf 8486421091800106762264) (lf 1122439) (lf 1122439)) (node (lf 10847144912193109417990) (lf 1035933474525855808) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860593516738) (lf 138001058758704) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056371) (lf 972862187813208090) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 8486457122796149047324) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 1117024657037197418) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 138003205652568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 107764488405060) (lf 3227913) (lf 3227913))) (node (node (lf 10671562903) (lf 864790089333997620) (lf 10671562903) (lf 10671562903)) (node (lf 34638307581975) (lf 134700106776596) (lf 34638307581975) (lf 34638307581975)) (node (lf 17181688024) (lf 765686710423339016) (lf 17181688024) (lf 17181688024)) (lf 3293511)) (node (node (lf 4228112411) (lf 1080980466318344246) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 16443179040) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 7969903243938975268876) (lf 61030076604459) (lf 61030076604459)) (lf 136347495497735)))) (node (node (node (node (lf 155659) (lf 8043483061248158040088) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 105560230330426) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964839618) (lf 1130500274499485732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960551) (lf 7453277320681902964756) (lf 7449960551) (lf 7449960551))) (node (node (lf 42334217805837) (lf 9150666008041444212760) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882259080) (lf 125351439925320) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 138002266783818) (lf 6375989319) (lf 6375989319)) (node (lf 66528440295513) (lf 882809985133166624) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403111059) (lf 94562832269356) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 1130507969201946632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865737) (lf 7969660047360073564168) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 1071964470836527172) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 8855392017465150701620) (lf 119307280490633) (lf 119307280490633)) (node (lf 34088820293658) (lf 137998642249748) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099008066820260036) (lf 882780300735184904) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3252619))) (node (node (node (lf 1597603) (lf 810731502924365848) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 1026940568519524410) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 134702523793446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584202856) (lf 7969687076654419230742) (lf 7584202856) (lf 7584202856))) (node (node (lf 253969) (lf 85766739247132) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 1117004865827848268) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974477) (lf 1130534361105285182) (lf 1974477) (lf 1974477)) (node (lf 140754267570412) (lf 8191246171619522560036) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 99516071190675) (lf 1035922479140896812) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 1130485979237498892) (lf 16174686353) (lf 16174686353)) (node (lf 136903762026649) (lf 6272586614173472079880) (lf 136903762026649) (lf 136903762026649)) (lf 3195173)) (node (node (lf 85232590957989897477251082) (lf 116553870164022) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935485086) (lf 1103500666028621846) (lf 105565935485086) (lf 105565935485086)) (node (lf 65427854647335) (lf 6272559594774731063308) (lf 65427854647335) (lf 65427854647335)) (lf 3892756487))) (node (node (node (lf 13221568645) (lf 1116976278525132824) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 1035933474257174592) (lf 12148056197) (lf 12148056197)) (node (lf 58829174300739) (lf 1130500274902138922) (lf 58829174300739) (lf 58829174300739)) (node (lf 64877763379250) (lf 855766399552307222) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433735) (lf 864776897476165660) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 1080983764853407834) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569875) (lf 1130525565549002822) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 101166479114282) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309074) (lf 1080958476085968940) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140413874196) (lf 1103490769752735756) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126020317460381850) (lf 738665112659066888) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260721)) (node (node (lf 86322065875085) (lf 116553870278710) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130511268944838682) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 7969732107153134878732) (lf 57731273498697) (lf 57731273498697)) (lf 136347495383047))) (node (node (node (lf 1122313) (lf 8412670144302153367576) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 1116998268758081600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167988748) (lf 1103490772168654896) (lf 5167988748) (lf 5167988748)) (node (lf 9224480056518695862450) (lf 855785094605422618) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 981870487788011548) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1130484879457419272) (lf 16040468655) (lf 16040468655)) (node (lf 14967054535) (lf 138003608305758) (lf 14967054535) (lf 14967054535)) (node (lf 3178765) (lf 1071965575314260038) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 918833285130944564) (lf 13745439023113) (lf 13745439023113)) (node (lf 531458844581576726) (lf 1130494775867523092) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 7181492323) (lf 792708308187611144) (lf 7181492323) (lf 7181492323)) (lf 3260747)) (node (node (lf 6375858207) (lf 1117012562409111606) (lf 6375858207) (lf 6375858207)) (node (lf 42336097181763) (lf 138001863180320) (lf 42336097181763) (lf 42336097181763)) (node (lf 60480320782378) (lf 7453160227091591118868) (lf 60480320782378) (lf 60480320782378)) (lf 1026932874287022156)))) (node (node (node (node (lf 548883) (lf 9150287705672744402968) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 119852807815226) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1130511269615927332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927727) (lf 7231979442191768993812) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136196747268) (lf 8486276978811053899804) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 1080990361923141704) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695943) (lf 16845832296) (lf 1695943) (lf 1695943)) (node (lf 8121024600) (lf 107759119400992) (lf 8121024600) (lf 8121024600))) (node (node (lf 14161240211) (lf 1116987273641377836) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1130512367248523272) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549287205720621080) (lf 675614713043927048) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3293463) (lf 999917871512141912) (lf 3293463) (lf 3293463))) (node (node (lf 972878684850667668) (lf 8486529193584326639668) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356244535) (lf 1130493676490096662) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820014244) (lf 891787499989942280) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 83571943997464))) (node (node (node (lf 1409359877) (lf 864774695634255896) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1117012562409111610) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 1130511269750145062) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194349) (lf 891795194289324054) (lf 16175194349) (lf 16175194349))) (node (node (lf 647179) (lf 85769020948508) (lf 647179) (lf 647179)) (node (lf 26391299309604) (lf 8855464092651374805076) (lf 26391299309604) (lf 26391299309604)) (node (lf 131955221430416) (lf 1130514570298343492) (lf 131955221430416) (lf 131955221430416)) (node (lf 7449862207) (lf 8781442903887011250214) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136283283) (lf 8855392013067104190508) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 137998104789004) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 7969687068957837836296) (lf 52232909905947) (lf 52232909905947)) (lf 3227943)) (node (node (lf 86871888846994) (lf 7114014774) (lf 86871888846994) (lf 86871888846994)) (node (lf 35738289045536) (lf 134700241584150) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383)) (lf 4832280587))) (node (node (node (lf 11074183301) (lf 9150449835259330035736) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 8412670166292385923136) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 1130512369530224682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 8191246163922941165590) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 1026906483658915868) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8855473108646722584676) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547396) (lf 1130534361642156102) (lf 48384216547396) (lf 48384216547396)) (node (lf 3252619) (lf 882809992917844030) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 1035926877187260468) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1103500665357533196) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827035) (lf 828753600028393480) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 86321998758028) (lf 7114129462) (lf 86321998758028) (lf 86321998758028)) (node (lf 6644392003) (lf 1130522264061280282) (lf 6644392003) (lf 6644392003)) (node (lf 66528037642341) (lf 792710507210866700) (lf 66528037642341) (lf 66528037642341)) (lf 1080969471201902599))) (node (node (node (lf 9740205138888510980100) (lf 9150539907251877609496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 1080976068271767624) (lf 12416589991) (lf 12416589991)) (node (lf 15906480331) (lf 1130522265537675312) (lf 15906480331) (lf 15906480331)) (node (lf 2007221) (lf 891797395594592282) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 134699301470216) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 5460866824533992112136) (lf 14967005383) (lf 14967005383)) (node (lf 3293453) (lf 7305793463174249873470) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 1035926877187407924) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 1130500273425743892) (lf 12416622745) (lf 12416622745)) (node (lf 15504007363) (lf 909828288926007304) (lf 15504007363) (lf 15504007363)) (lf 3342681)) (node (node (lf 12819095703) (lf 1117018059967332406) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 138002265882656) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 7010456383720266088468) (lf 16175177901) (lf 16175177901)) (lf 119855827992666)))) (node (node (node (node (lf 1204357) (lf 8486276976612030644248) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 136347495497786) (lf 6644097059) (lf 6644097059)) (node (lf 12027628456416746422278) (lf 1103500666968145956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131957436235982) (lf 7453376399873705295892) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112711552966797) (lf 8043591149838238384156) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267570048622602) (lf 1117024657037197384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1130511271360757822) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 118754235842592) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004497941) (lf 1035922479140782124) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 1130522262853320712) (lf 12953460909) (lf 12953460909)) (node (lf 1777877) (lf 828744803935240200) (lf 1777877) (lf 1777877)) (lf 3244315)) (node (node (lf 50029859676187) (lf 8855473082258443518004) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592311) (lf 134702523662358) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616103) (lf 972852293282758664) (lf 61029942616103) (lf 61029942616103)) (lf 1035911486239457304))) (node (node (node (lf 2483134469) (lf 1035911484024471576) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 126450951569466) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 1103500667102363686) (lf 48933166948361) (lf 48933166948361)) (node (lf 17248952497) (lf 7969732112650693017622) (lf 17248952497) (lf 17248952497))) (node (node (lf 647199) (lf 85766739279900) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 9150621005030519259220) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 1130525565414785092) (lf 1745107) (lf 1745107)) (node (lf 7382745150) (lf 909828290939273254) (lf 7382745150) (lf 7382745150))) (node (node (lf 117108257235077) (lf 9150566939844758159404) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840787) (lf 1103475376589717516) (lf 3959840787) (lf 3959840787)) (node (lf 51683154083866) (lf 972852292208558088) (lf 51683154083866) (lf 51683154083866)) (lf 3162411)) (node (node (lf 119857371898002) (lf 918839882200645686) (lf 119857371898002) (lf 119857371898002)) (node (lf 141300197695665) (lf 137999044313114) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720846534) (lf 8191020978444014092300) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 105557411708935))) (node (node (node (lf 73735) (lf 83569997840408) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 8855419045659984740416) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982156300482) (lf 1130525563669954602) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 8781623039076013375510) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1116978477548503068) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 9150666049822886068324) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 138002266128458) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163))) (node (node (lf 10256632912558071889926) (lf 98960878813236) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1098977826827436180) (lf 137998105378828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826975) (lf 6494019600652427411464) (lf 1826975) (lf 1826975)) (lf 3162439)) (node (node (lf 2214846487) (lf 1080976068271767606) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 137999715434528) (lf 15235326147) (lf 15235326147)) (node (lf 13282196226605860044900) (lf 7305793435686459179020) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 125353386082376))) (node (node (node (lf 10268844169) (lf 8486529178191163850776) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 116555346772040) (lf 11879620745) (lf 11879620745)) (node (lf 15906480325) (lf 138000521297968) (lf 15906480325) (lf 15906480325)) (node (lf 8121147447) (lf 891803990382395424) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 1116978477548781596) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 1103473177297993736) (lf 1450033) (lf 1450033)) (node (lf 16577519767) (lf 5534689829625983565832) (lf 16577519767) (lf 16577519767)) (node (lf 3244303) (lf 909831585313407038) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233353) (lf 8412634130898297126964) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184537) (lf 1130507970007253012) (lf 136902151184537) (lf 136902151184537)) (node (lf 57731139264549) (lf 1071957875511640072) (lf 57731139264549) (lf 57731139264549)) (lf 3178857)) (node (node (lf 35736342749213) (lf 136347495776310) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 138003608223776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080994217999302828) (lf 891794094777696276) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 548869) (lf 702645108646051864) (lf 548869) (lf 548869)) (node (lf 87045020344130017658339344) (lf 981890277923356730) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 1103475378200330276) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929839) (lf 7453223277486374420500) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 9150620972045170425880) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 1080983764853276744) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 134703463465030) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 118759604551712) (lf 2040055) (lf 2040055))) (node (node (lf 10403094675) (lf 810742498040643628) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 134702523547656) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568620961942) (lf 7231790284410349322248) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3195157) (lf 891820485338775620) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 8412670159695316156468) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 1103500665894404116) (lf 34638576050203) (lf 34638576050203)) (node (lf 57181383196708) (lf 7305793433487435923464) (lf 57181383196708) (lf 57181383196708)) (lf 3285391))) (node (node (node (lf 1597575) (lf 8043591147639215128600) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 1035944469373550650) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 1130534359360454692) (lf 13893165251) (lf 13893165251)) (node (lf 131407076245678) (lf 972858890352525332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918828892453707908) (lf 9150395794262824747036) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11544125602) (lf 9150611993433217990732) (lf 11544125602) (lf 11544125602)) (node (lf 1695949) (lf 1130525565012131902) (lf 1695949) (lf 1695949)) (node (lf 2105589) (lf 101166076461092) (lf 2105589) (lf 2105589))) (node (node (lf 83417800140907063963435012) (lf 864785693569187884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 1130534357481406472) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711884953) (lf 675614717875765256) (lf 16711884953) (lf 16711884953)) (lf 3277089)) (node (node (lf 50031738707987) (lf 105557411708982) (lf 50031738707987) (lf 50031738707987)) (node (lf 12886466734) (lf 1103490770423824406) (lf 12886466734) (lf 12886466734)) (node (lf 65428391780423) (lf 666609712812425228) (lf 65428391780423) (lf 65428391780423)) (lf 1116987273641295879))) (node (node (node (lf 9463472261) (lf 981868287690752024) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 1117024657037197370) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 1103512761730449446) (lf 58829174317131) (lf 58829174317131)) (node (lf 811091) (lf 855785094336987158) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 1116978477548388380) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 9150612001129799385178) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728707) (lf 1103500669249847366) (lf 1728707) (lf 1728707)) (node (lf 17248952513) (lf 7231979452087373643814) (lf 17248952513) (lf 17248952513))) (node (node (lf 117110136283269) (lf 1035922479409578028) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 1130507969470382092) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126021967331868874) (lf 7305649318299359805448) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3178801)) (node (node (lf 18143888187405) (lf 105560230330422) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441873584) (lf 138001058578458) (lf 140750441873584) (lf 140750441873584)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 7114014727))) (node (node (node (lf 1237127) (lf 8855355973274968883224) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8855473088855513284672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1130507971886301232) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 828753601236353050) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 8855392004271011168284) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 1103458883646619656) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 1103512765085892696) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 972886383511928902) (lf 3260681) (lf 3260681))) (node (node (lf 711652314142883974) (lf 864790091615698996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 65425170161703) (lf 137998641659924) (lf 65425170161703) (lf 65425170161703)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 6375596059) (lf 1117009263874179126) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 16845832224) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 909804097522712588) (lf 58830516477995) (lf 58830516477995)) (lf 136348502523976)))) (node (node (node (node (lf 286731) (lf 8412417942723020161048) (lf 286731) (lf 286731)) (node (lf 10625612834976808763408) (lf 1080969471201902650) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 954875284410613892) (lf 134702523777060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833871) (lf 855785094202769428) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 80999653353768227677749252) (lf 774704901707366428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1080989262411497544) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 134704671424600) (lf 7449731143) (lf 7449731143)) (node (lf 66528373178456) (lf 104460584468512) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12013723795) (lf 1026915279751790636) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1103489669972656136) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972287513) (lf 8191020976244990836744) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211543) (lf 8191327255104513048646) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007061) (lf 9150539922645040398388) (lf 119309428007061) (lf 119309428007061)) (node (lf 34088820228122) (lf 1130534358286712852) (lf 34088820228122) (lf 34088820228122)) (node (lf 1099008066820260004) (lf 7453376393276635529224) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 8855247886883911794712) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235080355) (lf 1035947767908483130) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 138001058676774) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129789796400) (lf 693636812966674454) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 385041) (lf 981870486713974812) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 9150666036628746534988) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679505) (lf 1103490773510832196) (lf 1679505) (lf 1679505)) (node (lf 7986864223) (lf 891802893152731172) (lf 7986864223) (lf 7986864223))) (node (node (lf 117108257235091) (lf 1080958476085690412) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497320592) (lf 1103466580496564236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711884953) (lf 6493947543058389352456) (lf 16711884953) (lf 16711884953)) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 119852807700534) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819218590) (lf 1130522263792844822) (lf 12819218590) (lf 12819218590)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599)) (lf 105557411676171))) (node (node (node (lf 10000375941) (lf 864774696171208728) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 1080969471201968192) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 138001058709546) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 7305793441184017317910) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 9150449837458353291292) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 1117012562409242714) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 134703462809670) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1071957877793341482) (lf 3195139) (lf 3195139))) (node (node (lf 7822230218758660702340) (lf 1116987273641803820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557064724) (lf 1130512367516958732) (lf 3557064724) (lf 3557064724)) (node (lf 1826911) (lf 8781388844198808289288) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 86321998758028) (lf 119852807815222) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 1103490770692259866) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 828753600296828940) (lf 66528037642343) (lf 66528037642343)) (lf 136347495383051))) (node (node (node (lf 40133852274697) (lf 8486457120597125791768) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 9150666030031676768320) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 1130512369932877872) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040053) (lf 7305793443383040573466) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 9150566931048665137180) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 1103464381204840456) (lf 11745452199) (lf 11745452199)) (node (lf 14967054487) (lf 1130534363252768862) (lf 14967054487) (lf 14967054487)) (node (lf 3195149) (lf 111063023288394) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 954862082686779444) (lf 48929945346069) (lf 48929945346069)) (node (lf 531454995955236886) (lf 1103475377126588436) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15504023779) (lf 855785093397463048) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 10671579287) (lf 1035953265466703926) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 134703462531104) (lf 46734412128323) (lf 46734412128323)) (node (lf 58830449360938) (lf 7969669061156398088212) (lf 58830449360938) (lf 58830449360938)) (lf 1026937272333533268)))) (node (node (node (node (lf 548899) (lf 774702703623634968) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 125351037042746) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 1103490771363348516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 110620845065368920025317422) (lf 855765300040679444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 8855211860285916020764) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 1117019159478976584) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827023) (lf 134706147819630) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284696) (lf 972886377069330464) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7748434236364146507923) (lf 864785690750566444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1103492968507588616) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248486494232) (lf 6051207670890045292552) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3326231)) (node (node (lf 972878684850667656) (lf 1026919678201331764) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 1130494776001740822) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (lf 954846692946640920))) (node (node (node (lf 2483101701) (lf 83567715991576) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 125351439925306) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 1103490771497566246) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419363505) (lf 972859988789952534) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385031) (lf 1080949679992520732) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 9150611997831264501844) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1103500669115629636) (lf 1728595) (lf 1728595)) (node (lf 7919747166) (lf 855785095410728998) (lf 7919747166) (lf 7919747166))) (node (node (lf 99516339658901) (lf 9150539918246993887276) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 1103472078054785036) (lf 3557187619) (lf 3557187619)) (node (lf 52232909840411) (lf 101164196823048) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 981871590655615122) (lf 131948912001078) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362584112) (lf 137998776467478) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351)) (lf 126450682740747))) (node (node (node (lf 13221666949) (lf 954846689523990552) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 8486457142587358347328) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 1130514568553513002) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 891795196571336726) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354318982) (lf 1035913683047874588) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 9150621013826612281444) (lf 4228259887) (lf 4228259887)) (node (lf 48384216547348) (lf 1130522267282505802) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260675) (lf 891817192172601406) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 98963160481844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319140) (lf 1103503963892465676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070927) (lf 7231871349203642138632) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 10537304204) (lf 131948912115766) (lf 10537304204) (lf 10537304204)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 7231979437793722482700) (lf 62129454227529) (lf 62129454227529)) (lf 112159246352456))) (node (node (node (lf 9740205143286557491204) (lf 8412697165899917639704) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 1117004865827602504) (lf 11879637129) (lf 11879637129)) (node (lf 13758980237) (lf 1103503966308384816) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 8781559990880253329434) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1035913683316555804) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 137997836353544) (lf 16040452263) (lf 16040452263)) (node (lf 14161600663) (lf 7305541231908302716936) (lf 14161600663) (lf 14161600663)) (node (lf 3326221) (lf 7969876249829001691198) (lf 3326221) (lf 3326221))) (node (node (lf 18143619751945) (lf 98963160629300) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 134702523645972) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 972878683709308936) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 14966579351) (lf 126450951569462) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 134704670638112) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 101165002129428) (lf 15906676941) (lf 15906676941)) (lf 1035953267681312868)))) (node (node (node (node (lf 1335429) (lf 8855211858086892765208) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 981896874993221690) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1103503965503078436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436235950) (lf 7969885233938512265236) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 774704907479523460) (lf 8412526031313100505116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267569981440010) (lf 8855392030659290234956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1130512370872401982) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180837560) (lf 1071975465952673824) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46731190542357) (lf 94565114003500) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 1130525561388253192) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 7231799291609604079624) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 32437539397651) (lf 9150620987438333214772) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592303) (lf 138001058545686) (lf 4362592303) (lf 4362592303)) (node (lf 65427989127207) (lf 8781623031379431981064) (lf 65427989127207) (lf 65427989127207)) (lf 1080947482513244184))) (node (node (node (lf 4630618117) (lf 1080947480969265176) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1080990361923141690) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 1130522264866586662) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153054011731837104) (lf 828753600967917590) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647215) (lf 918820090991296540) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 1080980466318524500) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 134703328591940) (lf 14698586323) (lf 14698586323)) (node (lf 17249018097) (lf 972878685722574886) (lf 17249018097) (lf 17249018097))) (node (node (lf 117110136316053) (lf 8486529189186280128556) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 1130496974353940492) (lf 12148170915) (lf 12148170915)) (node (lf 51683154018330) (lf 74773770272776) (lf 51683154018330) (lf 51683154018330)) (lf 3195179)) (node (node (lf 1286173) (lf 954868679756480566) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 1130493676758532122) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 666609717644263436) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 105557411708939))) (node (node (node (lf 188423) (lf 1080947480969412632) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 9150566950839874437184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263389532354) (lf 138000118644778) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023603) (lf 999881587628425238) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 9150503880653881835548) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 1080990361923174502) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1130534361910591562) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 104465953521726) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856673923078) (lf 954862082686664756) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1098979476296204436) (lf 1130534357749841932) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827033) (lf 7010528434717234380808) (lf 1827033) (lf 1827033)) (lf 3211591)) (node (node (lf 4228128799) (lf 1117004865827602486) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 137999849668640) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960349040712) (lf 882782499758440460) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 125351037042699))) (node (node (node (lf 684626317392527492) (lf 1026904285038542872) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491657) (lf 1080980466318344264) (lf 12416491657) (lf 12416491657)) (node (lf 13758931085) (lf 1130534360165761072) (lf 13758931085) (lf 13758931085)) (node (lf 974951) (lf 891809487940616224) (lf 974951) (lf 974951))) (node (node (lf 5570224147) (lf 9150666010240467468316) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622125) (lf 1130494775062216712) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621060294) (lf 5682263782215928414216) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3260687) (lf 972881980096708670) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 8486421107193269551156) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1103489670777962516) (lf 16711622809) (lf 16711622809)) (node (lf 57731139018789) (lf 7231979435594699227144) (lf 57731139018789) (lf 57731139018789)) (lf 3228009)) (node (node (lf 35736342749209) (lf 1117024657037197366) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 16442523680) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 909808493555613716) (lf 1957999) (lf 1957999)) (lf 131948912394247))))))
set_option maxRecDepth 524288 in
private def p41375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eac02f889281571a8405580e512763f045fa4fc383e207d40fc81d9189a2f0c5cc8c5d17c20b64041805f0922039406086f90d9a1d1c16c83a707620c3c7d6c62b18bd1c7e3c3871e92770b7c04286a10916179449d829b0e7e1b4437d80c101ca2ef429b8bfc801700a47e9802d003e1a9417a90030592106c35186a104d20e9c7c883af0762028c04f80d303b207e40fa8467037e11941e382790c7e002c7d68b9b172a2e445d58bb3055a179429b893a9f5b017c44985e51f5a253430489469f5b179424586a11f5a0ab45df8c21184a14dc3158acc9f5b2f8c5e28b0502e203847f2400b80162e6260acc1515f610cc60c489385be02146388c1b17ea336415680e509223e92005cbe1189a2f0c62e8c5701ca0b6404180fb092214dc005441b8d4a224c20d8fad05ea3f0c164900384560aa2800c217010a11fc23b8cc319be01141e680189ff7165c2124fad9f5a3fea7ffc2f1075d3ff67ab83089ff73fec63f8fc39f860e9a7fdc41b1892224c15586a505fa0b2417882a900523f4c5ed80831ff63fe40728c029ff70bc415480251f2212147cb80d703f233ba7fcc2d500c23ea67fb8fa48837106c0ec8fa911260aec6308085058231fc16981f919de3e5c0fa8bb900be300c07280c10df21b343a382ab06123fde1d883a68837106c7f8c2f5075d106e7d48893058231fc7f88b2701c60aec6308c490432018420d81bf1fba2f6c0288f9101420b4c04282ab074e0ec418487470d9a11fc23b86cb0e7a330c66f829900720f340cf80189f8f3f1c3984ff583c6055a20dcc0308363fc4593441b9f52224c15d8c61075e0bd46248219019a0b0463f82d3010a0e9c1d8841a9fe309fc64c4fd78f1e1cc27d4cb5f11263fbc60180dd01021a947f88c61059a3fd40fc81f503e233bc5dc8bdb1f5205c47fb4fa980be3e5c7d48fd701820b6c1378c489feb224c7f782eb1fe93fde13e8b269feb3f0c1d54ff38f221c6a7f8cb5f11263fbc60180dd1f520bac04082ab0d420adc1548c27005200b401e8fd317b6070c04786ed0d9a1c647f883ab01a607e40fa846519de2ee466f80fb0a6e06aa7f8c8931f863fbe35282cb059e0bc47f54fed859e3fae11282a89fd31e3c3ae4fe783561db6060871b0db31e4437d400b83561c6c38f86d10db21bec3b680c10016114a449c89319313f9607d805f010a3f5c060829103521c643668fe38e4208227ebc0fb00be3f5a7f0c0c11f3e1c827eec6a10371224e7d78c611126019406580cd164e0eac1dd8c031fba31fa449c89318fe3f7e1dd83a69fa31b34370807091273ebc6308893055a309c7e88c0304fe2c9c7eec05d01ca3ea41698085075e07e40fa81f119de2ee45ed8f9702e23f6e07d8fd981823f5e37e8fd58daa1c440ac4fd383e23e1a7e8c8931f5e318404280c701a20b4417a82eb189231fc10c82ad055e309c5af8051013e06fc1d383b11806106c13f8b268837106c0b4817702e22e3c5dc810502cd106e0728fa900c2081c39087250d9a1b5437c87310dca0304130807900e2165c20d803919aa3cc46614fcf84be3f3638987870e6d3f2e0ab80711f931c347e3c78f0dc13ee63918f9d8f221c1a449cf9d0d423eb43318659018a07e40fa81f119de2ee45ed80fb11263ee27e2c46708a53f0e1dd8c989f8311dc2304f9d874e0ec41d78fad018e0b441758c7f1f3a300a7dfc7150432097c7dec6dd0e713eee2b585e89f73337c7dbcf5d0a113ed639c8fb381821b743804fb18d423e9a7d7c2f105493eb66018fa983b21a840ed81dd1f513eae10c825e9f532ee45ed8fa7821a06f27d2c3091f4703047d0c7471f3f1e3c37c4f9d8d420394184874d0db21c9c10681bf1f3606e45ed489397b6300c7cd8f9701061a8429b88930356074c0e8871f009e028c36c84670eda114c1e6847f19853e6e0df81c103862e3c5af8f99809e027a7cbc6a1091a12247caccd51eba337a7c9c0cb019a0eba7c8c0c51f1f031c1d74f8d89be053a7c5c67f0d713e261278f5a9f0f1a840de4f858cf21a427c1c6630cb210b425085029f03198c32c85048753198432c85be874f0ea406883a69eff034c1d5469b8ce6147c34d422f845a08bc3364f7d86520f1a7bdc07d032d3de633d85d30d1d3dde33c86ba9eeb19bc35f86989ee73d2c0174f6d8cde12f428f8f6c9ee312e429e4f6f8d021aea7b6c14509c53dae33984bd0a4204e427146978cde1a5a7b4c2ef05453d9e33884e09ecb1a041ce836a9ec70074015840e9ec3089417882a29ebf13ec27a81169e7b0f7c79e4f5d89360f7c2324f5b8cea0dc41ab469f8d821a7a7acc30b1eaf1cc47aac78f0e8d3d4e035868908593d463b18f4f8f0e1c4a7a6c0cf005d3d2e11382290cd91406344850100d6126c2164f49893a11927a3c4a501ad3d1632d86670a053d0e342869c9e8304140a54f3f8cde1a7a79ec49b08b9141e283865d0a013cee2b086ac9e732c6429b8b1e9e6f19d412785949e6b1b243564f338a0614043448f309e570f647954f31892a01ac1eb842c9e5f019424a842c9e5b0194077807e9e5711cc794c49308b93c9e225853a9e4b0bcc1524f2384560a82790c5fb0d59150622585409e3f16e478b4f1d8cfa1a4a78dc4c1098600ba303c6930c8a0d22302c6050c0e0302319c3030c653c6619d839507153c5e11582ef04d9) (ReplayFast.packedGroup 6 0x3104554c06120611ffe35286a30c7e1a843ff8acd2062247629b8bc091d702143508f5d05b230ec03090310e6a1b5437e86a11eba3ec45e982d909f6336424881e720ba030244ac1f51f62106c054800b0d4a1a8c33086590b8e23ac44a891d155218fc4a34aa9855a0aac042903d05b21a843159069060a0a54564860b01d63f0455480c1034a2f62554c085207a1bec37e86d10daa1dac39a9031187230ec60283cf08aa01448244947a08e2b7a48ec89511d60214005903d03ea3ec420d80a905b224745e0821920621ccc368873f053617947e08bd2923b1a94475828f123a0b2411b824b112a002c81e86590cc2171c0fa8fb1083602a416c80eb1f8240545548ad320ce41944a34ad38c563372554c6a10bca2a4c51e8ac915be2b4c0d1862b0b0e23dc1f9809d1551251e61d8b192062038c7ac491d912a23ac042800b0cb219842e381f51f6202a420d86a1127224744a385e50c223f0461d8bd3034a41867fc905d81ca2fd244ac8eb001640f432c86610b8e07d47d8841b01520b647f781d320ba4184157904501aa2252830c08516762cc459a903101ca076c7da48958d4224e448e89471f5a22542f284ad034611845e9505d8d421214247905f169e118415784ad1f5b251c30180b891d7002c81e86590cc2171c0fa8fb1083602a416c86a11f5a415c6148c551602123c071905d167e00cc830843318a63cac62b8b3f1786401c35081d317c2070c83988f7089623aa839c1db03860304048906d8df21e3c376505da0da3eb482b8b0118aa41742198c5320e303ac23f906f80a6028a836cfad20ae2c0462a81f51f621a947f782c90496417402884370866316c62980eb08fe105c05084df03a13eb60fa8fff0016196433085c703ea3ec420d80a90d4a1a8c5e180ef20ca3eb431f9066a0d7011c04f50698c0628f2833c6a1159628fc0d188f8a0cb019c831807f02fe0742831c04700920752830c0330dba01d413086e1002e1b343ae841e9f83124c7e0505f8916123c66246df8ece030436f87028dbb1cc439c86cd0dba1b843b2900aa0bb002c82b903d083602a416c8c2918aa2c0424780e3208a03547e08c57079e107c3ae87650d9a1b74370873900ea0014130505b8daa416637e80c0a0af07d47ff505581821be437e86cd0daa1b843b0900ba01601d2829c0c1083e1bf4828c78d0ec141160fa83aea0871ce43bd8764a07b01840318c38a077098481bc213055140c610c82608153002c20d8c2b206e40f405480d9208607d47ff8c4d208a011c10c81f51f622f14171903b0e661ce436886dd20621d9463c904f892e40d40308fc118e2413627d8c6f209716ac81f503b85c6018481d5031a06a1cfc3b590311f8231c42f285370536115c155904988ce028a7e0c6a11f81410e81e9043208b2c140708be2a087002c20d903720863ffc81e80d918ca011c6158c4d0d4a198432c865104fe16fc63e8c0d0b1e0b242ce90450145411e14a8a3ea08b11fc23b8c6b18e215fc2f28ad2a0872e6c81e80d9015240dc20d9035001630ac17186610cb2034406981f1178a2f8c07d80e1160a407413f85bf18fa167402380610d4a303410a82610e661ce436886dd0d9e1d94821802d07920aa400c82c9008a028c23f8c6aa0871a842328f2f18e231bc81fc3cf084940f620d9035001630ac1718061207a03440ec81f1178a020c06086fd0daa1cd463e859d04c2084c10c82a9189940f60058c2b0836410c81f903ca087020c0428bc5189a3e1c178904180520aa281ed03505c6018406086fd0daa1cd41d782f1189a086481d503985e20aa281bc41b206a002c61582e300c23fbc5a18faf0102313481b903d2072030481fcbe303b607745e28fb1173540f610c82e300c21bf436a8735207709842ce8c7ca06f40dc5a1503981020764060903781ba2f8a81ac6a10916123c819cc711eba31ba818c491092612546388c6f203717941e7853708b13f0e2d5842280170bd4005889383b20eba05cc9490c1a2532005c41b1f86002c351901b05be02147f78faf05ea09c413c83a7075e0ec40fc81f5017240c44498b35165a2ce47cf8ae8a0632f8c6068b051f3e2e6a449c085055e037c00440b98d4202e42458491091e224c817cf5d19993f0e0058fef1f5e0bd420d8fc3075d40b63888156a05703cc07d8fd3178540a65e88f5d17a5409e038800302ad403e80780c0a04b023c18490238dde40863c88748a03f124c06b400b801609c480ec6a320370f1c1d35019a026030280bc78d0e21299e535860d14cd405635286a30c7d404e38890118f1a1bf2807c701061a403636e874ea017001c20f400985b21a841848fa50e8e002402f80630d9a2e645d4873d1eba0a6c804c5e51755401e04180851785002e17a800b075d304660882ad189d40163b5845495f71e3c386400b85ea400c20d81d903f207d40f88fc3010a0b7c0058c0d172a2efc5ee8c2101ca12447ed8171182209e457d4fe5837e070404f804f16d5002e20d82f520063f0c16f808503ea07e40ec800b17c62e6c63c84911f3e3f945824fdb80be3f6a7f2c27918c93e7e02f803701c205c449dc071015703047cf86e08017106c17a900300163f0c10b82df010a07c40fa81f903b2034c35282c900d21a843308659055a02ac1d3826d07620c242de87471eba1b3439e829b0bca)) (q (ReplayFast.packedGroup 6 0x427644990991f5e41247fcc2f905aa096c03086610cb20ebc06981f90c4e188c31481f10b86401c20c8ff91f46423c2448c5ca137019c0fa81669ff30be416a80611ff2121431386230b2e18a47ac90309127426417c8892a1330bf4004508ba1162e440ed8b928db3030436c873ea0ef1e3c39e5057a0ae41dc59f50978abe141284ac6a11eba42245d48033212705c4038508f8d42315c7ae8c54a11b1a84230908908ce00cc04850838f1a1cd283ccb9916e22c0482ec16d02ad415e15982af18113eb63928adf8f1a1b92569c06120ad251e2f28c3a8dab05c410346cd8d42122c24785a798763d7461c40b980be4232004c3a70172002c5698c3b083602a42d3905d185202143508f5d1872123c32c86610b8e41e45cb86d50d4a1a8c1d88bdf03ba002431f8c45052a18ac2cd8a3e8173407436a8ad30b4e106c054800b0d4a1a8c330865920ce02e413f863f0b7e1b345d58b1919ba18ac2ce888502e22fd2366c27f0d423d7483a86cd1f5a3f047f747fb866a0d22366c6a11eba41d482e8adf05b21b343159069052a317a366c7fb128e18445808b99211e2f8205cc6d515a602a4005841b0d4a1a8c33086590c7e16fc05c8c1b184a4174315859d059230244a38fac8173198432886a50b1e0a1c83390950d9a417416480b90c56180462f82ad1f5902e605c82ad0566315459f8c5f0b56039c0238ad5014615fc23d8c52a0bb1a8484946cd842a018416c86d119ba420c130862b0e621b343a3905d0615425603286a11eba3374841862b01723fbc07387f2a1070aac1568faf18ad2b7e07180df1f822ba236acad30b4e1a8436a8adf1756424c5cc4adf8daa2b4c2d380a90016106c3508adf210630a4849c2f1055200b4232909181a60eba841c6a11eba017c16c908301aa0bc42328c5517c200ac1e4848f0b5603940ee8fd3084a1d84803905aa1071a847ae86630cb23ea61d781f90a112b7e62b8c3b05e20a9415482ab00522fd47e980e503ba2f4c1d7808303f23fe42488cd88dab021456985a70152002c20d86a50d461a8433086590c7e16fc56f908320fa3ea40ee8cdd01ca1b547ae848f19a142263508f5d08c211dc5a74adf8d4230ec6228f5d0c5630e42cd8adea09303940718af695a702a4005841b20922b4c2f2908901ca3ea2844c41b15a6179484490490916021c054800b0daa07747d44a6794ca1824533506786f20e9a7d4c6a50d46198432c863f0b7e41f460046d580c20b6406086f90dfa1b3436a87470e6a3ea48184ad3a112407482480610836122c04380a905b2419c7d78ad317c2077406086fd0daa1cd48478b0104fe317c604859d042a0982847c06103ba030437e86d50e6a1be436686e102e201c40028c5f0b3a0982846c0c10dfa1b54388816095a73ebc5695067a112407482480610836122c04380a905b21a941559067059209fc62f8b010c56038c7d181dd17c1419e7f782ab2112412420d848b010e02a400586a50d461a84330865905e20aa40148fd321163fe40728bbd0c7e16fc600862b0b3a2b2c8338adf08960274555508b83ba078c5de5089a092106c24580870b4e02a4005908917320bc415282a9055600a45c98fd301ca2e440ed8ff8a113179484150878e7e4216810830aa1071a9435186610cb218fc2df8bb720fb18ac2ce8adea0ef0ab459c5057806a01c2824c00b17be106c00580a90b4e2e5c02f848b010e0b6407281dd01821be43668747188a18ac82445a7a0ae169a368cc3b0b5633122d3c6d10016169c83b907d187542068118092a0ff1e443774fa39f460c2a83ec00b08361a847ae907b9872166c622507981be3f0459d507788361b442d386a10b3a41dc7ae8cdca0ef106c83ac5ab0b3a3342824cff7061d40563508bc117a616ac7ae8bd08b4f07d47d886d10016106c2d38bc10b3a2f622d3c41b202a1b4400583932092169a823c0e517bd169e2f29047188213ec61c85a70d75412620d86d1072616a482486baa0c32d3c27d8b58a0931b4420d90150bca411e35286a30d4214dc304863f159940560fa8fb1200e1b4420d80a905b2002c3508c29178601842d58c551eba13ec5698c5718ba122c0f380c10df21b343a38fa9874e0ec4304830e912b03ac3c2c051013d1b460fa8fb1083602a416c800b0d4222547ae84fb0f0a415c6148c5d1786315c248808715a6018427d8c5d03ce1b447d44ad381ca2f82368c1f509f6317429b81e7010e01847d882ab0da2030406c80e301be2c0459f88eba0ca41aa368c2ab010e018437d86fd0da21b5438d876b0e6a098400980171f2206ac22981bf08ce02340528b3e8f0b07d444a84fb1f62106c05482d900161e1447585e520222f045698c40a0230214030821920620a6c39990058f221cfa569c41b001602a444a81f50f0a23ac2f286a10cc2196429b891d8b7e2b22475c08503ea13ec3508f5d1f622f4c61d8cd903ce124483047f3808e01fa3c2c08509f61a847ae8fb105b20aac15682af0f0a18ac18287f317a630ec66c81e700c240c42488fb48fff404439a47f38d42122c2f287ff11d6018448e87f291d7122c2f287ff010a23ac36a873520623112475c6fd0182079c0f08bbc8fff02145ac8c211882014403080eb014640c4233847f0e6632f436883cd20091e1627d8fb105b223ac24585e50c2e1e1436a87350ffe) (q (ReplayFast.packedGroup 6 0x1b6a842cfb101a607cc3118bb30d6a2ee2833c01d008e075c0dd4fe19fc20832822c7870dfd400e8018b9302fa2bc2801c17502e62bda5d7cbaf17f205c458e4f558c72188a4e3c701018125365e48fb117411fce29285648f970cd41a547078d421c1c3e587f3138e3ec44a68c671742017c5f480e503ba411406880d303e6329c7aa8c510552400c0168c3108ca0b54650808709123e8c3148623184b30946564f5581ca02141698f55195a188c31386290b2e3e8c808848d186216e464f4f5589223d52822cfb1129a2e845f481dd00be319c35081bd037200a4011802b020e075c8338c51208a42146568f55090a122c864c46519413d56169808501ca3d52842c6590cc6421425284a30a11421607580d6a08b319c62882d3010a039435080d508ca328482282f71862404410c85970536187439f8629210941166338c5105a6021407290451959419e7d88ba103ba039402f86a113e20aa404e80d505a20bcc2308cad1942021c822c48b1eab3e8c612c62b195529961388c8294c30aa4628494d8d4628dc4a649c78fe62f244e38a3787622504867473d8e7a3d5418449c78d461f2c3f98bc9129b0f144244391866a0e42493c91f0732249a488cbdb0d6a2f5a424c94114191fce1d387cb0e0e02a45e287f300120ec45e082d500c2430435083af01a607640fc8bbd215e2f5c0728f5d17a6021c2448fa48fe70c4486086a520061fcc13882c88f971c1c3e580a90e0e1f2c1d383bb178d1f2e3e5884912820c741d0891092830e841cc89c6909328dc17e8cab076e1984328827b0d4a163c4a082750cb2249c5308321062629ac2e4884914c9250618e837b065625344a085d5129d28de3e58a37063a30944884a378f9628dc4e38c258742320a51bc7cb0732320a3e5c91f06420c741898a0d0f96437452186510cc21964352827504f6163c4da8a37073a32ac2e48a3d109316fc2e184a30c451f2e1d581f110911c1e61280a9184a1f2c3838849978e2ef48609067050241148698848984b1f2c3838c25136a43548648a0ca1ab1a8c1e14c2585fa194433086a504f6163c4da8a37217a28341bd8371065629144b08c25148542f61ce83b68f971c1c86a90bd0f96319c86dd0db21bf433c50650db8d460f123e5c6a321b6437c3e590cf873a26d23e5c30105fe0aac4f88fb10f961f1c5d08c51219e0ab41578c3118262d1c10c827f218a0a7c5868b7d0e82431c0b6878d0dca01c286fc6a30782283486ec9b521930e7464150bd978e2f1438390d517920aac35190c9018e42f45df82ad05662f0c59882a7003e028c2568a430606436e1e28a0ca17b1c1c86a8bc9178a4324155827104fe2bcc07190bd178203545e48bc505ae1f2c3e38bc305f6086486cc29f0e821cfc3c687910e6a1d247d59031073a165c86bc30f0c521872864c2d70e0e1f2c3e382ab054a2f0c15690c9177e2bcc13880e317822f6410c829f0e821cfc3c687910e6a1d247d59031073a165c2ce830f17b618a430f50d585563ebc86080a917862f1c8339045219221245de90d3972205c457950d19906433e138827518260ab463350cda1123282865cca1091632b285ec225054d3d6e0f883ae93e30a9c152802901a23e1a383c707072627c41c8833b066a0e647ad90bd138d430e21f803900e927c61d089f0984b08e42ea8c2493e30e0c1c9839913e208dc7ad89c7069242f27adc6a30786271a4f8c66513e23d6c4e349f18ca219843528957069208e42c789f08e0f0e341c7833d06760cd41488707218602a45798bc721930a0413f8bc5055a2efa861c2ab17922c347d88ba121862d1c8628b7d17d205ac7d88ba117d207748628b7d00be055c38687130f1e1e1c382873721923eac0208c3104e6304a861c2b1055e304c13e8c668e0f430c5e48be91f622e8407081710e0d3ec60f78fb08e0f431c02e82ab00e21b84371878f0f221cc43838fab186243245a382b1055e304c1378c66a1931a848628b7d024e06fc0dc81bb018a007404f50c58d424312863c6a1006600d45a38b7d218b041c0e681baa187017404290c10152430c1d580d303b207d40fc8b9117ae2ef4070817102ae1c34389878f0f0e1b8437f80c1091a122484a8bd2a1872f1c85ec37112ad02a686081f1217a02a41d550c185f242fe1758008815307c40548319075d02a60f890bb015142f60f882fd001242ee17c83aea1730cec1d0838ca16f11fc05150b58e0e1e4437150b3866a0e32858cbc30bca2f4a79ccf3915e50c4618887f2a15f198432c90ad8b86189a855c49901ad429616982d51851428e17e828a8fe70bf480e43119f5e0bf43f9800905f241141d780d303b207c40fc86270c46401c31490a304f216e482483a707620c443a5878d0dca42ac5cc8af117262ecc169805d214a3e8a855d04900be429c5f08bfd17e20b4c2468fa2a14f017c85482d31f4642946668b1f214e33b2854c05f1602317c62a90a782e210e403c50a5891a122458a90951989428e35086610cb22e5c6148bdf1882170c02f82d301ca3d747d184891875169e24684890b4d4286073906aa13f041c7e9509d818a3e627fccff9213a2cac0e08b30a13b071c0e18b629ff32d9c5de81c516691fce83387f29127039459a47f3a13a0194449909905f23ebc1d78ff9018a037c07287f316692dae5b5816b1729) (ReplayFast.packedGroup 6 0x169c84990a7185227c415482ab005200b40dd8465037e30ec043839b0f221bbc0478b3b220a30ac1d982d71f490e6e37d872301820e6c10350a78166424c2d387af17be05c40f88c312202076402e808505ba24ea849c033006a2cec8628b6c9ff7017401c843f00e5169e35085a6816b1ebc06980d10d4243747fd80b5091212442468f97211e189c31185b9198a33445f8846108ca42240b884730c7200ac0198cb118de06ec21f82af037e43da7fdc7af03e201747fd875d0f1e1b848538037224e424c5f45127a14e00dc7fd875d0f1e1b8486e87af00ba449c5f0909381c2424a899c2e518c1449e7fd87610f1a1bf40ec805d00da021416e913b01820384824911584ea2f8a872c5e5224d429e7fd87610f1a1bf40f881d900ba429c138913318262f7404282dd2271429e7fd87610f1a1bf486e81f103b2313c85380852276304a853c1f10f5e43746278ffb0ec61e1c38987610f1a1bf43ae878f0dc21bb40cd870703e63ec40ec80d301a2032c036822304da09bc8728c8d010e179464c86230b7218a489d8be9222a319c0708293214d44ee02e82dd17ce44e607080c0a26f437435186a50c5218fc2dc8c5518de2fc464f82dd01c644d61d9830ea1cb07cc7d886a10cb2198c7db4ffb81a60344065805d0d4243947fd8c15044609c41368c8d0b2e3d742328c9519120f2421c841e982b034c02e806d0d42306c7ae846518320f241ec8c15083944ce86e8c4f04e230227fdc05d03e243947fd90dd01a61a8489a8c57211e11948998c5e9ff7034c06880cb0d4232847ae8465193e00b41e48ffb04d944d604290e50f5e0764069805d0d420b747cf8bf51eba11946008bf122670f2421c841ca1cb43743d7819b0e0e07c40ec808721ca17946288be105ca313c138911d9f3e3022872c05d21ca44742cb903f193216e460c82711911326661382711931447606980d1019609b43138223184d439604390dd0f5e07c40ec80d301a24474313808721ba01742cb903f0b72327c5f890e518a944766568c0318c2439616e8f9e8f5f02cc0cd870703e607c47d881d900ba2e5c5c98ba11766437407091191732021416e80c10df21bf43c7878d0dc21d848728bab0bca1ebc5dc50e581a60344065805d0d423d742328ba9005a0f241ec826d174a165c805c433083d1ebe06980d100ba189c2dc859717522edc21c900a816707cc0f88fb103b2034402e80b321ca2e4c5d08bb301c20b8488c87af223a030437e878d0e6a44a60688fab04be40dc5cc47af9f6207c48728ba105c22e4c07080b300ba1a8c1e28b9b07661ebc84250e580da44a4872912581c241245f150e5816607cc7d881d901a60174350912505c244b4870817116ce2ff48628107166a06ec04081bf22621ce43bd90e4a26303447d5825f225f40dc5f0512d80ba409c3bd873904be004c0028fcaa25302cc0f981d901a2017489282e1225a44a45fe8171204e1dec39c8fab04be40dc62e502780ba1ba438a9026a25b449417080b303b2034402e80e101b62cd4862910516ce2f840b680f51f563f340ab5129a24a0b8405981d901a6034402e91290f0e1bfc39b825f04ca003c2cb80c10c4e44ae2488f96a2534494059911722511ffe3ff8264a253034c06886b5224f3d546015125816607c40ec805d218e2fa4070817100e21b843c7870d02bd44863508399135d447e5fa8f5d17e1445e38981d900ba05c40af47bf83b20174350817102ae081c0799116816702cc0f88fb100ba1a8c5c98ba101c20b8488f83c522260ecc84283a10f7d42167d88b9303e22e841d981f3176644640ec80d101821be43c78747061e18a4842511f9f6207cc5d9911903e22e841708b9301c2066c38381d901a6034402e86a1223a030437c878f0dda447c5968033224243845b08107037606fc048808f08ce0aac23089f117562e642f291239eaa2ee2890cfb1223e2cb401981f3176644640f88ba105c22e4c07081d900ba034488e893a9fa33f4437c511f9f6207cc5d9911903e22e841708b9301c2076402e80d1223a030437c878f0dc243145b0803502ee01c288ec08501022e6488dd105165944663508489091a2eac7ae8ba8816707c4068805d0d420d948638be901c205c403886e10dc61e3c3c886f90e1a1bbc88a80b305aa0b6c6338c5113e2441415482ab168e00a40479117837e06ea88ac1f117d205c40ec805d222a2df407a8158a22b07c45f480e103e6329c0ec80d300ba1a848628107168e06ec04081bf01821224246908d1941444e6338365173544461758f5aa21f03ec0f18085070e0d940d490f3202e1c723a2c77b0e8944366068feb1899442e8858bda856f089415b510b870e3182884c46518e11d663c68758a20f041484d47678eaa1d9a882c2b9054941b683680c0a2071bec060510181c22f7a87fc0f701ea2f047d88b96a11707647ee908aa1fb31341c38c66856f0adc15350e182da438287dcfad040d2ebe8018baea1f30e1c0d450f780ba036c047807321eb2b7c37850f381f6055a878c0850531411682280c0a1df1864330865921d543b67c3810703ad43ae24a85bca1d30e641db50e785ce0aa2872c7010dea0304244848d211a2fd2871c05d01c207741038157202e1c92870c17717251e1607482c10f09437611582ef055143562198bcca1a71d1400c90cf8ef6)))) (q (q (ReplayFast.packedGroup 6 0x1ebc59643a381060b840ec80d301a21a8489487390e621cd43bd878f0f1a1c043a3875101820e8c1c38b9905520a9401682ab08ca0c245d58b9b0916448a1dac6a10916123c88f40b5816a443488a83b4a28f0aac1524f5781a6034431386230b2e18a47ab8264a28b034c0688f54876b0ed405a8be894cf0b8c02e80e301821be437e878f0f1a1d1c39a830f04c218a4300859714cd44be16a80d301a2189c31185970c5209847abcf57061d0ed606880b5076a443406983a7225e0b5416d82e317c62f846018faf064a188a897c0d301a201745f383bb17c6038c8908c030c4e188c2cb8629061e1d2c3c6873504c240c4897514185522f82890c5ff00110ed605a80b3224244ec1da8bbca27707e45f443b581a2055405a912117fa0ec488680d3074e45041da82d505b60b8c89d9112876b298402e914504c21ce43bd8765228e328424483b4a28f034c3508f5d08ca327c1e4848d0849451606980d10b2e189c656859d19550ed604181d900ba1c0406080e30769450653080fb03b201748a09143a24a097a8a0c0d301a20b5416d82e318ce44ee6288cad054a0c8431151258e721dec38a8160a243443405a911581662ef41b282e12229445e1558298a22b03ec0ec805d02c21c4c3c387372261443605a8bdea2030e7489049c18d4227041d08a06a1cb1ad461840b5816a05c4070805d21ca1c943c686e50e2201c40b881d900ba000c0ac50e583b203840b8820e9f6f01747db502d870e0e8a7eacadf0e950a4e07d808305251efe0df8fd5040d02d61d880b5074e1efc1b2902d21c202cc5e480fb02e203840ec805d21ca01cc87fc6e10f1e1c340ac50e5818a00c40198039168e429c64e4a6181a2084c10c8a60a1c3055405981fb21c23274219843d193e13b465250e181662f2407d817101c2076402e81590e1a1e3c3908209018a07040e18b7d168e013c853c47f014140b605983a706ca2f2407d817101c2076402e81bf04123f567ea8724a04f017403c47bf876202d41d3839d18610a4e0d482639faa1c7205ac17101c202cc0ec805d016a098c5e0808321e61c34389878f0f0e1b8437f829301821efc6028fb7806e01c23dfc0e1018a0174038803100662cec3c2809f18560aec85247af80663eda149c0d301a21a8433086590d9a169c6248c410c4e07e46189121146e113c61d8f5d0b85098e0b880e10166076480c8293178a098c5df82b70f5e2f0a131c17101c202cc0ec80d301a2017410a912d204e0b8c3bd8bdb0e72098a149c1d920320a4c0b880e100ba43cc386878f0dc21efc5a1803300e140660b880e105aa44b23dfc05d02e2076487987130f0e1cdc386878f0dc2038406980d10f7e44b403882e3000a00dc491826384c63f2e2cb86269f6f070c047492398c20adc61347bf82e2076407087af85b644b21cbc62718fd02d605a80b303a60a4e02e817103b20a4c879870d0f1e1b8438987870e6e05c407081d901a6034402e912d00e20b5416d82e3000a00dc8868263220a165c3138c60852705c407080b303b2034489682d505b62f148828bc2816b02cc0e981bf02e203840ec805d1782020c07d90f30e261c443c3878d0dfe1c740d481ab016a3f0461d40b58106076429b8c4103f230c451b8397089e0302059c1d901a6034435081f103e602cc3d780b5052644046188c4117be424c8538c2913e20aa41558029005a06ec23281bf1876021c3df83b31856445c882878716761bcc04747bf82e2424c880820721c61c9c87f878716da1bcc862808f16750a4e0f981f11f62034c06886a10d461a9486e87bf1f6e0a4c2448491091a3e5c84786270c4616e46688bf1193e331431c846121123f0423983c5059631bc65883b3055e10fc4914fb78d4219643318085010e3edc62b4293a1ba02d43d781f303e23ec40ec805d052631445f080e102e2406406086fd1f961e34001902ca033437406980d10cb2198c172913b18c13f2e3d790dd17c205c40708fd085271ebc0f88fb103b2017435090e5052643840b88be717d244e45b382dd0066041c06081bb0df206fc3c786ed011e0abc88a4293a1ca02d43d781f103b201741498003218e055c16e90188527439405a87af03b201743508293037603cc7e550e580da038482480db21ca2f8a149c06d052644940f88293227a076489fc05d127544f616e82d318cd0a4e0f981f11f62076406980d100ba1964331829321ca3f4406082dd05be32b489dc6270b7214227e8c05d1fa144e659a90c516cd43960cd870701a603440708b351f8243945fa4293837e066c38381d900ba036c89c8293127544e606d80b50f5e076402e808f0de21e34388815e8f7f437405a87af03e607c40ec805d194e2ff462e80e1010a0b7489c80c10df21bf43c7878d0e421c443df83b3192209d463c5139a1ba07cc62e80850f5e2ff40b880d301a21a848938cd91eba1194666802b07b2123c0dd8cbd19de06fc01c84331f82188c5ac863921ee0abc63c40b58f5e02cc0f981f103b2034c06880cb00ba1a8405a8c41194e2ff486e80e102e23174648808505ba09c461080371f3e01c4370878f0eba449c66c8f5d08ca333401683c907b209b465e859708661082893c0d301a2121c2458ccd19de1bbe2dc86268737179466c40b58f5e02cc0f881d901a6034402e86a1016a44046188bdf02e2) (q (ReplayFast.packedGroup 6 0x34c06886a10d4a0f542488489091a40a47cb908f0c4e16e46628cd11f823cac84481d3059632c40e182af087e22421eac6290d461a9431f80b3016a437480381d900ba0f5430780c10b4e1be43c78747226a2992307d13d05ae31422d3c0c11f461be43c78747226a31441568c1287ab02d406980d10c4e16e405990dd200e076402e83a707620f541698a6101810f5605a81f521ba076402e806d173240ac0b890ff21510e8e86e8c5f05a6030437c878f0e8e44d41878ff7195502d605981d901a6034402e83a307aa07d430786230c52299c05a8bc117be30c462085a70106038406086f90f1e1d1c88691351855443606980d11eaa183a05ac0d10c1e0e8c02e80b5221a2ff4070914518f20ecc897821304320aa462e510d94ce034c068860f0c4e165c05981d900ba1a848868bbd01c240a488d82a9005a084c2328751010e2f4a88dd007178608643a850298d4212242469028a21b299c06980d10c1e189c2cb862303b201743508083221a445488c87510912123488f511981c618e45f1511581a2084c10c9140a21b020c05a8a6701a6034430786270b2e188c0ec805d0d42198432c80e10b8610647ae910d0426004c10c82a9211e122429b80c10df61bf43c8878d0e361cd40d783a104c94436314875104c21224398878f0c721d1c89a8c709f4303041d98a619f420c3a05aca6701a6034430786270b2e0f540fa83a3016a076402e894d17d22984653808301c21d44872c6a109121234650902f9eba327a533c0d301a2183c31183d503ea40bc17082d505b631445338c66a05f034c068860f0c460f540fa8c3105ba0b5c6148c2b14cf0c84152460f87aa07d430786af8d5e0b8c1728c308d5f31241708cac8c1f183c1ea81f5074602cc0ec80d100ba1abc6248bdb180632b46778f970106030437c878f0dc21cac5338c6105520a9410982250556309c01b875100ea08f42e68cf294cf02cc5ed808303b201747cb80c10df61e4439f871b01a60314350838704320a641558f9b035206b4001853719be118423390730f5f3f045af46af8c1e0f540fa83a301661a843578c41194e2f5c3d78c5d070e299c245848f201740bc66c4a678f5e317410c80b317ae020c0ec80d300ba1a8406086fb0dfa1e443c6873f0ec20a7c2f28cd91eba119466683c907b216ac8058cbc8f5f02cc5eb808303b2034c06880cb00ba1a84154802d0426119466c848b0ea2165c2d5842d19991abe30783d503ea1ebc3578a6721ca44340fa86b514c1443624881d900ba020c06086f90f1e1d1c0fa87510d6a03446288c67054a0aac304830a94cf0f540fa80b30d6a2f22357c6a307aa07d43d783c5092202cc0ec80850d5e2f045e48bbd178a08641d98a668f5f124430780b303b2034c02e86a10f5e1c1c5e0910d200e2f0c85880c10bca3d7423286fd202a2f441e483d90f1a2f343b0900aa21b02cc0ec80d301a2032c02e82a9220a00b41098b3101021d442cb85ab085a2f423d7c3d503ea1ebc35a8be88f5f124430781d900ba020c06086af0df21e3c37683d503ea1ad404180d118a20a9488282ab0f5e2d1a7dac6b518a11abe248860f03b2017404180c10dfa1e3439a87610df61e443b586f90f1e1bb41ea81f501a61a843578f5d08c2119423383c907b23f047da9115221a2d3c0e1908ca22b020c61a8b3b0072070c048510d80ba42562d590309f6b01745ef8bf117da2ede2d5900a8d5f020c24886a10d6a328429b83d38bca28c422c83890d5e0f4a1b0c3610c991816350860517d11bd62f28a308c1f0f540fa83a30166034435080e101c6036c5de8be917fa300c5f18b35220a3f045f0860597ea0e1c2f2853714610f561d180b501660764068805d17222e5c5d980830c0a44641ea8b990dea2ee4171860f0ea2038c06d911b17351bd605a80b317220e8c5d980d301a20f545cc8b97054a4464302808303b2017431386230b2e1bd43a882d506422e6a3a8cfb504c10f5605a83a3176644645cb860501662e4404181d901a6034402e82db07aa2ee431386230b2e098439c877b0e02030437ac0e30c722e6a1eac0b5172e0b6c1d18bb3223202cc5c8808303b2017435086f5175614dc2f28a310d5e0e245c980e101821bec3c8876b08b20f4e1e983d50c991bd60598b9101060764069805d0d423d742328ba907920f642d58ba50866107c3b0878d0dfa03040708b92874702d40fb8b9703f22e845c980d301a20e8c1d98a3722022e6c891860501662e4404182e101c20764069805d0dea1ce43bd87010dd20304227848f212a2eaa37ac2e104c2183e2ce8bb6874702d40fb8b970c0a02cc5c8808303f22e841708b9301c2076406980d100ba1a841d182610b2e183c3138b9b177216ac5d48f5d1756122c06086f90df61e3c3c886ed0e7e1d445cc83870bca0a7a307c60501662e440418b9301c22e840ec805d0d460bf41e28849225e2ee43078a668c0b0344109821905522e621d1c05d016a07dc0fc8ba101662e445cb8b9301c20e8c04182e103b2034c06886a30e721cc43bd878f0e021d1c37a9113078a0c3c42486290c0a188c5dc46f583ee02d45c980e101662e440418b9703f22e8417081d900ba1ce43bd870101821cd43c687410dea034c0688751173208641c3829f0c22448a3a8c0b303ee2e440418b9301c2034415291050556) (ReplayFast.packedGroup 6 0x5627f2cb99165a2e5484e8c95842e445a5a5c05d02e20562485c0b3016a4374803905503b201747cb90d501821bf43c687110df21e3c3908b4b223e32546308be121c6242c37c878f0dc2088405a90dd00ba06fc0e0878516e230240278037214e417c6294c959f2e2d2c88f80b3016a4374803905503b2017486a80c10df61e4439f8387192a0a641558fe4992b3e5c05980b521ba401c82a81d900ba435406086f90f1e1b841108005192a10e403a4fe59f2e2d2c88f8387016a08847f291238872325613a8c949fcb02cc05a90dd200e41540ec805d1f2e435406086fb0f221c6c37c878f0dc20884062826f00ea000c019803703522f747f28b38a1a30174868511f816a4374059910d8e0e42c45ed51098bca1162853c0c5214d43fe35a8cde9217242c149c0b3016a43745e181d900ba0a4a871c0b521ba2f840598bc303b2017459f81c30d6a3174149c1f7173205c48798293072a081a86ac2dd22652d2e82a8f97016602d486e900703b2034c02e86a108c211cc7e084671696318462982e521a342dc0604b4ba0aa02cc05a90dd200e076402e82dd018242dc5e68b4b006641cc5f650cd8832432632c86630a1142de37c878f0dc20174854c03920bf10cc03a50559f2e106405a90dd0166076402e848f091a0f545ed8c61083633bc7e08cad03ee2d7c1c38c031772070c815c17105253e5e8a2822099a3119462b48bd9fbe3242186cfdf173d088605a80b303b2034c068805d061a2f141108c6703ea07e40058be3173631e431386ef02e203ec2cb8c7d18de10e424681591ea2108a110c0b521ba0c3462680b3178a034c0688387044240d463f86ef18fa31bc21c848718e23f045f181d316860e5e0e188bc844302d486e830d189a0b740598bc5070e401c0ec80d301a2017435080c10df61e4439f839718de3d7463886ef18fe1794518821f853e1ac429c8221043e193236fc2dd070e005400b81af08a20a7a1cbc0b3016a4374803830d189a0b740ec805d01821bf43c6876101a61a8463e8439072e107c1e483cf22110e5e06980d10b2e166c1cb4369887229aa186c6df05ae034c06883690d4a02d431385b90b2e0c3405990dd200e07645de8be118022fc41c3843914d6121c5fa8fc105962cd4157891894d7017482a46df86d202d406980d10c4e16e42cb830d0166437480381d900ba44ec5f08c0117e22ff41698439091a1b7c2114369861a02d40058be914d602d486e800b0c1e0c34059900703b201743518c03076a030437e8bbd17c20f143c68387141a1d842f2836894d70c345358c02984b10742198cc294d7017405980b5061a002c86e860f17d2401c0ec8a3717c217941da80c10dfa1e343b0836894bb0f241ec90d508390da61da80d300ba1a843068bf51eba11945f883c907b2107c2198bec86c70da41b1864c92171ad462e47499eba33621c4c3890c991b9605a90dd18a202cc80380d300ba1a8401b821700320a6c1e485e521910c3605a80d301a20c34311800b0dca1d241d98c248e930c3405a80d301a2188c00586a3078a1b943a490dd0c1e02cc80381d900ba1a843528a5d12162f6c630910b14c2281c50682cb1f4a113c7e08cde921702cc05a90dd200e076402e890a94bb02cc05a90dd200e076402e8cad1217182c7d2474981a603443118c250606212406980d10c4602d486e860318c20ab464c46e58d4602d406980d1061a188c00583c521ba02cc35086e50e9229745078a6b052a31845e18c510d6a069c0d183a118ba07dc5cc889782e2438a3a4d0dd0766434462846e5816a437406980d1061a188c005860f0d460f1405981d900ba1a943a483b30dca2f2404481c303a60b2c44b4749a00e403c5078a6b0c22442c65646e581a60ecc65686e50916123c86646e5816602d486e900703b201747d1430d8d461a94186863e87ab417c66a848719bd0e8e65381f717410c361ea80b3016a437480381d901a6034402e86270b720c34155874905a60ab415786e5074607e46768b5912163f043708cd90f1e449c532c6f901811b9605a8a6503ee30841388c9087470c343a482af055602d406980d10c4e16e431480b321ba401c0ec805d0dca242c66883a316ba121c7e08cdc8dcb0c343a482af05a602d406980d10c4e18a405990dd200e076402e86e10dca1e3c3c686f90e96030489b9135090e2d1c533cfc1194129960b88b9504e22e7a485c0c500ba01e47fd8071087232c401890b7169d1d2605a80d301a2189c2dc83d50c5243740368c5d03f207dc3078c51173244d47ea90a8861b1a9405a80d301a2189c2dc83d50c5202cc86e900703b2017448582cb1f820c3462e8c5518ae07e4243860f1f450c3635280b521ba242c1658fc101a6034431385b907aa18a4059900703b20174169874903f2299418683b317a22f4c243900e8e9302d406980d10c4e16e405990dd200e076402e8ccd19b2121c7d1430d85a61a8c35280b521ba242c1658fc101a6034431385b907aa18a4059900703b2017435083c514ca0ecc1c3900f061a281c506874b0e92113c3c6879119ba3314372873f08720a640028074921702d41ea862921ba1a8c18883c50c1e29941d989170742242a532c0b501a6034431385b900ba329c6558c9f03ee10e45d0830b02e21d3c03c877b0dd129861d98387122d0f5605a90dd0166))) (q (ReplayFast.packedGroup 6 0x67c80d81a70166437480381d900ba030488b8fdf03ea106c05980b521ba401c0ec805d01821bec3c8876b034e1a8488e91271eba44cc00a80fb22122eaa899cbe7016602d486e900703b2017406086fd0f1a1c448995127833e322288ec0b521ba313a88bc6fb0f221dac39f871b200e0764350911d035a06ac00a9117070e327c6568f5d2212328288ec1d9018a1a840df91171f36447464f8be91eba07040e18ca116fa2d1c2f2804f08ae119c050511d8d420e1c64a8a311eba0e6e35a839a9f37300c6568f9b070e0aac0d780130531445e62890f998ba438e35a8c608e071c0c060509d8d6a3362804c387043f179410f4ba5976614dc5d54b8999de14dc48541a7833e02d40ec80d301a21a845c481f903ee2e941d181a72012098c7ae86ef21960e1c82a902b213941565dc848b175540ae02e902a84c707dc0fc819f016602d486e900703b201745f88ba920aa03ec0b88262a013437462a86ef1f290e8e1d182dd05be327c3778cac874743746288c550dde43520d3cba5171207dc0fc819f016602d486e900703b2034c068805d0d42030437d87910e361cfc82a8f5d0dde0a4c0d381a9002603ec14f90091771069e5c48ba505261bf43c6871103f2153c0ec81a7070e0e8c5f442938dfa1e3438886f90f1e1c840fc80b521ba31441498be0a0ab2ea462a8c9f01f643e25d2cb8903ee2e947cb9055213b0ed46015055816a43740cf8f95017e06840d181bf044202cc80381d901a6031402e81c103864154245908917562e145a98785213a306c155821705321d043c68711169541560e180bf0342068c4858f9b16be113c22282ab0582288414e8c2720021d047fbc78d0da53e56847848b18c12e965c481f703f202d486e8ba51f2a3f9686a914c9f2b2e240fc81f7174a068c0df819f044202cc05a90dd200e0764062805d0d42030437d86fd0f221e3438d873f0ed61c4460a8c951eba3e54601913b17ea1b7c2f28455053a119c04682ab014a2cd27cac1a1034606fc0fb8221016602d486e900703b207040e18b4b16c22cb43c28fe4992b06fc5f881c103862e0c5a78785213a325460c4c15816602d486e900703b2017406086fd0f1a1c4437c878f0e4208846288be117323184871878522392e960df819f044202cc05a90dd200e076406980d10dde2fc45d48c55193e070c16e8b4f0f0a3e7c60c4b89833e088405980b521ba401c0ec805d061a406c5d281fb1f2a106c16f80c10df21e3c3908b89182a2ecc7fb8bfc982b02d486e819f061a02cc5d281fb1f2a106c16f82212036401c0ec86a10a6e41547ae8bf5182a2eaa82ac19f016602d486e900703b22fc45d48c1582e23f6a5c4c0b3016a43748038221033e406c0ec805d061a2e940fd8f9508360b7c06086fb0f221cfc35081bf034630545c48ccc982b068c0df80b3016a43748038221033e406c0ec805d061a2e940fd8f9508360b7c06086fd0f1a1c443b086fb0f221cfc350853720aa3d745fa81c103862e145a98785182a427282ac1a103b22fc45a58ba89f2b088405a80b303f63f7c0cf80d301a21bbc6444ba5816a08840cf901b21ba0c34059900703b2017435081f50dca0e1c16e80c11f2a1bec3c8871b0e7e3e5c0d48013053e2e946668cef1eba0e6a5d2c19f1749406e06980d10d423d548958ccd224e1d227cac1bf016a43740cf830d03ea1b9416e83870166401c0ec805d0d42030437d87910e7e3e5c7ca8ccd19de2e265fe8f5d0382070c66c8b8916b2179484e82ab05393e563728ba58a6e1ad4485c6a11f291b963508c9f194e3d7429b8ca0861b423c29b8c5c833f02cc05a90dd200e076402e8f9720aa067c5ed8bc3222e0b7c060419f92163e5c05a90dd0d42067c1868a310dca07e46288cad228a179465046e5a0364332186c19f2036242c0ec805d061a1b940fc913b20562e82372d01b20aa3e5c05980b521ba401c0ec805d03f6106c37280c105be452c07d8b988dcb2e94186d01b20aa3e5c0d086e503f2452c8a0419f833e406c48590551f2e02cc05a90dd200e076402e9149061a03048a790cc861b406c4858221016602d486e900703b21bec3c8871b035603ec1868ba0a293067c80d890b20aa3e5c05980b521ba401c0ec805d034e4524060914b229f07e48a6cc5105be32b28a5c0b521ba02cc0ec80d300ba1a840fd841b05be2f845cc8c5d0a6e2d2c62b871308ca1e1c1e483d90ec610742198c52a293242c0ec86fd0f1a1c445d2854f03f244ec1d1cb4b07452e9637c878f0e42406c11080b303b207ec7ef8be7174a3fde0b88ff7040d2e9680d80d30d422ecc29b8bab08ca42dc1ec8ba4a037242c82a8f97016602d486e900703b201740aa81f50746314465682df01821bec3c8876b228a406c6505145816602d486e900720aa076402e890b1f2e32b462882df0182034c3508465216e0f6464e419f833e1b940fc86e503ea43328a0c6e503ea088405a8fdf20aa02cc86e900703b2017406086fd0f1a1c445f3913396962e7a372c1bf121641547cb8221016602d486e900703b201746288cad17d20b7c0e081c301822df45a386fb0f0a42743c88c1305561b3c39f86e4982b0aac05980b521ba401c14c829d042e309c2f28c14a253030437c878f0dc201d288bcf970166034c350911f08ca42dc1ec8bcca14f119c230505f82da) (q (ReplayFast.packedGroup 6 0x1ad423d80db0f5d11ee624821905ba1a847ae912b00ba030437c86fb0f1e1e44370873f0532436463f90a9055e0f645af847b08c5436635080b320e7124c078907308c9167e2d08cf2861b02cc186859f21ba3fc4628459f8a6a0c346568cb52256079c04186a10b3e436406a82d105e20b9c23286e51862319c1ec85ab01c644cc64e50d98b3e32d43509148a16f180c3049069034623da656c41b1959167e1868c510aa214d46308c2905c632d435080d508ca0f642cf430d996a0c3406a82d1216e0b9c86c90e39f8244ea86cc5350d4232d47ae846507b244ac0f3808300ba030437c878f0dc21ad4854c05d19aa42a466150b78a6a438a186ccb50a6a44ac0f3808300ba1a848a590d921ba0c3486a80c11e5642dc629514b8166036406d82630552009480f50d98a6a0e4c3578cb52256079c041805d01821be43c786ed0d6a43628a4c2a9005a45162498464a24f00cc04950d981061a8463082a505520aac016822508c6309c2338477006e024c5af4cb58a6e436465a85370a6a43fa1b3c59d19b9087606086fd0f1a1cd43a88265043a0d9c32650d98a6a14dc05990ff19a132d68608ca094cf16a42d1864c8a6b020c059805d0d42299c29a8cb51eba127c7cb8465199a31741ec8cbd007210cc7e08b5901b6434c16882ed05ee31e462082af04320a6403a8adf0e81434e24f902b8d421194013902b0c4532d629a8a670106017466c8499196a0b4417682f705f20bcc63c8c41194e3174071821903ca434c6669127089e4362893c05d01821d4437c85970f1e3cc43708cbd218633b2869c4870ea216846764cb5893214d466c8a67010602cc311863918f23e6c6768c5d196a0b4c07186270b2e017482d8ccd0dde310410c90310ea21cd4227878d0e820a7a82dc0e3090e0da265ac1e521a516661dd8c908aa302cc1d745358106079c89382d105da0bdc17c85350dca319c6189141195514d689382f305ee0bb416880d50a6a14dc0f380830d4216647ae84611f8211cc23283c90b3e44ec256805d0c3a165c65a8551187132d602e848d20b632d289dc0e301b62d0a65ac05d0ec21cd420f8433206230d22cfc53703ce020c02e8263211e314c06d8033091a44ea2ccc2f305ee0bb416880d500ba315c6388c3b01c608642a8861b19ba45046628f31196a00e421f80750dc21e3c398903104be167c2cc8360a283038c24685a106d1154610c861d0b2e15443a8513b886644a2899c43314d5449e29b81e7010602cc02e91330932188c31386290c72165c7cd91271942315c63883ab01c60b4c1d8830f0e961d3c3c6877b0e6a1c0481880c1187612343778cc4a24f1a8489351338a6e02cc35084990c46447c893c465004e40aa88fc0b30932188c31c8f9b223e035c034806b215d3e6e15480251f35447e6388c5707261a8c35280eb17ea0f1488ccb53059643861578a60a0571a8480d84609f371a9415282a901ae08947cd5001802a1072533ca672056033417c9001194d40ae059902b21a70ebc653502b870e400462e80250551299e0d181a501060174533902b05a20bb417c82f3052631448728c6701b600cc157906d011d40ae24c80b30d42188c815846108ca12c4839c02701ad40ae5338537016633461d78ca094cf14dc350838714ce009401380cd019e0aa4668500181661a941c38c5d05e60a9415482250932400280dc4b101ad299e29b80b30d4a0e1c533830d05e60a9415482251f2e331424a90018c46035c31c8f9b81d60b3a7cbc2f3055200b4350849f08c932663138c158b2e1d42533c387091a106429b808300ba1a8424c819f18ae2f84131846101c200cc233907305a20b5c0d38622833f1264330865921ba0bcc85640b585e60aa2059c0d101a602cc0cf80e301b602d45e28b311f823d5488f46058c461bbc31c8c6e87473f045ac4293994e2d1c29b8a6684c7317459f85371f82315a0d3c639189902d60cf80e301c22f8c05a8fdf17cd02d60cf80e101b62cd47e08bf5016a43745f081a7180617943508be904c60e1c1e68a3117da112423f8a2084c7067c07080db166a3f045fa80b521ba2f840d38c030bca038c5f180af0166401c5f48605070e2ff40fb8b9301f6098c1378bdc84c7017401b821721a60a7a0d3c19f01c2034c06891190c45067e05a80b301a60344350819f034e2f447ae86ef223d08865dc8cad01f60e1c0d741a7834e067c05980b521ba401c0ec80d301a20174350901b03f207dc1d18f970442098c7ae8293182a1c6c3c886fb018241548658387146240ac3088c02982b06ac0d680fb070e2e82149c0d101a602d40cf81f9074602cc86e900703b201747ca8293018108867cb901b03ee07e40d3819f016602d486e900703b2034c02e86a1037e30541108c951eba415486580fb070e28c40d786110e3a300c485878d0386111c3698b5f143e400464c4c9597e20f540e19088844306fc60a8f9701a2034c05a819f203607e41d181f7034e088405990dd200e0764062805d0d42030437c86fb0f1e1e44370871b0e7e1dac7cd8c951eba447407d81af070e2fa465090e102e244240038072a23b2e845d591178dbe442264acc9f070e325260acf9701a2034c05a819f203607e41d181f721ba3e5460a501b816a437480d8f9701a2034c0cf83a308360b7c1108fdf189d406e7cb80b50442) (ReplayFast.packedGroup 6 0x30e22d4c05d083a109421985ab18690c3635080b3093a11941e4844300ba423c18687610f1a1bf406082d121a6435210ec1e5052602cc0d38897043a123c1ea848b1f2a01ac27d90dd20aa1b341b28bf5203231c41739104843b225c17281e50526020c02e80c10dfa1e343b08711043a437462b85a918aa13ec5cc80fb09da05640ba8c5a8b5343741e7830d80ba107421b90d8843b225c172808303ca017406086fd0f1a1c441498923061a16a4533821d198a13ec1d18baa843b0a4c0f282e50106017406086fd0f1a1c4453385390439299e02e8c3909f62e5c07d84ed02b205d461f421d85ca017406086fd0f1a1c4437c878f0e8e0e4c53380cd22ae13ec27691591f060a9c1558309061628dc3008751043608727c1c6fd0f1a1cd402e802d042609842cb8f82a2b301748898c75173605d40af51578dfa1e3439a86f90f1e1d1c37082e501660174637915305560a9c0148213044a097c60c83651f6e2ea48aac16902cd454e172830907662fc2533c0b3054a0aa41558213044a299c2508f9a94cf1bf43c687350df21e3c39582e500ba306401b823b04c2097c1998a668b530b9404181e500ba030437e878d0e6a1d8420c85a918761b441308017084916a6041805d01821bf43c68761079e16a420e843722a3157c61f4f8d8df61e4436786f90f1e1cac370808300ba0a9415482ab003e00a41098225180a00dc00c8071047601d407b8169068a10dc2198b6d187e3e3461a45a9879e017406086fd0f1a1d842d4444984261d42186c08300ba030414980b305ce0adc2cc82a505520aac0128213061a44142248cc4a20b128459cc0f101ad112637d87910d9e1be43c786ed0106017460c8b4f006e1122186c08300ba030437d87910d9e1be43c786ed167200dc7e18c3b16760f3c1864fc380ba3f0a59cc6fb0f221b3c37c878f0dda020c02e8c1b16720f3c019830d861a023a491c2e50106079402e80c10dfa1e343b08c571852248c62a84fb2209248e02e904a912f0a4c0d38c6119be4374624892307aa113c27d8bb9146e03ec1b28c03136a068c44b492398c2437462483930d5e0794041805d01821bf43c687611246335427d83a31771248e1e78923214f10dc81dc55f19d1248e02e841c8a6b1bf43c687350df21e3c3708c6121ba31241c986af0166017449182e7042a3edc154825f02d20094014836502ce2ee20d3c1e501060174252853521ba0bdc377862318aa452c85387610f1a1bf406082d7034d14d605984a503ca14d48a4903b229613ec27690e31852316c5cc914f82ea45361b2912ca29722f40cf8c54917b106424388bca2930b5c1708c2aa07702cc29a84a503ca020c02e80c10dfa1e343b08735214e44cc62a903b1f970bcc7e55133894a079404184fb21c630a4882c3a31731438e1798f9aa077017461c8c5505e640ea853c4a500ba429c1e78425083a165c21b862705e643662af8c5aa14f106445ec19f18ad14d6252847b85da3d521d1c0fb06c30d9405c42938d4214d414983611eba333423d83a3197a329c45e81db17f922f667788bd05be123c041805d04323f0e2d58750997b0e8c04181e519790e8e06d83a2997b33bc16f86a11eba3334247805d01821be43c786ed197a31e47e08493176e2d6265ec6a11eba32f46778ccd091e0b7c02e80c10dfa1e343b090d919de3334247805d1f86310223dc535052633bc35083611eba3334247808318ba437462082e30b56438c23d8ca703ca429a871c29318ba0d84071914b05ce31e2853ccbd0d423d745358ccc997b1a847ae8ccd08663cac65e436185260d840708bfca013166c51e4fff988233bc3308659199a171c676c5ab14791666173910486c30a4c66c83610b32329a45ecc41117a002a2ccc5350526002405982eb0b320eaa23dc0b31ffd0d8629a829319de122c041805d03ca0b9406086fb0f221cfc1b090dd201231721b0c535052633bc245808303ca017417280c10df61e4439f8c4106c231742f2838704320a7a1b0c293188214d4677848b0106079402e82e5018214e423d8c7906c218ac6764cb58bc61932612c78d0ec2412a2d4c5ab08490d8617280c10dfa1e3439a8fa305560a9c109875104be16a42d1836088f71bec3c886cf0df21e3c3768293010601741739105054a0aa45ac82ab042600cc224d127011e1124186c1a100310a4e29a80b3196a0c3423d90a7184a036c14982f520e6002a612c30d0a6a32d423d90a7195a0b7c89581e70106017435080c10df21e3c37690e30016319c6128292976f0abc5db50e3996a11ec86cc0b3217f0ba483950a783ce020c85f82e921c642fc17490a6a17f42fc059806901b2407a85fd0d9214f1ad489582dd00ba030437c878f0dda31fc35087af184b0abc2498bb7a14e449a23dccb50a6a11ec6128bb701b60a4c17590e2976f14d465a847b184a1a8406a846507b20f24168912b03ce020c02e80c10dfa1e343b090bf0a6a32b402e86e518622edc64e4c258d42035423283d907920b447ae912b03ce020c02e8c250182036c35a87ae984b1ad437e878d0ec244ac02e8c2519a911ee65a80b308f641cc871447b861a14d423d86a1196a3d7489991492256020c0f38cad05be017406086fd0f1a1cd484a8009186145260048c9ea267436465a50738d4241ca23dc535196a0c340f38083070e))))) (q (q (q (ReplayFast.packedGroup 6 0x32b4005848f18ce33445f482d9086e076c0be891981821be437e878f0f1a1b843b08073000e107229dc0b30342020c17b86271eaa165c86990692176319c89e8cab20b63282222c19d19ca0684149808300ba1114656848f197224643b0878d0dfa03040ed800917d1111620c8293016633940d08cdd088a121c84684370a76334417c902aa11b339420c819d19ba111424381a103361a947c182f905e6319c6508c511f822d1c16581d317d2070c15788909f0710648574cdd8cc2196416890ac888b10641498ce50342198432c8445086e334417c90ac99a3157c652444588323394041805d088a030437c86fd0f1e1e34370876119ba1072222c1a103b642bc17c8be8833b10640598ce50342020c02e819d217e0ba42228cad07aa3d5416f906901823e0c668506983b60ebc5f44f83879e017437e878d0ec2448c20e4f55a1ba0ebc628444585d23d520cec41919ca068414980830166017410f8cad091e3e0c65c87610f1a1bf406081db033a2fd45f482eb20e506760d0841919ca087c656848f010602cc7c1805d052632e43b0878d0dfa03040ce81a503b61d743c786ed0336110c222830d011200cc048844b03a6230a65cc48f0832017465c83c9079e3e4c368853b08453e4e35084649f070b4435780f119af3e4c06b4cb9891e017420e8425086e16ac8a84c99a0d228fa48cc2d905c630aa0d0c2930166068406c80e101c6036c5f1830d070e246424b88c521122fd45f88bdf00d613ec64c8b931806290e1b28a218bca26d248cc1a101c2036c59a80e317c60c341c380d9016633944628fc10889231603482e901ad111620c86610cb2087c2e38bf518062f7c2f28cec861b2f842cc8b34843f198432c8f82843b1cfc10f41a1852602cc350821d070e0c342218f5d093a11840d08445118a42fc85391530c22242a462c6a1052612742328f5d0166009c147819b0d4a231464c8c6f2112022415782cb17e2074c0e1888e918b1a8424e84611eba110c0cd86610cb2242c2e39089011212b464a81d3216e2312222c1a1052602cc186821d070e123c22283970f930bdc86943978d42127423283d9004e02cc2308387051e0e4c35186a519323f042af84ad05960f141cb87af143624641818a008f5f10dc2198cb8872f066c0e98c6b16862f8c2198396888b1a84149849d08ca0f64230819b198611dc3d784331806074c1cb41a18d420a4c059830d093a11941ec83c908c2119c7ae821d05ba0794041805d01821be437e878f0f1a1bb43b08711088a32c401c81a114ce42fc6379089055e024a0d0c30d0d420a4c24e846507b23d741e4821d05ba020c0f2805d01821be43c786fd0f1a1d842228cb100721bec3c886cf0dda086400c81a12119111602e841d086e10cc2af8cb8861b08740f282930166017418683d1088a331403584fb09da2eac66b80fb02ea0564386878f0e421f245fa820f076631c417491048ddf0bdc37747c997560b748a68c3a888b0a4c10e830d07a202cc242838705ba0794041806d091611142278a210f92436c85383d521b213ec276870d0e2612b4257878f0f0e300c5d78a4301ae1c843a182e9041e0a741818c7ea14f0bdc85350db8f9202cc24290db193240ec62483651369436e1c990daa2a70e4c3518c6f17e20f1489bc3b31419429e25686229933198432c82ed0c4e44142e143d183ca017420c848707aa14ec2af911f17ea335c176817d18e20ecc03c8fad041d0c3610e82dd03ca0a4c041805d01821bec37e87910f1a1cfc388830d07a2087c66284fb175603ec276815902ea335a1e8c30d043a0b7404181e500ba030437e878d0e221be43c7874707260a4c1e890d9214e299c64c83a3198a13ec5d550a785ee188c31390a7226d436602e8cd5207613b407d815902ea33a2853c2e905fa181264cc29307a2087416e808303ca017406086fd0f1a1cd438886fb0f221cfc1c383930d46299c10c829f08960e8c81d8c992102187425683c514060e747d5508180ba305264cc2ed193140ee66a84fb17710e8e0f28083074532661e880b3193233547cac06b2209326602e8c9887a312842528cd4861b087416e808303ca017406086fd0f1a1d8437d87910e7e0a4c2a7830d043e14ec1e8841c8a7710dc2af8cd687a30f4429d4ce5892e0a4a66ec00700e9087e1c382dd0106087a61ac6b10c990c3666e830d19be0bdc88f430d843a0b7404181e500ba030437e878d0ec21bec3c8873f0e360a4c36f830d05ee30d266ec21d05ba020c0f2805d01821bf43c6873519ca30ec81885a119b9339610e82dd0106079402e80c10dfa1e343b086fb0f221cfc38d82930dbe107421c84370abe3392186c21d05ba020c0f2805d01821bf43c687610df61e4439f871b05261b7c1864f8385da42b261ad0a70839225e21b8ce8861b017424b841d084a10dc2cb8627207508760f2829301061a8410e84431eba1274230846508ce00b41ec830d0b523e5c15482a705ce0aac44b890b18de32c401c90892102454a44bc6a11eba123c66187af215200e487a80928b531a8424e846507b202cc221839303361a8c8478c53091e10cc6308fc121a62cfc0e982ed17c20f140e18c4d07662322186c6a1093a11941ec83c9004e00b47ae839300ba0c3486e8f9705521abc17380c10df21bf43c7878d0dc21d8485485a922ae) (ReplayFast.packedGroup 6 0x17481885970b421874314830f220232aa0cfc4190c0a12640cf8cdd18a2079464a843918bd306615590028c0b040430280090aa21816080800b0106017463381e50c0a31fc17280c10df61bf43c8878d0e361cfc3b58711183231bc8198cb121ba445c6264cb198ce31fc0f28c2b200232f260cc10118ce0794041805d0c0a31fc17280c10dfa1e343b086fb0f221dac66490dd189a32c460c84370ffe157c63a4cc998fe332424b8cb88c0b040463381e50932415486e82f70c0a3134658843918f94156080849918ce079400580830166017435091491856030437d86fd0f221e3438d871120aa31bc81990e32002313487e90bb18f141560808c6703ca002c0418419033e313487e8cb1035e06b421b843301e603dc07d81bf18ea31ac5ba8b9b0306015c26f814aa06f0e1c1b289aea0671a84819502f87320c3a815cce909e60e8c5dc44538106017406086fb0f221dac38d800b0062001c001803308a606ac8018b5f08ce06fc15580a6a007020c02e800b22023e92800c4fb09da45627f2c0b321c533963149101061d33363018ac89993319c63f8cbd8d6a31e2658c08300ba040489e80c10dfa1e343b086fb0f221c6c147800b21fa400264ac08300ba030437e878d0e6a1bec3c8871b0df21e3c3a386e1001630a462890a700ea165c00180050c3a06bc12f8629072a0c3a565c6a1159a18345654c1998ce1ad463f419d80ea1b843c7875d08390406059819d00d20ba40808485167104060ce82e9016604040f290688203067417480b3075e04040ce82e921ba01a400580b3167227ae24b84990a6a225c49cc6b50de9225e24a8c9e8a6b126424a8cd48207125462a4101833a0ba405983af033a0ba4080806901662ce2080c19d21ba020c02e810109323f940608103092e329a081c6fb0f221dac24c819d21ba125c3ff4101833a0ba486e800b010602cc02e84991fca030437d87910ed604046288cad20e61fc465041018106017406086fb0f221c6c00586a10a6a0e1c51890d1035e1ad43598cc30206040479590ff0bce193237ac6a1199a31746778f5d070e1bd466c47ff8016020c6778c5d197a33643f8c3cf221114d635a85348a7707940f38ca6833b02cc29d819c8dbf02cc17583ab07762f9a1e9c7ff0181067600580b30d42067407883d3090a11ec8658749205d0f4e0ce80f10016020c059805d07a6329c5f4849703b611ec35787490182327c37e84fb0f1a2e84388908c87a70674078800b010602cc02e86a103ce1b7c23d86af195a030437d87910ed61d2464f806b1eba328406b82e707a631423a4ccad18621a843308659083216ac2e387f1159228bc06b860305ce2b2c6288317052a24e236fc19d1862020c02e8493092a12646508c9f0d5e32b41e785ab01821bf43c68761083e10e4655419d801602cc35081e50dbe12143a4819d112e28547ae84fb09da41548808c190d9a0d9430889ea983301b486c8ce90e1a400c601878f2149285635084850016066c1ea8fc11e56157c0e98cb1192a332421e88d2912f1a84059800b0336106424783d520e63cac2af82e70f5e442c50a47498d42225c8958cef091e122c3a48ce4912f121423d46df83ca020c059805d0dbe125c0ce86af01821bf43c687610e220a4c65c8a670dbe125c0f2808300ba02cc005819d0d5e030437e878d0ec21c441498cb90df21e3c39086e100da0e8c2af889709f62e4c5d79101041d225e5f88cc902fa08247db81bf038630643c28b4e8527017486c855f112e0a4a7cac32505491b7e81b847b1f2a0794041805d206e11ec35780c100161a8481584191eba1b7c86d8387073628c286dc06b01661ad462e90bf81e242b236fc1e50106017406086fb0f221dac39f871b001614d448580f1070e086436f8453035a0a64233808d037e0aac0528b5ea057002c05986a10cc219642e38ce5217e16ac3f88ac9145e0e1c35a860318ba40ac56550bf8df61e4438d81e50016020c3508cef0a6a0e1c0d78a2f0d66040c08085a50c9940de24c86af206e125467250378cc2196420c85c71f2a0794041805d01821bf43c6873501aa002c35090bf0b5628bc1c383a10d6a317481b8266a17f0794041805d01821bec3c8871b00161a846778535092643fc1c390bb946206bc2f386b30206040432650b78ebe42be3c8876aa15b0b9c06b5001a00206ba815c2e72055429e02e80c10df21e3c3708075000a1d42815c2a5064f0c9c06b4f9598821ad46244f5580a60282672cccd0d6a3352222cc290b322cea149c419083a108c1e483cf1f261b4466f41a1968e1664628400b81660a4c0d0800b01b203840718be917c60bac24b8cd6801702cc7aa8ff11f2a3d5486e800b19ca06843508c9f18ce3d74377860f219611127cacf550166339407888c49eab3e547aa902b22414296390820ea11b03ec5a5502b9eaa02cc29d4f559f2a17fc00581a10d42327c7aa8f5d21953e560d08cad1f2a32b42a8c2f90aa13e5614981a119ca1a84059847b0016020c0368c31193e319c6688be91eba13ec87190a52006076c6508ba118a2111422780fb04322d2c38687130f1e1e1c39087430412068c14f4f558d5e111229dc2eb075d111600582930342020c02e8c9f09f613b45d08ca501f6078c0ba8fd8833b087c1768f9480170a4c67281a1010601740ce84450a76)) (q (ReplayFast.packedGroup 6 0x2b34304891c861b30c465686a10cc219642e38c9f0b562b220d6c19f0016040407086a1070e28c41868f5d035a0e5e2f28bf4835b1a84059810101b2002c0cf83870f8601bc071828f035a035c18d863114650c36350800b033e0e1c0378a310cc219642e38a2f0c1a31242cf8cd4835b1a8451886610cb212544f585c7145e18340d3c59f1891067e08080e301c22f8c08080db01c20c32037c10101c6036400580b30d421a8c24c847b035a319c1c387c301ae0bdc615806f18de22f44d783c122260de4423816709e6041463a817b16e901be24c847b0202038c05980d922761a8400581ad18ce0e1c3e180d705ee30ac7e08c71016202b4041805d0d460f3c45e89af0782444c1bc884702ce01bc079841d035e3fcc3af41018202067c0048551033f067c080800b0d421a8c0d3839708ae0f441c38a310c220f1460184538766281a1e8c19f072e44ac35090cb195a329c7ae848f14290e5e0d3819f090a02cc1cb80690dde0bdc86983d1193e121c65043d1890a188c05990d300161a841c3911f1462111c06b84b1143d0e5e0d3819f017a02fc02e806d072e248c8728c31194e327c5f484fb09da2e845d780fb16961c34389878f0f0e1b8439b8071206200e42cb8452872f22540d3819f0016066c3508487091a0e5c6538ca117d23f04795855f03a62d1c3d781c311a50e5e0cf848d090e0404005838712720e5c1e84939851e1a843528cd91f820b2c5ac82af12352256080889518cd22f688089c0834f067c080800b0d421a8c0d3912b08ae1814247848b0ed628541e283b51eba16a4650476b8d42402a302c6a3195a0f1460185a98766270222bd03518fd069e0cf8101016608846288457211e110c24481a718b9115e24688bd0b523172110c48521c506b68718c4c833f04040cf80090aa2067e30281010016020c02e86a1192a067c86e860f01821bec3c8871b0e7e1dac110893914ce06b46568c9f1eba32842f2910908ae005400b846703560a6c0df82ab055e2d1c07580a4835b27ac3078c9501061a841c38a31035e06b400980f701f606fc14c82ab055e0ab48448947223a1ad42f286f509f63312533c93904423254041805d0c0a04040cf90dd0c1e030437d87910ed61be43c786ed00161a845338cad0fe232847e08493176e2d1a533c93904423254041805d0c0a04040cf90dd0c1e030437e878d0ec21bec3c8873f0e36002c3508387146206bc0d68015002603dc0df829905560abc15689470c1a10924a3cb8f16be309c02a8c189273067c86e8c511247040444ac00b07531a8c149d101078a2702110cc95010601743028101033e437430780c10df61e4439f871b05ee088414984990c4e1bbc2cb8c9f06d232aa149c2f700d2002c04180b3070e06bc0098299055e1264869862701ae447c2cb80eb16ba1bbc82d8b4e84430bdc86e84990c4e1bbc2cb8c5506d2317a0cfcc950c0a002c041805d0d42067c35780c10df21bec37e878f0f221e3437087470e361cfc3b5873505260ea41108c9f186232b47ae8ca1206244242cb83cd08a73cc464e422180160a3c4f586af192a020c3508387146206bc0098299055e422411089471891088664a808300160e1c0d7800301e61a843e180b300ba40c4038893902d2059c11043a985263254041805d033e1abc06086ff0f0e1de437c878f0dc2002c2298c9f07523cc464e803900ea10f465284ed0aa6329a229c293192a020c02e819f0d5e030437e878d0e22114c6248a671129114e1498c95010601740cf86af01821be43c787470c0a002c4918cb90b2e114c49cc6a10c1a18248178a3088a71814041805d01821be43c786e1121633542298f3100ea330c21e902a92470a4c0cf800b18c2423c2218923127132e606086f90f1e1d1c3a8821322020a9c658c2ab06110a4e64a808300ba067c35780c10dfa1e3439a86fb0f221cfc38d86f90f1e1b843028419052632c41c38c31212a32b2658c6590cc2171c00580830d4228c40d781ad145e004c07b81bf0c1a0a645c790a905560abc02b8b5f183303ac04f42938cb2067c33084190b8e1abc64a86050016020c02e86a1052630c46288cad0b562b243a882130c061ffe15382ab1f450a4e0cf8c950106017435780c10dfa1e343b08293189230a43ff8cb9112b1ad462047ff81aa124c7c683cf18750a4e005819f192a020c02e86af01821be43c787470c0a1ffc67286590cc210642e3800b0d420a4c2d58ccd15950a4e041805d01821bf43c687110ec218141498cef228233ca3ffc19f192a020c02e86af01821bec3c8876b0c0a035424b87ff18320a923ffcc611f6a1ffa0cfcc950202020c02e819f196244f406086f90f1e1b8444a8c9f186208648408f31193a430c65548958106017406086fb0f221cfc38d84990c0a002c1c381af035a004c0df829905560abc1568895197b017406086fd0f1a1cd437c878f0e8e3eac840839d21ad32c624c8101016632c48718c50996332540cf84990c0a0404005808300ba0b5c06086f90f1e1d1c7f2908f18523394041805d01821bec3c8876b0932002c311861d018e420425a80171f8932560f281db17d1067e0cf8101227a1814005808300ba030437d87910e361cfc64a8c31070e06bc0d68013037e0a6415582af055a225659d88951809325637e878d0e6a1be43c787470932) (q (ReplayFast.packedGroup 6 0x122c227860487a327c404386a1016606f408380f30a6a3ec402e80c10df21bf43c7878d0dc21c4446988471222424c5cb83d116d92446043805d01821bf43c687350df21e3c3a386ed05560024383830b1f4a1804880875104ca112c002821506ca024c5ca82bb1659211e02e8b9b16ea211c61547ff8d4202cc0de810701e63ec448889228a6700245ed8103178a2f4c5e88bc1010e122c29981e9001613ec5c8453381c60024383805d01821be437e878f0f1a1b8439a853317220d941e9825f0c02084c3ff453381c60024299810516c62b4c0bb8bbc8a6701ac004805d0a663edc0388bbf006200e4112802f07ae2f32299c0b300d64552149c07900de0024383829321ba040c7d88535112e435429948958766081a299c1030d4202cc0de810701e63ec420c83d500121c1c02e8533010e030437e878d0e221fd444a85e520be2e3a44ac05d20be2dc23fac895177114ce02e8c5717562e14042816d1fb10e6e6388c4d0bca31fa149c06f00f21abc14986591f621064331909700f201bc35787f5052710641ea800917b62f4c5e0839b0b56021c0048bc501c60da45ec4079801202cc350849900f20a4c03482f70dde2f447ee81bd01ae041c49c429380f2126403785331f62183c037849900f214cc7d880b31fba14d435081bd0046041c4a382f301e6452402e89c118522e5c5b68c3b010a05b40ac87130f0e1bfc14980c09383126435080b300de01e42998fb10a6a06f40118107005645244e0842d0dbd270624c86a1016601bc03c85331f623f7429a81bd0046041c4a382f301e6452402e8597138240c404282190e7242043bd871505262eac50ac36502c10a4e03780090e0e1a8c2278292928f02cc4a346df97521b7c5c149c196e21b7c5cc4533a29200245e28bd317a22f04071853309f613b45c88bd503d2453a299c0090166438c5e18219010e2f14071800b17ae40a465e41018a66193203cc49901661a8403c8fdd037a008c083810105ee251e06b893981d6075a080c49900f23ec4307806f0a6a1a8405981bd020e45247c182f302021d7661d8bab170a1b7e1b2816d2259183e0f481df172514d607080e317c504061e78487010e452435080b3037a041c0798fb100ba030437c86fb0dfa1e3c3c8878d0dc21b3c3888735020214d45cb905f16d914d635080b3037a041c0798fb100ba086400c803516c20d947d541018d4202cc0de81071f622dc45cc8101185101e624c806f00122f145e982d7010e01e417b86270b2e2f6482d839b83be2ef203cc3cf090e01bc0048bc501c60e6c03c855f17a901e6004805d086e10743ae878f0dc201e40be8bbc873700245e0808705ae002c5eb914117b10e5e89e860f189904060b68ad280df002438380b30d42067c0808bc9195a06f4015806f0bca0d9e8a28ca080df040403782e718a104060cf80b302020d9c86e82e907360e5a1b3c101001202cc350853506ce3d742328bd1005606f21b3c535033e1abc08080090e0e02cc02e86a10dbe3ec40de839b01e6041c17389231272179461d8bab170a08641b2816d02ba1c4c3c3873706ce099a49ccfb118ae2e640f48910924701745dc8c61189207a41b28fbf11a5244635080b3037a041c0798fb100121c1c02e8087091617946148b71173205b41b281570e261e1c37f80c101c22f8236fc00901662f44081806b217d14d60cf86af02020024059805d0d4214d42218465005a00ac1e48f8717b62f0480a848f084a1d943bd873921ce002402e9031178514d629a8419033e1abc32c86630dbe3ec484b46df88320f54004805d17b62f045e981030b560f3c15b8425177e1d9410a877b0e72098229ac659033e106433186df001224421cdc6a10735040e004910c8203002438380b301aa040486e8923020614d2491c0d5019e067c86e83970d4202cc0de802904da198432c84190b79247604280b8872f002438380b317b641cc85841018012125c06a870701661a840808535072e06f401482a90207040c2f29073092a33121cbc49517a1040606a80b320e60024005819f0d5e035438380b30d4224747d881bd005203cc08382a90202038487c83971805247624280d500121c1c5ed8bc117a642c4043859905522cc410980db1f85040624280090e0e0174080808501821bf43c6871111a6179461d8bab108e2e12469c05d17722e3c4238c488203121406a805d00da04046148b99010e0d94060901320f1225e0f48bb9175622562f28b98908f0d9482e47f59f6243323e1cc610b5630a236fcfb10a11167e1708c288aa316845ec439b9fba06f401181070736035a23dc03507a305b4038439b81d2075a0d6cfe90dc1067e24c847a80df002405986a1179201bc6284101801202cc3508bd318ae01be82081bc801707a40f68bb31f622f5a004c0b302020364005806f00120be424c8cd680df002c08080e10dbd002e08080e301c22f8c0cf80b3001601bc35086610cb206b403482e920e60e6c6568b391942125444b85e5195616f42cd8ac8873702cc0058101035a0ba4839819f01b21a841c38a31118a125c1cd80b30016040403780d9035a1a8446284950ca2198432c86a30d4a09bc13a858f19e616f434c8a2d145e172c51a41ad833e02cc005810101b601bc06c86a10cc219640d68b47195a3f0465085e50fea0c3424a80d70636) (ReplayFast.packedGroup 6 0x33541b28cf30b4226cc4f4910b034616640e988b28d63002c069821f0d4607dc10e82810786067445e453397560d944d989f7070e0e643018c57138a3e544fc430d86ca1acc1c38b98852714cc0d0c3871441022e0048b01070e1ac2005c00b00120a4a005c00b05ce0aa4012855100160a3c18681a1056e304c01e8c3100c2067c8658cad1942020c17382a90426327c1e785ab01162e8407d80190d9e1e443af903e81170024586800b05ce0aa4012838301150c3600582e705520094186855181e214ee24a80d6861b002c17382a9004a0e0c18690c8870b0e1461a430d80160b9c1548025061a0e0e0788367892e035a186c19f00160b9c154808b043b002459381a78d6a2c7a0d2cff70de1022e01480250cb2198c0b3818709fd01be83680928017198432c808b001644340f281e30a7632846188c51195a2e8427d85e50b8e327c18685ab034a28f2005c1a7179207a4005806f1721069e0f281e30a762e84037c4fb00dd022e8038009034e0e0c88685510e921b941b38387011630ec5d58cdf00c2086407d8365136a1834892826681170e1c1b386a10d6203b4045821d14621fd42f28365189108761c386b101da022c3a184ed0eba31245cb8c3f043a017c07d87910e1e05640b98bde8ebb0d941408b9e8e8714dc5d283651881022e1c386a10f5a26bc4da844f0fea179422880fb189208641d181610e261c443c3878d0dae1d0c38e8019053206a4018808b055606fc04f8b5e8e9300243a486e58dca2c323a4c659070619842e38551221a069c1c3874918762eac66f86d106ca26ca3a4c551070644341c381a70d6203b403286590d46198c282852500fe0a04024804720c60f0c7fc86df91520e7445d46b386ca2ea45dc87f519d91ac60048aff15e2290c5934551870644340d3836700122c046288c291732018407d836502c21c4c3c3873704fa14d6604821504bd14ce63086a10cc2196462a85c70f8626cc4f489f707a30e1429c86b119690e0e0d3800905da0f4429a8af282031acc1c1810087a30bb40d3855107a201ac251910505da14cc36f46e58502320a36fc0090d422bfc5788b0d1e7240da2a8c2ed00122c0429ac06501da0f4423dc4a301ad0f4632c866300de14220d3c47b033e44342a881a709f6106429a80ed00ce0d9c35086df19422fa43728cad0bca035c83283d111da070c5a346df89f6106488690070dbe1d2435a876a8e930e1c27d80ed00ce1a8424585e50f8e28c429b821d01ae2ff43c886fb018203741e88b588dbf0e1c27d841901da019c3508c031712035c83283d11182183e0e18b5e8b3f0c6406b41a78cb219842e3853501da069c6508c31193e32b43a485ab0bca167a0d3c6590cc2171c0768067070e069c61d8cc519be16ac64c86058636035a0d3c3870cb219842e381a709de18142f28a3d20ea41ea302c6590cc2171c6248cd519d233cc21a85a11431069e1c381a70bca1ad47ff41a78cb219842e38cd519de14dc0d3455188f6067c24b85508b3f28f40d1906511ed154624a8551194243fc66c45518aa2329c67783870bca3ffa2a8c6590cc2171c29b89eb034e0c342f28cac834f1a841c386b5034e28ba29ac0090d42198432c8aff161a2c6459383870bca28c479c84fb0b8e33b458a453381da035a23dc00916020a0462743d181da4194189906a86cf0d9c16e82db18610d9e2cf8c5085272bcc1408bc6833b14dc6484103988202ce29b88bc80f30a640098219035e30ec29b8c4080df129410f40098012430405983af0013002405986a100f22f240de802b06ce002403c894d17921a8405981bd020e2df40b6806f0a6a431c3838087020630c486e8c51072e17946568293033a44fa149c485090e1bbc64f4103801201e44a68103033b07745f4410380de01e4004894d17921a8405981bd020e2df40b6853515a61b843c7870d01e601740ac407980de00240598079020643741cb87c9033a077c3078fb1177906763508f5d001202cc32c8663033a0f445e8419d8d423d7405986590cc611ec149800900ba067223dc00900ba3ec40cecbc5200e2f6c071848f01821bf43c68761092629747c941038d4201e47ae800900ba040c05680bd001612747c9860f07920f647d884ef179a2f443d780390339040e03791490d4201e47ae8443001202cc081903317a230e40718fb1037a041c36f410380de01e43508f5d01661964331810307a33ec4149c1bd0056119424e8508820745240818443001201745ed8bc51782405424780e309263e4c1ec8bcd0866429c36e800f04c1040e3508f5d001202cc02e849f1f2e3e4c01583d91f0e2f345e28bd117822f0c01c843301c601d4370878f0e621544818407980121c1c03c83d121ba040c7d8889700f20f4486e81030d4202cc0de810700de14d47d880090e0e4354149805d08f6242c5d58b8518ae00d40b680851fa21844060447b80f20f4486e81030d4202cc0de810700de14d47d880090e0e0e6c86a805d00da1a8c04387f508f603041ea84890916113c5c78cef02da13b41e28c0303260ecc428447b80121c1c86e87f500ba1be43c786e10a66179423d8b708a671be43c786e100ba11ec5c743d1852601e403786af0a663ec4307806f00f20a4c35785330d4202cc0de81070a6a3ec43ae80790d5e01bc149853300121c1c3ff83d108ae)))) (q (q (ReplayFast.packedGroup 6 0x69600582210d460f1414c86a50596074c1e886d90d46002c1e2914903490f463508c6117c22cfc1d9839b8386232c45d83d111990c060048b2716022bdc2f28387226d0a661cd90fd21bd088614c82f30552084c15282ab001645240f28083060230ec6388bf500c20ecc0728fa5225e0882180c00b05320bcc15282a905560c042ae853282b7165c1098025003e45240f28009160a30ac5cd911300c203ec13387390ef601fc38a816902b514ce06286a3078a009400f914903ca020c0fd84450a66002458f84890c1d0c0635282f3054a0aa411282cf004a0aac110914903ca020c2e383010c1f002457f8af7209201841d98fa48b8f0024582830181ce42aa14cc00b06020a6461d8c57043201846388bf50766039489742998602034c06886230c52189c2cb80c50196002c8a481e501061a8c1e2807903ee22f430785c7070e1ac4023807f02d21bec14c8bdf208e2e5c1d9913500be28343a7844f1f650a661c381e50106018410c90310e721cd43bd878d0e021d0414f8299089e0aac060906b01ca06fc8878b928df745240f28c2b1736444c03090311f9a43ca358c00915fe2c1457b8af107660d944d345c783ee171a307c6a300160f1418080d301a2189c03c81f7117a165c8a481e501061a9416581d30b8e0e1c30786b10db32f7c8708b3a8d630184818821900c21ce439a877b0f1a1c043a0829f0532113c15788930181183e6158be322261ac45a145c7a29231346148be1173201841d980e506ca3d5a1d4c6a50596002458085c7160901e60058079188214dc1d4430180160c0430746d180ca01fa307cc57187601840048b1900ca31c42ff914903ca1a8c1e28bf50766039422980e7008e183c2a7807f02d2083c392878d0e6a40c433f86b681170194045460f80122c6403286a301161592229cc5718e21a9488c43d581821bfc3c387790aa50c06005914903ca020c00486a10d460f141808aff185230ac5ef806501de0e1c1d980e50f7a2834503844f01821be43c78721041a083c0e081c302d22db459d804f00fd0c06351800b078a45240f2808300c201e42af81a501d60f541c382190c1e1b6445e871b17f21b4422986fb06020a643a0878d0e6a0e7412f46fb941a112c501847f17da280421d8c0088a708641c3806103ca020c06083a30df6114c5c9471b80c212641d980e5141a112c2278a03095a305430e46d98abe00243508af7163a41241d98a0d140e112c2278a03074611fc5788b11140213ec2178b148c1f002c030807922921a8c1e281a507aa0e1c075855f00122c145f18c7500ca011c45e86d10c1e1b64102820318ca443c5cd86f5830a01fa36cca0d0896280c23f8c6b140210ec63e46d1889e437a307c009160a08641c3806103ca020c06083a30df62e6c229c7910e7e0a6415588ea87ab157c35183c5229231345f08c5b0766039445e83d5141a112c2278a03226611fc62a8c53085e28021eac1e50106068c10687270f0e1bfc060844f1281069603081e501061a9416581d307aa0e1c10c81a508a6183c59a82af01be247c14c844f0db1183e2e3838708a6074c1d980e514c2283445d82af20ae113c7fc804b07462cb40bf8f2c8b8f002457b90e115d106961c38009160a2f8c5a181c3111e0ac40d28c0c87ab079404186a1189a2cfc5f081c301be0ecc131c20d119a232c393844f2089087e37f80c080f30184351800b078a45240f28083043e0f541318387088a0ea429b8bfd07660394506844f01821bec3c8871b0e7e01e41568c2104fe3242222c0b318f1098e04486a3078a31345f082630b510f5635282cb03a60f541c3844508a614dc5fe90e116b1114e3508a0712360ecc1578b34888b1a845f18b4318f2070c29b88c087ab1a846268b3f17c231740e183b30a6e232a10fc0090d422c045828af71e720e1c22941a584fe3192045c52500fd002e00580d1018a034c0ec808b17922f4c5e0808700c20b840cf910d17b60adc2cc82a509162efc59882ab007a069403780dd1779069623383210969022e10f808b00122c641408c8c8117002c068808b055200b432c819f034a034c06586610b7e10b2045c00b0b8e199432c8445033e069406280cb0ca21984351866301160f54023827d00fe16fc0b482811e5e3cc41ab83c3005613b4270819502a206fc62783870c1e1ace2f290de8c1f31245dc8061221d0f5604586a303a6183c1c386b30bca28dc1ea8a0c8d6731246018b5f17720d94358c1c31151183e3508c6118522cfc5cc8be106ca070c45788a907a222d22e3c44503f6002a222c19f034a106400580c501a207dc10e90650b8e007c02382a90889171e06280cb0a67059403f44458d4243e41c384450dea1ad4460860f1805111629b8b8917fa2d642f281c311850f5614083c285271a844da89af089626aa0d2c1a5043f002437241a58cb2002c069821f0cc2171c06881a51876337c368853301a6087c66f81f72139069600580d3043e1abc32c86610b8e0f5481e808303b2034435886b305260a3c15b8599054a0aa40e982ab04261d0c3a48c39172e2f7c2228c05079e03ec0e1803d01ba00640d2808e8e930d945d48b93165a16ac06e87508e870c3483d9075061b1a844d989e9034622ca149c6590cc2171c149830d187230a462283870bca4022359c6590cc2171c3508c491772) (q (ReplayFast.packedGroup 6 0x8740b48c8d1f6206840cd87070fea07a40d38c2f02be1c4c3c387371f5614d2131c65904363ec433181071f0e07cc368818d0a050876368821b80921a84833410388962e7c08181a786ca30ba081c1031379068602f8061172d02ce0cd870700122c640cf8b270bca2c0417382a900523e1c0f981a68017002400580b315e609e45e340b38166002c0048b0d04f2320a059c6a303420f1400590dd00121a940598b1918e22fd462b845307660e1c506821b19be180c31f8a0e8437011c86e80690d4a01e417d8273059102ce35181a1078a002c86e86a504360874131827305920a640598c03184e0ab4530426383ca1a8c1e290dd072e401c3528c4d18c22f8424580e5076609cc31f8c5f0c561f542d3421d8016068435183c50436079486e8397200e01a435282f700f212643118629043a0e1c131827904e622f41648301061a0bec149836317c6037c59a436381ca03745a142fb81de0bec03f430d890e113c8a9430180c6322217dc0ef0cb2198c83581d120ca0634282429381821be43c786ed05262f8c6068b43038600f4158808e8527415c7d142638d421a94024804720c601347fc84831182230c22588be843b31345f0914b18aa03940318fa08437437400486a116022c1457b83a9070e0c041d98079141a281c58a844b14062c8c23f8a0108622c420d0c00b0012086c00580090342067c005827700122c9c00490dd16021a8c13a83c30165086e13b8b0c834309dc58c407989461bba005c079178201845e9808700162f248a48bc50e0e1a8c1e28bbd03be0ecc07281a1221a2f6c24580c10df21e3c3a38fa5226a0aac3008449054d06865e48bc10e0e06840fdc44f0b51068607281df010e07ec31481a083f703940ef80611f41068603084990c46187417985972235056e0268f2c80f301e40058ca117d2056c8658cad18ce03940ed8c3105aa018404186610cb21a8c352863f0b7e32ac0d0859d20fa14e43a883d30bc6086c340864c834332b463386610cb21a8c352863f0b7e32ac3158aca82b7320c6338be918620b540308009161a07ec077827f182608540ad8487193e0684314821c82b70024586827f1826085425280e503b60b5403080830ea23f2c0ad422185e6189a10ec0e503b6002458684fb19a22e8407d817302b21c343c787210e8e082418581bf03860aac8358b46834312940ed80610c3a165c66884fb04c22e8439c80fb02e61dec38a815882b7314407281db05aa018404180c102b6039416a806100120684586415b8dfa1e3439a84a502b507ee5f481db00122c340328083194e122424c80ef043a0bcc1548f9b003e1bd40fd421d80122c3424c8c6701ca018416a80c10dfa1e3439a8c5102b6068613f85a682b70b5403086290c3a165c818410387320a4a059c3870d6501e6110800b2292079404186a3078a01e406880b3187631c466f8bf500c20ecc07290ff19b207dc5d5884906ca269c1c386110c06315c8a3900e816701e406280d10d46002c1e282210d4a02cc2a781f702060a9415481a502b62f7c6018b9306ca068451b83990c7e180c4db415b855622f429c914903ca020c0ad83b301ca212422782630bc608745cb83630341098e624821d80c23e920adc8bd0a7230ac63f9113034228dc793839913560274306815b0619068645e8539070a2122081c6a3078a452414c810317be2f846018b9306ca0682081c8bd03ca020c1d980e51092113c3fa805f01821bfc3c38753020617941d18c28820707946248c6106ca40b2059c6a300160f14059844480f31a8c00583c5044245240f28083001201e458c8c3b18e2337c5fa806107660394081821d0e4e1e1c37f874d0182182c89a410398e22fd4072808316a6074c0e188cd0c223f8203cc6a300160f1411080090cc2196403c82fb0166040c1318bdf15ee300c032804701ce2f9c1cd84fb172601fc1b2818b03a216fc600859d06190e6e0048af701ce011c04580650cb2198c37a8504870b178c1c289a684c745240f2808300120ecc072826318922bfc366821d0e4e1e1c37f80c100be40f427d8b9684c703941d981e501060184131848b01821be43c78721043a079404180e500c2122c06086fd0f1a1d8400483a315e213ec8258b1484c7018407283b303ca020c0048b27043a1c94393878d0f0e1c4437f80c1090e40ec07d8a14843b039c02384568207153c8a481e50106074c0818bdf18060ed459a806101be03041d186fd17261e3427d876120962fc2081c1e501060ecc072821d1676070c3d18102843b079404180610206070c5af848b0746030459686fd184a4182081c6a104c502ce351800b078a0884059821d0a660e6c081453398061ad45fe439b81ce011c35183c50736079404180e500c2452424580c10df21e3c39083b308af019403f8169041d0e6e67785370b5102ce35183c503a60e6c35183c501662ff21cdc6a10766115c059839b16b1115e3508cef16be14dc0e188ca85f71a8c1e2914903ca00245828c2b17c6115c63f8061016631e417d804701ce022c29985c709f62e6c88980fb2285171e32c866318de14142d5904f20860f42299c213042a0a9c15d8c0c87a3018413042fb80c207940418b4301ba030437e878d0ec20e8c8268b9a834b1a947f682a480f31a8c00583c504420bec14c8079060201940d280e706cd) (ReplayFast.packedGroup 6 0x1dc607d81588ed70be423d476985a6421c14d47619e9e05623aec1e302b11d6e1d883a48eaf2b7c038475587ae10423a9c3d708251d463708afb0df5087615782d3010a1c9c002821c8e9f405c0ac4749810a0ab410b821c8e873f24038474187ba0f6c336473f85f20eb239ec6e115f6056239cc0df007a0acc39347358ae200ba398c7371e9e05822d3c1710b4d1cbe821841e8e5b03ec0b0407980c201e210ec2d304391c9e040902480df0204037471b80c21d421e9c06107a51c6602486d08e27021c82d471185aa450236ec0630db91c360ee8f9e8a031404281470985ae44d2380c0870fe10e8e17083a28dff122481f46fd810243da2a8c06b0aa11bee0ee8b4a8df3077480c46f58102449a372c2db202101d602e807480e30174038407780ba01da039c05d00e5097e030825e8127020404940958102025214dc085053506ae04181aa835f020c0d7442180c6108220fc063083d023e040808e88ab021c22a441d80c61072212c0630849108e031842284cf0184133426580c209920b0c05f02c1056602f815882bb017c0ae415f80be057a0abc05f02ad02460408090853f021414f4459810e116214ec0850539178e3c685e28db71e343bf46d98f1a1dc236bc78d0e5d1b4e3c687088d9f1e3c53245a98f1e16a2366c78f0ed11b2e3aa878a8d671d543c146b18eaa1dd2357c7550eb51a7e3bd87888d3b1dec3c0469b8f0e1dca34cc7870e4d171e3c885c68c1f1e443ab460b8f221cb200cc6db0031179e36b80188bc71b4c00c45c78d9e00622d4c6cb003106a6070805d0351169e07d805f1fe9069e0ed81a68b331a1c34d45958cde1a7a2c9c66f1e85163e338858e86b719d41ad435d8cea0d722c8c0691e3d09b6034826c89c719cc27145498d4215222a5c6a10a951536350854c8a8f1a842a3442d80d610b20b3c06702cd1636338858c8a7319c42ca45358ce21642299c6710b2513a633984e889cb19cc27244e18ce61382273c67309cd0d6633a835886bf19d41af43578cea0d5a22bc66f0d31114e337869c8167110c05944518302441a227c0691e2d11360048b268893002458f444580122c7220dc00916310ed60048b1487530024588439b80122c121cbc00916010e160048af686c70024578430d80122bb2180c00915d10bee0048af285330024586426380122c8a130c2f92155087639e829a843717dc35641fb82fa08220d4d0fb00e1069e04180f7038206a20d2c0e315a5068616b80e507660c220ced0210e7d040e3648f2080ff011c03280e700fd03063c7870d169502ce005911100160bac1d780d3074e1a8433086590166040c1958623159a16fc060841a820702cc08187068167002c7ef8bc700160bac1d780d3074e198432c81030656188c059410380160bac1d781f91fbe0672060c609159102ce2df841b0c062b2a020c78f0e31002e020800b191901e67d582951ff9002e0208c83001602cc020819f010e066c38386a3078222f422780c121ba09cc1cb8079072e31945f381e900be03941d98c111f4901e60438fb117262e6c0fd83b300f10306005819b1f62010438386a301660f0445e844f033e021c0d081a72292069408180d1018a076410d8c65043a2f9c7f580e507663e9406089a70dfa0a543c68b710e220a6210ec2630015086e7d88b931736039484241039f62066c38381030436194435086650cc21a947ee81bd0052041c0eb8359013a096423f858c8203020406f82b3007a023a020c00b016601040048b1904f230ec13f8c1b042a32848a48fb11756017c1b2825f0e621e3c3a38c7103361c1c35183c517ea03941d989a706120a5415589f118ad0106080827904fe3ec40d08101010e066c0d2894d18622fa46338cab1826077416a80e5042a01047c380d101a607cc65390e50ea2165c2ce86271959010610a82d5010e066c383802b01e6041c5be8041043a1d44130844d070908762cb85a11e5e327a0d2c6a3078a3ec40d08101010e066c3839149117a113c228844b03f607a418680d1018a06945f18bdf17ba0d9488a91310e721dec38086db0182037c89c80f5043906960f491491f6206840d290c505f603941d980c11f4a1be4155878f13e241ac39081bf060106961b181a507360ecc82b8fa487372d0c6068c4d056200f4037430d9f6206848a481fb0d4206f40798107061a2f7c5ee8b6706ca0854020825f070b00648678738861b1a840de81071fba06fc0f491491f62068417d80e5076603047d286f905561e3c4f887210603081c0b58b6b055a2dc217dc1a118562dd46069113042a3f3c14c41fb9f622e4c5cd8b9503be03941d98fa505560ab44f88b988203021c0cd87071f6200243518b0d160a2bc416b805f03d20f148248af702020ecc4f882ab03f63e9203cd0dd00c61f4c5d480790fe904060438fb100122c148248af115ee017c0f483b302022bb407a816b05f607cc58f84891fb10bee0048fb115e2017c3df8fdc820300245808b050d421a94862810715d20b2c7c382af124e24940f989170bce040458f429981ea05ac0ab40b3801202cc13a827716110a4e0f98382843b010400c41a7834e2e7a0cfc009161102ce00486e500161a8435180b301da086c0cf859905ce0aa40148f87037607cc0eb86d1031a1592081c1031179067e00580b30502067c13e86af01da))) (q (ReplayFast.packedGroup 6 0x71c3fa4cd599aa398c0e28dca99ab071c0e08dc699a301ac7114ccd80d6019c71a816d1bf92bfe25e8afe999319e435b4cc58d2a1e82661c21518c932f6013801b0be617c42084cb987323dda65ac0cf004e329a656c1e31fb532ae25c84d48feb02443fa8128994f17cc22f49b7802e00144db4ca58dc23fa420e4ca18bf21ab264fc687181126ae1e589aa99331a1c0358067097a141264ac6230b89324633f86090d6d32366bb81731a3932260b58d1c98ff31fc0b881771bd531fe6fb816d1c611cc6398826698fb0ddc0a74c79873a3dba63acc6f0f3531c62fc8253162b2c541ab4c6f80d601a4635c56f0b85319e20e800700e5319616a871a8dbb1b741e84c61879610bc20e4c5f842a317617183d098b7128c2164c578192031c3134c5587b211722a1c5430379314e29b81ae8e5b078c3964c518a8a3cf2627c2db04cd31360f481608dcb021c2f282190e360f44372873b060a1b2c30b48e384020ee2414c829189a203c09088e2989b0474091886c905320a444f811f130d31261fa8c458ad61602620c5830c821a4261fc6a9078930ee33c868e98130dec6044c3983a6074402780a2986b15bc2c64b1d8b1e163402c8b1c961b2c341a54c31868204d41ae4c2b8c0215b42f44c29873a0ee2613c053014d30966aa8eb908663aea610ceb11d7a17947624c1b84920b1a60ac24906bd234e46980748d071a0c2b6864c98270cec608c3a1179930363618c0498131b0c22b4c058a463cfa601c3f709a930062f886ac97fb04841a54bf982460d2a5fac67d0d212fc61998bed823a0d2a5f4c33306952f9e28e8aca97c715ac2c14be18ad60a5422585ee97bf0dfc79f4bdd806626f624389bc97b70a542f54bd386762f321c6c33b07192f465e98bd11bf207146e44bd397a639825ecc6750d590e360d1838c97af0cec1a54bd39bea071c6e24bd18382070c6d94bcd852a0e2a118c231046619b222cc487079e109485b84589793018410a85a8978f122c1e785ab08492f162d5842297870c9c2324bc1810e12243674bbf85c207b482c413b82760d7a5dec0e90572028a23cc4790d592ee62ec8f84976f17642ea8a949767173c2e985cb151d2eae2ea8586975314343494b9780ce2e5a5d2c51d13ef12f44fb47ed8a263c722c2c56b0b091f5e5d287d707ea1fb25d2c3f707e21f725d0c4b909ad2e7e18183b696d71a1c5b54b9b934e10725cccdbb02ea368a358c5190d621baa5cbc06b0a0d2e564da8422972701540a74b918b7209b25b5c52316d51e1e0218786971f0bc406b4b89887a2e16269851496fb10f42698b7d00e52e0e07a80fb1b492df685a812896eb044c0de4b7180be3f625b6c217056243c25b5c6c10d2d06761698309033a43c25b3c2d3042e0ab414d4b63891e166c20f4b61a0460c2a598c49b166128f60f88a3c96bf02342384b5d8a3a103a161c2c301d2028a5acc09d03ad2d3e2978594969704dc1ac4b4784920d5a0a9c107036905360a9801d02992d0e30186b8967f199c2c64b3b87260f0a59ac55708bd2cc61ef842c965b1594593c3c711520f0a591c6a10d59105e3248584881b10340108416963f03ac0514b1d87b2103a58cc33306912c563348532962312fc2714b0d8c921602584c4bf09cd2c161cc838e9603094c1ae4aff880a139a57bc6c7065618fa579c679145d2bc6127835e95db14443494ae98d8a1ab2569c333073a0db2566c6670b1e163402c83db081d2b2e25e84e29593153c7bb47c5880a14ca3dbc7b70f89299e2ea86908bdb180c2f647b7810642e43db4a658d920f0a530c573005d297633c869294871b1c19583c6947b0bc41d5421b8ce2086a51bc4d70c861a4a39ac5730e6928ce25f8546864f13142a44317862e0c9a518c51d0ac928be2858692945b05141ae4a218272138a50fc1230391285633986ac941f08941514a0d810e02145014a07892e12cc06b4a038ad617ba4fbc14509c527c61788f5a93d701843b290511f7a416400783d093d3021c24586ce938341fc3af49bd879e10e44dbc41f136b06b403a46ff80be1bfc7a881609367071c04749af8072038c21f8074935700e4219841f134f06b4039494d808e02824a3c2ed0c72250624c8620927313142a3492783de04340da49258bf6120a491c0c9018e188a48fc08f10a2082248dc1130369245e0f789118302059a0abc1e906ca055a485c4c50aaa151a47bc16709de06623b4c2ad042e1da2476c0d5096923ae2b186ac8b6b02740e945af8b5e16d433648d39f8e0f42466c741081d232e24a842c918712f4270477985861de2460c06703ea035a45fd0f5012122f60c08148917707dc0b348b595f63f8a31ec63d0c761ab2457c0db006601c2454c2eb03f20e0a3ffc1f90ffd225e0a5815302120d5a449c3cb083909860fa806704c1223e104809110a341fc39148498e82104a3c5c4a50f15211e16a859d0c56185a3ffc2f91e8d1fd636986f08fe33f3413247d59f5a08223e9c6e10f932bec3b947c782b23d3c2f347c3866a0e2a3dfc2c50d591ef612c87af805a10423d6c441204d1e8e19d838c8f230b542ce862b1eb20f423c7c6cf1fc51e362bf823c8f170be43124789805209623c3c4d302511e0e1bc83ac8f033d2c12c477f8cea19bc1c041278ff6049a3bdc04b0da11de624080a28eeb04140b3477383c6) (q (ReplayFast.packedGroup 6 0x5dc0708209179f01ac01287ef179e071c65a8cbd1bba10fc6f14cb580d62d3403283b51e761ab42b18b96979f07040df80cb0186008c00d80a108fe11dc5e7890b036d2f3e0358065076a2f3c73786e5087a39ca3f7c06b00ca0ed401280671626348407a87ef1b2234ec0b581dd02b2405c3928cc501ba32d2662c06500d6019c69081dd02d62c4c1da8209038e32d63728cf68feb071c06e80908fdf1fbc032806b00ce142c06580230fea34cc28387f78aaa06da3f7c7ef099e01ac03284d31b0e1fdc08c81d68fef009c00d847f081d1fd6032806b00ce34840b7850b023234ec0c981c10f251fbe032806b00ce34840b7850b0232064c56587968f37071c447425d807603743fa40ff8cce139a012c79b0fde01ac03280251a76019407ecd3900ca10c469f40258f361fbc0358065004a33cc6b94025998a1e6c3f78e5101fe01ac032825d01fa361c0128d948dcb158c372402580d601941da8563004a33dc372c7d70d590096032806b0ac60ed40f080dd007e1ab4066806b00ca00943fb863b0bea18d465a8d670546365c6c782d51ac212442ce86e48fef033c06680c300d6019402d8025096a119c2fd84750546363c6b0848905b601bc15782b11ace09ec6a340fd9ca2147407e47d78d52033c06184811b8e12d207ec7ef0f36336403287f71a0e10c43eb848101fa33d23fbccc50fde394407f854f0046006c0c7814f06aa347c2d083771d5a14d43fb806b00d21a242e14d1f8fde1e6c0328d8d1ca2063c011801b0296336406587d7090211d40e9890b03791f5e06780c3096a17c43eb4cd981fe3364728879b04ba23aa66cc54f00d6019c864425d80ca008c00d86750ce62bac0c7814e81fb1fbc3cd80651b1a037404080ff1ca21fbc3cd8cc503c23344246806500b60f2c01f8cd904f635b416a870301fa1d9c12e4cd9807e037424681e1019e0334061806900ca016c0128b2104c60a1c6a685630c7a1ab425a84670bf60a8c6b282db056201ba668c06700ca347c2188d26998b1e6c3f7806b00d201946ac8d570862356a63ec3650df11f560b8879f8faa01c23cdc79b087e331463e879f19a131f63f78cd88f3f1e6c01c843f198a394407f806b00ce008c00d818f1cae07ac74c80e102e201c43738699041206fc28e814a81270acc049479b80d61fbc6628ee31ca238640c780671c9e008c00d8e9102e2398c3cd87a10a5231f23cdc5d30bb617643ce879f0f3630d62f88c349cc71fbc662806b1e0d331621c84330fde398c21987ef087233140b88e949d1305c47294cd980d63362662c7ef00d6336472887ef086610e4662818f1c35331621c8e510a16148c6624e6380ce394a3f7ce631ca21fbc2248e5100ca0c34744425d884a004c12e80b8877b0ef435647ef81fe153c01380230036137c3f7818f0826053c1aa8ead0b1d3b9614a8f189d5b01ac03386670cb61422749c609073a3e2a744ccbd11d5398e2248e51197a01940cf88ea9cc3197c2844e5181fe38a62a78b969c4f038c16a8e238d9e2dc4370800300e1372621a843b1b0d364e84c839a99db33b478184411e0d33b621e8cec998f10cc21c84371e1103fe6c98cc701fe3722710c2190e3537f611c834e9b9310cc21b8e211b9237f2710c449196d37f621b8439086600243568cbd1e11331e07f8d931b9200240358dfd198e3c4421f8df71e05387e2ce8c5e95530b6c5544dfd9b26110421e80ff1b9200240358f07199e37de3568cbd819e030c23e8cbd096937260358dc90ac23c3c2208f129b9310e421b85611e29364e07f8b971b16033c061806b00ca364c25a8dc91bee10d421d8b131bfa361a2d2c0690b4937de6e48df71b16112406180cf096a37f665e8f3a9bf315547954df780d601946facd95085e36326e4c0c3019e12d46c5856100ca2c6c0358d910d5a367465e84311b11371e00d8b1f1b8b17d43564d9381fe01ac0328d931b8a33be6778d909b8b364c03580651b42361c21d8d949b43019421784351b19364e07f8b971b1611f42248f3a9b1701ac0338f809abb0de40a44d4582e607741074d09855e0acc6a247fd85623572224c027003619cc338841281ff1ff40358065004e006c684855f0ac611246bc8d93031e368421880ff1b151fbe26f8d708fd702cc20d47d78fae1fac1f987ee9a133424219843f00d6157c7894d098ffa157c6844d71804e006c20985f7081d34260048027003634242b18e931ae203fe26f841301fe103a6b8c18f1d1103fe2fb80fe9a13342403580670046006c0708dc51e0a3ba472a84df031e07740a7814b06aa06fc6b88eac9b8b10e42b1851d1e160024013801b0826086c2074d718faa3eda684c009004e006c68484df0826103c33885f711d53426033855f1ca205c47494cf39af610c46b84cef9b1210c46ce4ced887e3c42674c64506951ff63fe806500d634247108e230882157c70f47fd8ffa10e421b8e270abe38a2672c7511f6d1ff60328d0f00ca1ff421a8d108ffb01942af8d0c8fef1fdc3fe4c758f421a4c7bc86950cee1e742ec8c7499bf15bc2c747f78ba617643fb45ad8cce196c28245a580ca0a1a07fc02300362f640a740fd85aa016c8818c650b8e16b42d280fd01fe19322e2c2e1229917062e2865b0b813376019893a99b3336421f84331dd5336677184391dc9335e00884248feb) (ReplayFast.packedGroup 6 0x163a404c12110113ed62868f4692ab3c744aa4fb38a1a3c72302c32d0c093ec64f38fa1126d3eae2ff8ee89f4308e458c4f9f87ee280c23782b118e90f9e1f38d209f3715b430685e89f2f02342374f9580a202827c0c3331f013e3619082c89f0703ac0504f81846e0d227bcc28d0f320b3a7b4c19b064d3d6624982209eaf0fcc2354f518246192e32584d8946f048c51b4f478bb230ea7a1c3df0936117a79fc24b05913ce62ea85d912f13cb62ea85d911b53c9e2ea85d715353c7e08381489e2f19cc5914f158a163c4e78880091e3a1eca788c0090fcd1f4600487d09e1f034c0b34f0b837a074a74bc0d101a63a5a784c1190f953c1e0158021029d3c1628986929e07131c0174eef8cce0e12775c11906953ba6340839d0d712ea633c8ba89d9b19c45744ead8336074a74cc68909fd39e609187ca87cf0f9c73c4233846608942c74e97855200b42324e918a4a13fa742c5cf1f0939fe1c986b89cfb07bc08681b69cf30f642c649579e3a255a737c49f0c45395e2b78e569cc712e426c4d87863a361a72fc44f0509395e34285bc9cab180c3068a949ca7059c2844e51899219b2727c603199138d61cc8a3a9c530c741674e1997662a626fbc0cd005d378e0918be884ab09542994ddf8c920d2a6eec8ff02462b0a6e5c6091f15371e11b834e9b8b17fc31f4dc382460d3a6d0c3990771365e00487a89b2b19ec3494d8f849614e26c5c8dd0baa236a5d5c3f5175536261fa85849b0f092c1674d718246136a3edc0090fb535b62eb8c489acb135c325c64b069535861798622923f037448f48f783ee23da393c0df0e4d2f0e24f8bc28f3703743cd4bbf80c22efa0fdc0e103f51bfe0f586fe843b037c10e4ced81de1c62049c03d0125331e6638cec98a7079c6294bc5891e2f125dbc5cb176d26ce01d89b28e1303943844701890e1c0237ec0330df933360f98ccc8feb00ec3fa4d5b83ea3fc25c8c2f717211cfe0fc873e922f043448b4af186e22bc23bcc0eb0ef11bd606d86f483731a840dd802b0372034c23281f10015009e06680cb004e1a840678465075e002a2a1c1f30a85326628f8c98980b1b046024d5988c2117c25f83d909cd355e2d586dc9a770084690c49308bd302625282f301ad17be2b685ee8bdb021c04285ec97371a146044919923200040088b9a9a3f041400e802b1a0f2b2c2094cfb82e2171267bc0e30db933ce1e58420936f0ab40d046dd936e1b72627c219189d33467778ef30bca3b3263ac3f70b0931be09188230a1a20c262ec80b1012143440a4ad78bae17442ed8ad6976718243018a92952f15bc2de494d90c2173c42d491192e629e409188d48f4317242eb85d5152d1e7e5488bb31515150e08a85428f3b061c03f479981ce25323c9c049020a05fc0a54743897e152233bc1f302a5187e2bb802e845708ac7b4461d821a426a2b0c6c51b8911260828910870b1a242de40fd844609b202dc61d01aa187a012c3330c99006e2d58c5c8013019c02d80090036009421b84391cb5009603380651a4a10d4693401b8012016c012801b0872157c03380fd070a078472f438580ce38e207ec43900ce38e421c843300ce03f4729806700ca0d8c3c98dc281fb05dc0708035038e1e7a00dc06700ca00241b1805b15de23ac65e8cd08013009407e816d00b610e421980350036158407a855f1d2a0384004874281fb006c012805b00ca19dc0b580fc80371584012811900362f9c1c284491ae223aa1c2c065070919de2b085230f3215842858c7480371584291802502d61e64013801b0f4233cc2098cf70cee19ec637879c99ef1e642b0802502d628bc3d04cf399b200923cdc03b0f35336608c8be699ab03d416a87d6999b15140db4cb58caa193c28447d783ba33323ccc5250ac11e5e06680c306f20cba3a1c1dd01ea1e5c80b87250412071c6ef400981c200243c987430f2f0fb4785479388921f5a2b0c0250ac205b402d8433086e04640338065032638a43c98be70aaa1e5c65587988f27016c21c84371e2915863c9805b00d6019c2838d8b0ac236842248df68f2732d403280250232019c0c98d3d1636111402d8d9d086236243eb8cfb038e1e4a666c0e516e132d6032802502d634f25e7c1dd02b11fbe5f3840e8faf32f406780c308fe2ba425a475783ba1b9607a815887db07ac0ac43b588e63cac588840e834b10fc657405b8fde009403587d71d0a069473f805b1d3201ac5f78065076a11043728e9680b701ac0338e3501ea01a473e8119199a00d402d80270036372c04080db179e1d5c378809108ce09ec73c8fb7042a1b8c2e38f9d07da04a474884cf081d1d5e0358dcb01b604646668756979f01ac0df8cd50046032c0da41a5804a01ac3eb87ef0196008c5e781bf034a06d466a41a5804a1fbc3eb806b179e06fc0338e3501ea046466680691cfa06943708afb02ae1ba480682d501c6030c00d809f05560ee41844bcf80d6019c71a80f5023233340348e7d034a1b8c7ce907f01c600d409484cf179e3a4421f8e98979f01ac013801b081e119c23f80911b952e9e26781288ea303d43a847d583ba03843ea47d7996a0774033806b03c239545d387ef004a05dc03283b502323cec2af8bcf03261f5c3c9c1d70f251d5e01a8756996b1fbc012817701c200d465a8cc58eae1c9265ac7ef004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43528a2c2fd078140c60fc83ae8eaf05ac3ab4925813a24927f2c5f12061363e2fc8d8e8f8b17dc3e2409381be024a4d9c0dd13652cb62fc8fe48e9f05bc3a742978d922cb203cc29700f131be08f8c6ea28726d420e472f8b561cbc00d51418e6e1b9c038800507a132b60418caca27f12b422f404b80963dca191c32104920a3218ac323062a035a89ec0571ec6052a89dc24b19bd44e602b840ea26f14ac27151358972047c26b51338a561592708ce111aee05b4724513181a2034c311511d8ce217c4898824f223944c6256863699df331c677512f885618641c2465d8cba197c08b46378be219c431b824b223944b607380a2a1db15c4201858c9bef14e42c78571081d18de2f8867121da44ac31b8c35220a44445744637a1da44ac31b85f11fda1b1431f84ab225a1634333857109ce189c0998df6a25b18dc2f886c5095618fc876912b1fda100c8968627019a437a896c51d21d944ae2f89127881640c231bc5f1224e337c13e827b033e09bc2b786710d5a18dc8675127a24e09f413d819f1d9b17c4766512786360cb419590ed0be214e42c7840b0ae609b489383810da20a22893cf6b21d944967f986e2a1db17c4876858d0cc23b32876d0711ec643b488b81d6a24716dc33650ed8be241c433890eca243153c2b2511f831e06341454833873220ca88ec58f0cc22ba21d5c1f90755446e077828aa1cf102c873511983ae074c0838b92a22f015c0a750ed8d8a2ba40eb81d3072e1a84095911301a64346230800a9f5f131c1f44ec98c3616f2582c29516090ad614a82b4991315541934c7f98fe34dc6448d0286030e6c18883009d4b0ab41db4ea38a4a39462aa85649ba71a247284dd18be2163a6e6cdcd1d92374c1588ea49b9b373415682b31ba137366e682af1d4506ce0d990d0854b0b9c15243978d5a43b40e943119f5e0c441578396a22b07bc0868166a22707c40de4391852a0e42888c02703a6075c8878107213e015c0058e3787b200ba700c4630ae20f642994def9c6e380468681711bdd38de69e8d2502ee38da69ec16b02da34f281cc6c7064a0b2481c83c48537179414d510f805a00a435081bd1fa6034c7c9cf9300150f961f2845ca20b12b458f4f4d894210b2569c68115a52cd68828928899b13340d98b350a8e152422f81b31e9943960d88548a1b7436c872510d85d216fa885c399135144261eb90f8a20b27245088c1314d944064b18295134543fe2c7866906ad43f62c786690ae215cc1ae90fb826200ba87cc33f068200ba873c40321cd43de35b86bd0cfe29041cc8a689c4f018471350f385ee09b2873c1451861439650883a1139130c6618835d067e00ba871ca450c1a2902870c14506bd437e78d802f0266138a502c13706bd24660318918937f28141d089bea1b70e741cc89b8a1b30e641c550d78212042c33650d58d0a170a6e5c3991b95434e04b81d2a1a313342a44825904a144c4b74819903214342888816903324ac2898818a19f1a242df50cd8a0a22ec27f4b35966a1532865c0c7018a0eb2864c96b047224a2849d0931349431e145877b050943162e68ae2a187421c1ab50a987ee42a2860c9510472269285dc19b0a7942de3408b42a16b0dec1e350b1873a2e7a854c3f514ed42961b883c2894f12bc25380d6a13b12f47ee505d8ada17aa787d05d1e1d11ae1f5846aa12b10a42de50938bae25ea823c6890cda187e2ba861e8aef15dc823508f8a1627da846c3ff09cd422608c90889f871b1c7e1508987d613a2517ca2f09c5421e121824d005d11be044846ea10b0de45215081849a0d7283ed07b0695026e04d81d6a0f7046483950798a9e1aea83ac19b03a141ce28f8aca8f1301543c4506d8d0e1a5e28f8696a0d7112c7cf50698a4e1a1c1bf845299d333a435d50678bae18b2832c56b0bd511ee035847aa0c704845f4506183a2074c027814ea0bf0dd45a5505d893a118282dc3eb20af093c29a50559f3a1d7a12bc14104ae0d720eac05303a9413e3018ee8a09b1aa41e3504b8606180c3185049893a117a4accf1d12b1411e13485c2a08b17c466f50438be214e2820c379033140fe78e89529f7f17c47df503d87e240ca81dc4b90a8140de301862ca06b007c016840ea0671a4c32184d4a063094429c502f8cfa19ec4f1502d9eba13fa815c6810d711e5600487948c0315b430085ea8d1f19f434750298b8616f41358622a04b1a0435b5023878609ec1e250218bb625d24d0c9a10bb625da787cf5d08c23c3c2844483a28a120a7dcc2e7054504a60948fb9041140661ec845ea02b112c7cd5013889611aa803c4bd200d404608c8dc6a01f176c7c243498c920d22320c6030bd2190435c423384660a8a805c2370a6940262b78534a00f147c270500387b2118a56ccad90baa176c5464ad995b2176454c4ff5880a40043338ff4a00310147ffc5f70b193ff62ec868e9ff309dc2e04ff78a163d1a7faca2f09c13fc608c8be89fdb15cc122858e9fd733a43494fe58ae6091c2c74fe38d1219b27f0c3d91fbf015c2084fdd97d23c7408c850b09c51a7e34f87648af715ec3264417882e0d227edc4ad1f8d3f6602c84129fa32c644f64fcf851e0b327e5c64f0ca616f27e3c49308c13f1632f86690b791a7634e876494c32fa44fa44098a72163c2048a609f870cac1e04fbf846e) (ReplayFast.packedGroup 6 0x5c4722434d869a346a1cbcbaf092e38aa1bec10106230c440be8e3c8203037408087390de602ec34c820c869b05cc6b543119a9605cc68b41b998aa1b245f384df0aca125c3fb80dd1e9202241d882110e4a1c8c3908adf202e41fc6a7837d03720e5c27a86770a2e0d341de800b07363fbc18843bd89ea19cc79a4363805205221a6c6c909be03c43398565092e046419584b508ce0244001836317b20ef40cb8807100a0cd41a64363a11605641b14517807a0244233851701e20cac25a4517807a023c15581010102145c6a387fd1a5e35a46b3822b01f60f3c5e48d5289eb06e41be8d4f07621fdc06e82110e4641fc3928adf20a22f9c7a484f48a2f391468d84371c850bee02b83550b160bea27ac6c909be159433984970d4a38ac1e281f9078e32f423e80570a2e12cc2f886350bea2e3c208802d0056281c17a8bcf0ee234cc27a8c3f8066023a3b8c355232113d60448dcd09ea1dc228bc47d092e145c25a4bcf9a8e1ff23b8cd4d086e3aba28bc0c720610e5e3648be709be1594099808903a619cc24b81f31f0e38ac1cb847d03720df46a783b10fee0374108872320fe1c9436c8c5509ba015c7a48771055617d42fc808f096a1044019803d018e00b428b82a9058d145e2fc85f514420ec41f584cf057a344c28b900f1102161444447718d922f9c26f8673011215940e981f3072e32f423e8133028a015c3b8858b0f5e46423b8c6c917ce137c2b281330112074c339849703e63e1c7158397187e3d241d7851b85ea0a1a27ac435088234246b341b9837203743fb83b1042200cc66241b98d922f9c26f85650aaa157479883d7092e3d4c1be83b10fee0374108872320fe1c9436c901718aa13747a480890ce6133c22281d30a36145c0dc80f3025e04245e783630cda15bc69385d9101d06e604481d307ae125c7a9806b00ae037401784f503ba06e227ac3d700d6015c01784971ea60d8c27a8f4b1a2e38ac3fe41b982b2000c07d808f037213d47a58d2d056234aa28dcd251a6a07743b84445820e06f21bec37d01ba0ec43fb82110e4a1b64267851514b90df606e83b10fee084439286d918aa1b245f384df0aca125c7a48673099e146c222837d10c238ac85a437d832e04e41be88dc9a9f1b245f384df1bf215926a4d0d70291351e01e807098ab1b245f384df0aca31540828d43830222ea62ac6c907861b2426f856503ee019c62a4d338ffa34cc6a447fd807a04043fe808e9a67350c6a78bc71a8d315636484df0aca0f1c175838288f311e424e854518a91f5601987d48fef1fdc5f34d1381ba02046928d911b3235ac6b1805f03ba121c15782d31f490c267ea83088fef1b2426f8565037e19dc33987f701ba3d240e181b91e3e125c715805701020ec435683c708a2429468981dd041e1c8402f847d03f2125c2aa8f2b075e031c16882f9096a1b3c2f88e7708220f5c73a8e73088234ca689ce2d1a26110471750a5a33234d40b88e2c9e3f1b2451886c90ce63d240df81c30372357624b8e2b07890bee208802b1ab906e60dc82fa9c571ab423e919c8fef1b2478f90a50d922f9c26f856503f23c7c09a813f037e3d2426787f70386426c1d89153233e0dc4715519f81ba05cc8d14f1f8d922f9c26f8057038603747a483b1099e468478f91a5078a0f1c22891a71a2638b48cd919f0dcd469e36491a5078e2f9c02b81bf020e35728d2cbe709be469423e86a50d92159424b8673233b18f407884b49e3f06fc0b48f1f233946865f384df00ae06fc7a483b1099e05548d0810722a205228d0c1dd02aa015c0e180dd233a454c8d0820ea34b1b245f384df0aca070c0df8f490ce619dc17d86aca34735148d0c7250db214528cfc69b0a2946760e181bf02d20524082919922a522f608288bc883f0f3c243841ea33700cc039519982fa05cc689515381ba34d4716803303ba05c48a9820ea32f031406984b4a033124c80c5195811a20820dac1b5231700748c5519383e606d28c8c059005e100c8b94f4981de3d228c7cff30e4546362c49172833b085c156819c8e9336bc6d487491b59462e01584108e8300b401583430e8108762f2821ca31305ac6d8518788fe1e627a4c6c91e9214ac1bc8565230e0f1a73bc487091e39da8c3c49700ca0c642ae80d68def1abc37b51858092053a8c1c9eb083e4606008917f802e1c6a34fc3d92091185e34f861695ef17c457b436f80be01841b7517d8bea0b228bdc3791f8545e62ab84930a8d45de09f835ea2eb142c78e517380b209628b8c377049e0d5c32f866908ae1aa42c743dd86ea0f728b7c26b01ad04b687c802f025a0d628b6c54f0a8d45162ba84290b850f762f8824f1fda3cdc2c7835b07ba015c096802e8eef19ac32f85028aa7154c0d58ff30eed40b65a1839322893d2602686d099ef3d2481645e785aa33da27cc3cd008a179a27ac4f909ea08c2894c05d225145ae01a80f7038203840d5912500e545a60f586e498c31234630516785de035a8b2c487079e10728b1c0f703b606aa8b0c1e103f5457e0868ccca2bb0284010845e96fb00d45be515b81d6124c23b80a10042117271ec1711c7945660718074a2af31e43d95155891e085439751539f5a01ca8a8c379032d453e0b6816b1a7d452e19d839506d545262fa86c7064a18fa8a3c0a1059d43562b7806b00d2)) (q (ReplayFast.packedGroup 6 0x1ec33986751a32024c03e882481273464339880b0a26234203ec07b1a3219cc092811d17ea20e203dc07b06f2349203dc125032601ec03e8d2d0ce619c420983d9192605a41408279030a333c66d8c7b17fe310c5da8087090e335203ec19300f601f41de8169024a142c5e48d25050209fc0c28cbf18f62ffc6118bb5085e039407a8757199e1c3c80b8495096a41fc7ce872508ce024c3c38d4516b606fc5a8809e9793049465f8193024a142c338866f0ce619d42698a8112de292453c8c41179208dc4958c9316a301f4032864f0d561954140818518f60b245ff85050a060ecc2508ca903f22e3a414cbf51399064e4148193024a2d445c2c43d197d2d464148193199205a409280770dce1a6c5c28cbe832733243398671081a11fc23383eb02d22d4421b81931a8e2fbc5a686e320fe1fd20c9c1190a16064c3538bf296a319cc338840d08fe0464285819308e6119c0b486a700ee1b843718fe920fe2d445f9c4fb0ac92d465a887f517e52d465a6916516a1351e338867300ee01c421b80db195e344c5a64d25824a324a689c47f081933260928cc8999b11fc7aa4bf397de45945f94cc9806a2c825a4c6710cde19d44cd812311e920a60928b20877b4214259850b0d4e344c255853d01ae0ef42b2453d8d4e15742b243bd8a9e0ef42ff861b199219bc87b43bd8d4e0c6c355863e85f7193c32a8502824b049429e850b05f610d421d882885f7049417d853d0a16344c33886a70ce61aac1de84d314f2172c53d85650aba349450343bd877a20a63388673095a10346578c8506f218a408c86a70d5615945f584fb03262e8c14087570c7e31a438a873f201a1c2464d43bd9a2619c432786a70ce61aac32a84190a0a13fc0b284b3095a281c206831b210a33345f5863f18d20bdc1308c33193616841d983bc824b0bec346853d0a16344c08c86710c9e19cc33a86551692049420c850509fe15742aa8ccd1f4e074441485cb10b62bb453d412585f62d2408c86730cea0494269885712de05e40bd811d11a234be0eb807f15e9049629e86710ce612b42068caf024a05e45f5412585f619cc338853d095a10345a4850b02321a9c33786751046215c091812518ba342458780770dc22bec2b28beb09f61d5c5d14d0980fe075a5a4c6710ce624462868d2e85f714f428586710ce6244421a844108763424256840d195e2c3c03f8b490232075c17d4d098a16342269ac04d0ea534b633886730ea5349630d831b0c7d342625981190ce219cc25584ad081a32bc5878d090f322d2417dc4ad0d4e19bc2b28beb0aaa071c79e88df05f632ca684cd130d4e1aac2b281d71a6a13ec3de831b032a18fc13f8d089223046433786730cea2a044bd84d3024623740eb84ad011211c453b453d8a16046433786751222349429e897b024634b446e4d3581ae07cc0e84d2d8cde1a9c2b281d10a9e15540cd8f71151114f64888d2509a2142c08c86710d4e19bc33a853d1336048c47a856503a2153c2aa819b1ee22b1a29ecd2502321a9c33786750bae269409188ff0aca07442a78555033614f45684d258ce219bc3398d24922319c433989111a5a17642ed8ab49223142c08c86710ce619d4268850d1a6a2444662854f0aaa074485d8a829a6b046435386751e72175409188db0aca07442a78555033614f45434d338a22217c2ea88589a5f144c2ec886c9a5b19c43398d2b94f2175453f4d25956e2b0c2eb8a809a4719bc33a88310a1e25ea68dc8310472220a68cc66f0ce619d44c78875023a23a268bc8e90242229a689c64f0caa019c03585049a130bcc1644ccd8ca6193c3538565140e13ec7644cc58d4e1592658c68107421ae2646cec31c960d9476f4c5586e23f0a5e7c107199919de2a686770a8d2f2611c8c408f5f007c3d74bbb81c63eda599c2390ff52cbe2fc82ce9417092c4e2c5f90b1d201e20284e087cb13141f24337866e0d2a3fec2df05b60b4c75a47f780ba038c169821e86130c247db412981ea077409447bd808e44b2028c051163d1dc67c983d900151ce65f3851d0e5f015c270472987420cec1c547278c0617aa360c5f922751a962fb85388d2f041c08585488aef3b5c2d08eb688f31a242bb9145005d0ef650583a113890df62478d56869b036c03a43118d821a5a17dc8fd089623ba15ec2bd1776071c59742bd838a0704599421d8432123c397420d81ba071c3fa8851042106e601b807282031b241d8867301123d243fb8be709be159462a81b9175e0e5c17d814503a61ab423c820d062208741dd8101069908767a48be709be31540dc8baf0ce61b246ae8564841b1b2481183970d92159424b805701ba0ec41dd8271069a0ef415585f5057a0df410680bb03ba18d410e80330e4d087668c8d23043a34a231ac2f90c450df615e82ab069a0374391907f06fa023c16982d5006635421dec58b08fa1ef21bec729201a0d3406e8cb085f73d245f384df18aa06e41cb8baf0fee0ec4339837d05563cd42fd83bd05f60c4228bc20d09eb1a643a643bd81ba00f404786f30d3208340ec81db02a642921cbcc8d02fa05c4724437d86fa06e462a86c917ce137c2b28f490ce60e5a1bec1b918aa2f9c26f87f71e920ec41a6837d0d920f1c7a48be709be31540dc8baf02d2015c364867306aa052401491730b161ab21a6c34d02fa) (q (ReplayFast.packedGroup 6 0x369c0b88da2800b44ec6dc808701fa36ac67d8dbd221607640208ffb1f6e01c46da8da9000a3cc42cb871b18ca0b6c6d782b71b59010604380fd1b5601840ec86e10dce2b7c57d804117821a645df82db1b6607d40f885a71b4e368c6d28b830a6e06bc78c820e8ebb36945c1875ca2870b8c623513b87be03f46d580d301a22cac5948b311ea6165c89d8db5007210fc03a86e11fae2aa46d68f5d098a44fe11882a8a27711cc7a1510b81a603140588cfb1b7a12342448db71b720f7c885843f1b6a11cc89f84b4a21702c467d8dbd091a36dc88586e1091236e41ef902700ea44b401880391b6a11cc5ae4cfb81fa36ac0ec81f703f2368c67d8db284cb02fc07e8dab0b4212341328dbd03ee07e46d183651b65442e7eb80bf01fa36ac885859715520f446d6821301a20aa2885cafb016203f46d581d9227636cc8858dbd03ee368c67dccfb1b4d44ee0fa81f11b4e368c5c186faa21712245988db881fb369c88580fd03b205c489680e11b4636c40fa81ef03ee09c413a8db31b4a36f46df8da91b5e0b5c041803709e636dc21c848d22513c8e0728da681fb36c413c8f2301fa2bec423c1d903ea07c46d18b8302b103f637080fd22151cc616c884681fb36fc85d80d101c6409c7db8441087236a46dd8db701fa16e46e084f30e62368a2d3c1f503e2369c2d38da2a25b36ec0be8da6a1ef123c2488db709da36f2398d0f71b4e1cc40b8910ba14e33d287bd0a719ea3c8c878c1711b4d42fe35a8dbc9e473c8c6d350bb9c6a36ba398d0a703f236f424881f11b4a33d4070873119593c8e71a8f228b4f169c6d24f2381a236bc184ccf51b660ecc16b80e11bd236a418482ab055a3c8c6d64e3584ea36c2423c62b061d1cc667a80af05ca0b646d98daf03ea07c46d38da3170605c41378ce51b511b2e03580d7171e0b4417a82eb1b5a36ac6d782190e620f44071873b0d96211c2f28e351b7142d621c80bf015e0b441e790b50b2e03f46d48037228542d605789bd006e317a22ac3cd08a9177e6da83cb0bbd429e13c8db08fe31fc40af50a5887e1dae21683d71b691cc62d0859d1b6e1dac6e0426783d2017c1b2873120b202e4841801304cd1cc6006800f0e61422e042821918c91cb616882e905d636ac6d9821906ca099c7e6872ca06337042478491091636dc6de8db90aaa3d7280ccfa5041d3f567ea8feb81de33d27eac217046e16e46db8dbf0b2e03640648037087201d44de86e31b7203c43058daf055a08f45e483d908e6117a7e1c3bb0e7d3e960b4817102ce368a3adc2d3055a1d6c1844f71887236fa62fcdb104e236a23b2c2e301de1d946db84951b0e317c7aac59d1b7d361e03287330e6e40143058f4f02be05641b2800301f62e0c6d88db304fe07c45c78da901ae36b41758d871b5d317e62f87ef9c6236a23b2c2e30b56123c3b28bc71b2210946dc8db5079211cc02687ee8ecb1d8c3b28f4f1f7a05647a4c01307a13c7e21b8ec98abe36ea75ac1df05ae1b3a757c2d505b636bc85f8dac9d0f16846df4e778026097a73acdaf1ce70a046d8469d855a0c2a2efc59b1b6a2f242188b630d3a177a725c59b0bca1162724c18702b538860428e209c8f36b451e8da49c8b36d4721c473203138f603280ef0ffd311e2ce88d3188d38d624d806b0b3a2e3c6d6821915521e447eb82ad0dc236a47a184731b6a26bc67a8e3184fe36c2717cda309f636f2469c001001e234a716cda3173245326fcc21d1b6137a61388db098cf36ec21a8dbe978b36c44d3c185031233d421b8dba843b369c0ec81db03c2077c6d28dbd1b6644540b48185031213ec67a8dbb1b6e10dc10e905115be319a10ed1150e9608746d582f50f05087627d89f11b5a36dc88a818519ea06246dd843702d2019c10e8dc10ffe1cfc1d883bb1b5e0c3c3148922843b08745e28007134d373600d8db69b3306146d84d918b560f2c24784249b0f085c156823b216643c26b5c1a10a2f0ecc0ef85169ad30b048384d67812e075a6b1c5f318712826445884d17a6210219cc5f506420ce24e1ce3514c526c64d889c3074228224d8c39d073226c2278c4f109d619b26aec0fd051934de7438d3702ea38c26abc17502f605f46f446d581c21b526a9ca5b119e048c4b54d51983a01ec5b44d4f87962d8a6a6ccf1199e16ac6214d4b89e605b45ce441580b210526a3c04f02a1334e02b8150988f0b8c8534c37986e16742d08cd2986f311c2cd8c3691cb014c69648359022239409088a0906720cc41a4d458afe29e2697c39d22150d6e843835a963b2c742064d25897a3f8a691c5f1049e43fa68cc57d0c9933561ca8bcc9993093c8224c6f823a3faa620c5f91b0d2fce190863e97df3a0c0b88e46979336a42bf8db496a3070c10444098bee102241cc65f06ad03fe20280ff0f89132e01584cb104b15348c9854684ab17e42058254900b0b3437ac0e901410ce612482c882370ce408d834a83270ae48504125a1ea1bd203ecfe90edd01ee03e812500f6134c0c981211f0a20120d6c1ad22c9201633786711106311444543bd88ee03ac24984b48327348c33a80938a1a1444411407d80f6049403e866f0ce63e1443a407d80fa01ec08c817902f634ba03ec07b0ce619bc03e80930326048c62e4193812619d43378c6f1009024e33786750a22048408f88a680fb) (ReplayFast.packedGroup 6 0x6bc17482eb05ce36ac6d98dad085a165c6268fcd189d06be0028550822338d46d5410f86ca097a030c6b301e600ac0868da50106044424f810f1b820bb417c82f305ee36bc6d98dad1b563c8c1c38061035e36dc27d8dbd178636e462984890ed906be088810f1b820bdc6d582f31b5a086435981af1d0e0f420d7c111021e370417b8dab00c204346d282f91b660bcc6d6838705da36bc791849f01aa020c35980f300561ccc8418ff317924162087c1af0e6604442d78daf05d236ac1738dad0432373408885af1b5e04341758db3021e3d7c85f41af821a369408885af1b5e0bac6d982e71b5a0e1c1748dab0432127c06a86b301e600ac8028ff3053e06bc2f2874c8b5f16c46db85af1b56044406a802b04d610b22d8c5af1b5616c467a805d021a369408882f51b663c8c24f80830d66123c4e3900d0c4916c60868da5022216bc6d582f51b660bbc6d683871b66369c1d98f23033a09cc6d445af9e46127c0868da5010616c46de84910b5e33d47aa8f2319861fba2d7c49f00c204346d280830d66416482889c71f7a189c6db85ab003716bc00d4627893e189c6df84f30e6f11046dd4627a28636fa2d8c76500c23c8c24f8111021a369404186b3138e40347de85b11b6618966d387090c5636fa2d8c2f11b5a086400d8624893f043424f8da48b5f005c2124111800a04441d78db2893f076c6d3430fa0a245920f2c04119e904460868da501e600a4423830f0e3e0444252849f0e6e36f2088c30f0e3e211c5c1810d1b4a16c46d58111021e00a45958b290c4e165c2d78db70fbe079435980f300560e1c7108bc9835e121c3a6c53108ca36e2313c627108d1cde6dc8c53070e1f7a312c4fb1b6d0c3e015810f0222211c0868da503ca020c35985b11b5601845c1821f004600142428bc91b7a1d3439b80290706369c6d783b3061e18a4312859715521f7a5e4cb2b165212346db85af18b52e0e011800501b242aa423c023000a370442380d901ae125c85f48479b8204346d281e50b6236ac03080830d66211c3b2905920a229ac6db85ab22fe1092535c02b1195211e2cb8dc1021a36940f285b11b561acc01482a91b5a38843b2c10f021a12442478dbd1ebe36da2d8c111021e00a45958b2904da16c46db85bb8b6616ec33645b196522cac088810f005209b42d88dc1021a36943b280290926125c6dc8dbd1b7e14dc72587df855236b23b2c023000a035c7f58023000a035c06c8111021e00a4136810d1b4a1acc5948b2b0b6237042478597010636fc21c8df914d51d760778da719ea05c421c90268e37008c077853a8d671acc38d8dc105b242ea38dc4990d660b440118029000a035c1548dad05a636bc38d8fd518bd1c6e19686208b6316c489146b39b56008c10ec2e31b82001424c8eae817702ec10e43e39b5608546db801b0e6e1cec7a78767091e16ac0b48425084600541f1815f1b790f8e0b483ed1b46061c633429b85da42aa132c0e102fa01ca11ec2df0535057e76480ef092e057c6db8da700ca00146df843501ae39cc6d780e5047a38f417b82f31b6636ac6d681df0766168455487370d32083a11ecdbf1b6e37042cd8daf00ca03bc00280d705a208f48b3827304d636b41638da9055a24b211ecdbf1b6e37042cd848f1b4e36bc0728dab0b8238c48c1885b050a07740c28da282bf36fc0af802101de1b4411e8d991b4508f60af83d71b6a00142768dbb0876019425080ef01ae0b4401086d107c6369c0aa819504fe0a041bc8bc90a6a36bc52583b31b6638f46e08da703ba09e413f8dab1b52361c70f415f894201940028f4d02be36ac077916e82bf369c25084fb1b4607747a6859700ca0014077823d1b8238f46d9836501ae057c17987151b5a08fe7de8c4e847b369c6d181dd0ec903f601086d0800b03f46d780051ce633d207ec00519ea36fc11f823d0d6618ac6e0826501fa36ac16a8db101fa36ac06980d104fe36a410a83d10b2e1892132c16901fa36ac16a81d901a603146d881851b0e368a11ec0c501fa36ac16a8dbf000a33d4068815b0da21dec5e4801f004200c46d4821504ca0f44399860b047a0aac15682a31b5909962cb85a10eb908fe0028cf51b4e039407e8dab05aa36fc03081d9018a18a47188da9047e0854359815b0da22f2482180210fbe216438d874b0e8e420c36783d104ca165c3aecf2f1b6d1c6e6d380e501fa36ac16a8709061e36cc10081f1039e2352359c0fd1b56001467a8dbf1c6236a410a82fd050a369c07282d500c2076406980c502d206146d186b30e961c246d981f103f236946de808320b2361c132848907a236dc6dc859716611ace07e8dab05aa405c841825f06ca36cc0f8875c847f18a417e8dbf000a33d407e8285047e056c3598191208a36ec79884351b6d08fe6df8bc9047d1ace0ad804d032236ec21a8db707ae341a11fc0fd1b5636a410a82fd050a001467a8da701ca0b546df80c51b6a0114218843b1b6e36ec0c886d100423cbc2cb83d10e661cec841860b0d661d2c11f85dd061e0d1434583b10701169e7a786fa800b36fc002804181c2369a002d10b01fa36ac0ec80051b6e168421c918305c236cc02088471f92409a002c0fd1b5633ec6de910b03b244ec6dc8087000a44b40208db3177e420c2d384f31b45169e170836504be004c05c404183ea)))) (q (q (ReplayFast.packedGroup 6 0x2e6211fcda303d238b20d7c01b000a059a0b0c43916c5057e0f08bc0822f0ecc10740b981e20a6a030cda719ea05c403080b91b5e36c408b8fc31b65045e05880bd00d204562e28daa80c3001403082ed070502e60b880b1017a006c00280691b5631f40048db3204e1cfc37383b10d324062030cda719ea36bc0308dab017233d4011829e8173369c67a80611b56008c0aa8485000a157c2538a070f1616e42db8db7090e36e41f2850480c3008c0b880b1017a02fc00d800518fa36cc39f83b1140e40643c586990b2e4502011c2f705f236ac63e8db280370014011802b00c2368c08a8db70036369405c8485091e12342438dc11b7a36e42a2845d1b4e157c2538dbb05ee0bb417c81731b5636bc6d9815f18fa33d205cc01b1b4a01846d186b301e6008c00281171b7a058405c8dc1074a129406b829301de369c6d78cf502e21f5a05cc1151b6e0ba46d585ab022e36f40b081af00c2368c3598625017105861748dab022a36dc0308da30d660d840b083691b8216ac1338db305e236b4554873b0ece2f1c6c88db91e5636d20b0c0d505d236ac08b8dbd022a36dc0308da301e602b47918daf04be0bb417381611b8236b438a85ab047d0da61748dab00c2368c35980f305f20bcc6d98dad03d20d9448e436185d236ac08b8dbd003636940308da30d6603cc2a28db9010e0da41d18dc105f236cc0f4836087470da400d8da5022e36f42a28db90a620ba46d581151b6e01846d186b30b56099c22c8db30bca0bc46d6436981aa045c6de80611b4603cc0568f231b5e097c17682e702c237046d6870f215e0e8a174c36905de36b404286b305d236bc79180611b46017c17a8db303d2416480b80f31b4e2dc437d918904f233d21d1c01b1b4a04546db85310a8a1c046dc4369822e36f40d780611b46008c00284971b4e035c0ee80ef19ea05c408b8dbd0036369408a8db700c2368c35980f316e2246404384331b7236d42a28f2a835f008c00280d906cd045e08b8dab00c2368c0f581151b6e1acc71a8daf1b623c8c13c827106d233d46d4803700ea1bac0d791290ece165c66b436984f236fc21c8cf4822f369c08b8daf022a36dc1d18dc10b5601846d186b31b62127c0708368893f07ac05c43a3822e36bc17683a50746369a1d2c029010a1f7a1d1c1171b5e0bb45c180611b4607ac35980f316e205c48c48369850233d2184c5ab0171045e79180611b4607ac08a8db70d66030674380b993d64604212401b818236cc00d8daf01721c6a060c01b018236ba00dc01b1b82008c00282ed1672006c24c8dc0818302e479180c11b5601846d183a300c2368c0118005090a035c0778cf518fa369a05ccf23003637040608dab00c2066c32e8da3022a36dc17c8db306ca02e42468dbd0992425a00dc0c11b5601846d181e3022a36dc35985ab091e006c08b8daf1e460c241b285b11b65045e00d81151b6e03046d585ab00c2368c173872d1b59006e08a8db7018236ac2d580611b46001400d8f23022e36bc1b28db31b620eec1d2401b822a36dc24780c11b5616ac0308da303c6020c02f86b3138e1c0c7de876700350c2608a8db7091e01846d181e30d66020c0608dab0b560f4a08bc1151b6e01846d180f30046001406c80d7092e124c6de86ff1b71030601480c1022e3c8c6d7815d85d209b208bc0c1022e01846d181e3010604546db86b302ba37046d882791b7e33d42cd836882bb030401490f2822f04546db8029091e43cc6e040c18336018408a81170336057417a830900c2368c0f181151b6e03cc0118005093236fc06b8da70eba03bc37080c119e90c2608a80611706045a0aec15d1b7d02e60308da30106078c07986b3017105760cd811500c2368c0118005022e0bdc0ae848501ae03c40778da71b5e33d414fc1710611057603081150336045c17b8b830b2e01846d181e3010604546db86b31b6209e41b48cf4822f19747e285bd0cce045a08ac0611b46017c3598b2b16520574535829f093e36ac2dc8dc11b7e04546d2808303c6189c4e3900d0e6636cc71a8daf073a1cc2399ca6b093e36ac135871b800a0eba313ca6b093e36ac1358023000a036429d4115822604542dd449f80c2368c24f862583ba369a24fc0611b4605741b28db30d6629ac2cb829f0b62001424f85511b5d127e0308da3093e33d453585970d6603cc7918da702e21d848a045b185d60bc46d78dad1e46388224fc15d00c2368c2d8800514d60a7c0308da31b4e077438d859705d609ac1788daf1b5636b4791908a853f0a7c67a815d00c2368c24f85b19b660d942d7d0a71b55127e14f8cf5090a008c00280ef01ae0be4818429f80c2368c878829f016202f4535859700c2368c35980f3204e05647a791411b5616e46e08dbf21ee1cda14fc0bd00c2368c079873c84bf01846d18023000a22a40788db3118a0d946d541af8d66113c6d680852251057624a80611b461acc015801d000a10b42cb815d19ea1c6c0778da70da2077413581690fe236aa0aec1af1b5e00ac264842d00c2368c079815d09da36f40f581611e9e43c4791859700c2368c3598b2b165245046d585bb0b72044c6e08da5092232b20aec1af1b5e3c8c01584c91ea601846dd8503173205747a786e70f5a36fa0aec0611b4603cc2768b9902b9086646983d2835f01846d180f30056) (q (ReplayFast.packedGroup 6 0x368c03c848f091a00360308dc0800300446d1807919ea43c40008dab0036021486e8dac800300446d1807919ea43c40088da3000e036403c8cf500ba00341d880010dc21b9c34c8da703ba1b5436780830391000600380d900f233d40388041000200c2006c00d0022368c01186250061010600886251b4500c60188daf0022368c03c8e2719e900c60068db10776006c011c0850106391a00dc0111b46001c6d381dd01b201e467a805d1c4500360088da3000e036403c8cf51b6607a46d38171022a42ec00380d900f233d402e80111b4636cc0f4800d20b2420c80b801b1b560d9408780131899006e0088da31b6607a403c8cf500ba001c06c800d0d9e1b840078db5004600c401b8da90446001c06380c300f233d400d826d0b2e00bc71b83d71b7236dc3898dbe804700446d18db303d201e467a805d000e0364006801b000a01d449d400f80f233d401c8022801b36cc0088da30002003c0068da900461b847eb810f1bd236aa011c00701b201e467a801b000a01d4038400d9b4e01e467a800d0022368c00380d902e23392008c00701e200446db84f31b7601e467a8023088236fa011c0111b6e13cc03c8cf51b5e097c39280111b6e13ec6de84f31b7636bc03c8cf5000e03646d3817d03c2083c1d883b3002f432c6d940119b5e008c6d582d500821b847f48fd700223a1c1e880170841004602086e11b5e008c6d582d500f233d421b8dbb1d0e13bc0088dbc808301e467a800701b2006c002816702d22f148134023803600140b38007018e01e40028b2b1652008c6db84f309ee13f427d822f1b7a2e446e086b51b661e0c0cc402382d2001c06c807919ea008c3708f71204d008e0b48daf000e036403c8cf51fd236c44d3827122ca36a46dc8fb70526165c6798e44802312347f4800701b201e467a805d084a004414d86ce800f008c0038db700d6010405d8dab05aa01e467a8f2300ba001424a80c11b7e035c1798dad010a045c82c8e2115be165c4d78f311b69045e06080071b6e01ac24a800501ae0be408b40c19b7e03046dc80871b82001c6db84950046010405d8dab05aa01e467a8f2300ba00142ce86cb1b66045c4f483d3073a1d1c39841179b6607a40f68e2e8183001c6db8b310b2e02ec0038db7008237040608db3004636ac16a807919ea3c8c1338da309e613ec6dd8dbd03da36fc2208c468183001c6db8495004601e467a80050d9636fa011d031022e36f402080bb1b560b54791807919ea0304011823f1b66001c6db806b0ffd045e02080bb1b560b54791807919ea0304011823f1b66001c6db806b000a12442448dc11b720be480f40238182368c0038db700d6010403c8cf5000a43dc6e081171b7a12246dc901f0046369a08bc007053d030600d800502ce02f40038db700f233d40208f2302d213cc27d8dbb1b7a12446e08dbf0882098412f8db30e4a045c6d34007818202f400340c180f233d40208f23017636ac16a8e8706c236fa003c1af00ce0304243848d1b72001c6de40c1808202ec6d582d51e460302003c07919ea001480f8f1f008202ec6d582d500f233d4791837d1b8236fc17985a11b5a2aa439d8fd70ece1b84210800722b106be02080bb1b560b5403c8cf51e46368c0d7859703ca37046df8361091a01820f2c041017636ac16a8f2303c906be02080bb1b560b5479181af1b8207962478308835f368c02080bb1b5601e467a8dbf0b4210e43db85e70e2201860308dbc817702ec1778dad05ee37040208f2300f233d46df862b1bd236a43b481af0bca1d2c6dc8adf1c8626bc6da40bb80d2001480f8db903ca02ec6db41e580d2001429d40bb80d2001405d83671b7902ee0348dbf090e0104791807919ea001406b84991b82166c16c8713017636c20d7c2d30d3902ee05d81eb1b4501060208dae8223040c25a4041808236fa03acfa51b4d01060888041000a16742d08dc11b6e0bb423d404180f233d40d7806900d601046d58db7087236c413d8da9042a00dc03a86e11fd23f5c1e880bf084506be1748dc100f233d40028369070636ac2e082e305e242b406b8dad03ca0bac0428aa91b66420c7eb86e10746409c0b481af1b462e640f4836521ee08621d1c07919ea11046dd84ed21ee2efc6de438386d201e467a8005118a10ac6db826f1b5201041c1436986d204421c1c07919ea10e401b848517290da61748dc100f233d400282e305e242b46d681e515523f5c37083691b6e123c1b0436980f233d4852807919ea01d401c876a85e30b8c03c8cf5000a035424282f106c215446db436188721b72178c07903c90ba600280b8833b0b6482c40799cea38c403c8dc100ca03bc00282e9092a035c6d485af1b7e18ac1688f231b4e167410a83d10f22420c156874b1b5a1c241788db280f30194077800505d2125406b8f2305fa369c00d82f705e60be46d58dad1b660ecc7188da9050a1d240ce807906ca368c0c2816685d303bc6d38065000a36dc17483611b82126406b82f705e60be46d58dad1b662aa4841874b136e1fba1b0cdb71b7e18ac7188da90bbe056c85383e285d303bc6df8065000a16842cd8dab1b820bdc855429f89da36da14dc1e11b4d0a4e1498db304e236a4374900d089e36b44db8da68527031c1388da901b20014227875b1b59097e791801b000a2b7c813816902ce) (ReplayFast.packedGroup 6 0xff23f7c063091e414a272c13d09c91d2e269804307f90d9650d85131095055e1b281a105ae055c3a547df8d6a44943cf47c582ea3a7a3dbcf45219d1eb60f8891a8e9b1d347a247ab898a140a3d0c0791026048c417476b80e61dac370479f806a03840bb80708f23021416990588f1719ac26084c3210e28b23c1c0bb1ab11dbe40386670f891db611882c68ed72bec3ab41a3834642e23b4c24b0642410c34e82ce8ecb0e541c647618012455a3aec17319f91d6e4af850d12b91d3e015802102a11d367a685ac8e7f1d3439246df8e7e1b7a3a6d0170ee51cfe1cc873e8e933d8c66945bb845e0d0c2dd473f874222aa03ac07510d6048c413473d91ea175c47f473b897a3ccc2704739872642ca39bc7371a2e047c08e898e8e6f21d440a812310611cce28e8e508e6319a4867472d872a1e8a38dcf3921251c5619a8bfc8e2738148a78e38864f131419385468a03153c7b742e19ede42e42a78f6885bb0b8416e8eb0864f131419389270a011c460e08da08e1f092c821470789de249c1934703873242ca380cf2d11e50e2e3d1838b0ee63f3455441bb8cd2197c332866b0462437405a85be8227044c0dd413d825e04f4017462783b6189a1b0c1db06c11bfe1bc8f7a852700e414944cb8ce6349222dc45b09951bee04287f68def038c81344cd80521332374c6c922651b76364856484471b1c11140c18d12030236cc18d0e310036078800c86033fbc18042298452463229ec5250a791b5606d919a869b00cc1a646cb8d12451235ac1c122c51ace25e87388c6b07bc7d344a38cb2198402d85c309461a847ae863500151a760758ccc80970194025466d8bea40e232ec0f50e9d0a5e2958296899b0074266416f82de34f231bcd5d051506de25e8f6b0a8e06da319c0551ee5189e06e8b508c4b062c6764157a02e420c73b81568bcf0abc61f43db809a056c8c3847f20e2092c208840d07b628822efc1f1171d17161798a0e8b83322479e45b781be2d8404745b18862353a2d7c1430266187a2ccc51f07a216622d5c671180114a62b78c6b0b7a0bdc1c141af835e14a22d3c6c9164d16462958a208aeb17ec50a41af835e26847c2453b823241d2297c5d70c65145e3388ca0835f14bc4d18517035e1b142b2452f8a7620b40f2c52f03c915662fa8f348a7725dc5b589a30a26255a294cb6b1345149e0cd8c888a2f142c4ab451589320e12222c67315d106be0d78555132106be256898112ee06bc4c583f1088a32aa18bc3eb16bd06be339844512ee12b42af8b6b134615542ae8be7097a138433c83eb035e18dc7fe8996835f2dac4d184ad13022644222855f095606bc2a787ab114608745af8907062e25840d18bd51cd239947bb8f350766259a222c97716d6268c0d7854f0a261434416898b0aaa3dac3398991114625840d187071eee3cd41cc8966872f03941cb41af8be2265c2fa89070be626042aa855d12ee0fcc5b589a31fee12cc5af88a3035e11147da898a888b111456544fd8bf20c7479f44c989922b8c3068ae48993180c3048ae0893f2fbc6b744858102017406d8cdc88f71a2428244598d922f62212ce431215108e28281052199101e293845287cb39ec71f81711aa90e1e75883871d6d0f8e17a826c87a714a42ca43d1897a2b2c2708057082200ac1eb84ff1a8614121d2c03f07f61bdc04843498692160a1d1c3f509b50e5e28b870887071294311437d94f2144442c436983ba08221b3c1790f0d0d860bb916a86b71afc5f9430980d64422178c0571e0e104a177c029005a40d4204841285d30504098861e85b7015c424429f86aa2e4a14dc8350536047c091882a853721bc08e8988816314543b786d91fd21c9420e80bd0162082203ec48d083a01f428a4293887a45847d6826484cf03dc5be410b82163c0a12fc55b092a141a11fc375027e138c33584c109860d6a111c5f51e2d087608381b68433013c7c14215809e02820f5c67521f23e4c3364005800a2b5c0f585d90ba62b520f5cad703d62b72107c55921c9040e3278659020507ae2bc8ad7218907a60c68cec83cb1afc5ef41af8bea358a0cec3751409045e2f98ae8822b14d4334835c821f101c27340d9851e0e2a061c31f050d03062ba9094817f17ec16740bb805600840a4407980f2047c09088a480f3239c08e898c80eb01d4470811d130901d608f81211139018670880611bd605ec68e406182ea05bc68140418bea17ec25a403185b63882011c3971a6d006e25e8806802f0fac2218924802303940ce400f90660e741d08842801b0bb431c832e800f11dc69d8b1e800b1e7c5db87a1153900060068dab1c6a00346d580111b4601e467a8da702e2000405f800701b236bc16980051b5a36dc6df844f216a165c6dc89ab1c890036000800701860872002c00105a636b416c8dc105aa16446d54001800201e40068db91b4e006c6db80111b4633d40028dab001e1b8457d8fd71662165c7a486fa801b00446d1807909161224006400f9b4e00146d580111b4601e467a8171000e000400d8db701b201c400780031b6a3cc42cb85a72281001662f80111b4601e467a8171004636bc00380d9018e00147db86e9201a005c6d689b70eb636ca00bc6e9201a008c6d78001003636dc00380d90b2237046df862b0e621c241d88016804703c4003401b8022))) (q (ReplayFast.packedGroup 6 0x1f8426b84570e35135e4b9845786760b867758be6847f08fc26b82e10742297428586c907132b242b2423f89ae0b847c283a108ae02543478d8b0baa0e2478e850b0772080411f885e8d1f0b847c28457012a292c4cb850b0eca2c4409f87da88af02540a2868f012a1e5422b908f18751e560a289d10d1f1e2c8ba84e28af71b241e24095812a2a744ec8a1d1962180c54d436d86761a045488991150102563ca836d05c202542bd868f1f0a1c6c6f18d8a8d1f254c73c88ac8af727444b988d506762fe21b6c79505c202541b684d70af63e1438d890b077a075c08c8bd68af70b8426b83a106760db433c8f85000a175454384b90fa215ea26bc36d08ae3e121b6c9d105c22a3c7428a8b07420cec4c542e193521ea45fa4095812a0db44ec8a1d07420b821b6c09506da3e1400284d70a161a246448555124e1eaa26bc9971f090db604a868f09ae1f8469586790742265c1b6813706ea417c0ce866b0682211c4d189a1074d268e70784d31daa1aec1ec916c932f3c743f044d7812a30ec5fa84d70f6d1a3e04a8a130f52265c34789a89343142c2aa86dc932f144442284d7826e242c1de81d6812b02544cb87a90fc20dc42d38f1d09ad265e7c28a811522276450e8a890d020cec4c8c4b90c9a15ac54d47b7939a144441b45a78a160e362d386dc812b1edc3f087a90676001404a8981071a262e52e87d18a16096a3dbc09513023e141c6c9d9143a0e3454440959302025400287a90fa2142c3f0833b04b50db66998d2a84b71a0435d854f06d60db435c825b02aa17fc3db47e188ae27423e8c0950f52297426bca8115222764544833b0d0212e42bd409593020e9c04a8ede869b074431a8194812b135c4c083a706ea0d3404a8f850fa102561248094869b3e145408a8914a2218425c83b902f21f8204ac2ab037e119c05f809d050237646c28033069a43d404a44d793021a545408a91153a2a2452884b909ae300c5cf811914ee2d64498498594fe2924858892a930334bc4dd8d2f074228023c1c783209125de11882a692cf25d47d0892c92c314ac11f495f897a22aa3b2ca1711aa2a0c3b289d08c1f0c0c30748ed818e23b24abc313063f0c7c06b493b818e0bdc36882868fb7292c4e883950fb5249602981d6923b444c1e24919a32e2c7c78549078e821042479c28910660a12470c289050a0134419c0ed0da11ea63d48a1c8b2307c48cb848103a5150e2c881390a5615942a181d090131f74404479594f21e5453f459f8652167a004c0091065234e0048c088953002425444e580121392319c0090c651e2e004878a827b002409e45af801216ba2efc0090bbd169e00485a68c0b0024302423f801208fa177c00905dd042e004810a8c3f002430f48ab8012411a174c00905d107ae00481ea9153002480f40b9801202e239ac0090e69167e004859e88f3002423c431580120c521eec00907b904b6004812c914b002487e48a3801238da44ec00921bd21ae00490f890b3002487344a78012129a425c0091861211e0049086881300242044829801242b2411c009171d0a5e00482968fff00243ff47e7801222a206bc00901ad00be004802e8fc7002478d47e180d613623eec123023e208a3edc8d511c621623e8ca9d14a22e7c498434984720d223d9c31d017d0e361c688dc8f53285c2ea8a1a8a7714ec85947a58cea3c823cac5d5105115062fd809d05990e2e19d83950cfa452c78e836d0a220e2a22bc9d70baa27621c4ca4f0baa29421adc5f506b5033e2b5844b09720fdc26a8c450a82280c346838880d72a048548a9080cf0024861406587fe1382013c009028243ea004c06b00120dec0048c0d00d50026789806b0d9201943398009004e033c2858e2b118501963d287951e221ea4033806508ae008a3d2c52500d60de43d2437384a617e487f406986e62992004c02700d2019414580091e221ecc3d486731e3a142c5cb88c3197a3cea3e0c5f708b11ea603580090fb60de41b887950f5204843e587c084231b241e3420b82e205ac57540ad842202b410547a580ce01940cb4577828a139a22ec53108b9033629881aa81971b847f4889280d715dc065800900d60ddc06687e680d7032c03583811b2e32643ed80090f6601ac83187948f2f110c48545ad872a3a9478c45a58242192a035c0cb001201ac1bf87e680d7032c3e880090f66169406580090f661e5c3d2806b00ce09ec6e88f1d0a1616b23d2c0090fba00240348065163208dc11c828706421e923e8c3751b2d1e5e00487b30cfa1f8c3cb8a670fb91e5e06580090f660dd46cb8f81019600243d9867d0d2200243f1806900ca173c14387e10d821e5a2d2cf810b4902fe04e80be8af715ec26a476183c20822065c0cb0aef1f445cb854f0ec1032e0658f1488af0024066d1750f65032e06680cb075a1f44004845700d601a43d987dd073a43542bb884688af01ac034884b00121ecc3f1839d0d7e211c22b86850aef15dc3f0484b8c52212c00487b30fc21724423484b819e033403580690d0a3252423c06900ce32320eac05703a9210e2648f00906b19ac27144a98952406a419c67321ae1374319482f8d561a9c31f482d9d2a39c40e08e1a9057291c2eb8a1c904f2b6456d8f2715c91fde04680008fe3104c20785f719bd183e7408dd5038639aa1fec75f0c1e) (q (ReplayFast.packedGroup 6 0x1a24498856522720f5c294409384b6024c12787ab08ae1634049825b0b2e40241f590330a2206743db88450716213a3d5c09304b6093c2c6845704e6024c12d900919be0fac2fb87ab107240cc2888375124a1eda41cc25b201209cc1ab835f107219ac02b8897061214a474847ab925e236c3f88a748b1b024c12d824f0f56024c12d900919be17dc7b1858c8f57024c12d824f012609cc1b8825b2012337c2fb8f630f551fc654c8f970886112c4858a8688af024c12d824f04b6143422b458d8b1a00841ec83710587299410882c303a6242c88947aba01215bc1ab835f1072015c0a5830900d208442de83190b4f44c41d7409384e6024c3f888c90b4e096c13980930fe221b43d5891106662c641a58237023224c48044925903242c4427491193aa243482589ba8f57142c4eb87ab149d169e3f885a7207d21b643688c9920225944a98891a16225e2436c749046e40241f58f511192236c44890b111591fc63f882730bb614344ac47f18a1a169e12d8607046e115a2c6c7f12272249227fc14d0001024e27f850d0a16096c2c685a710da1c54049486d9f0240241f5864b0fcb046449845a78f6e0de42d3458d89fe1434346827304b616340d7809312f21b241bc8b3b16851636286858d046e1d266e18b1911591636286850b2012337c1f586a91ea2236c46c91211c9d13fe27f827304b615bc3a486711e3a275c2c683eb0b1632ac4e786a11e69163678e867913aa16343548b430726408a3a4c2730bb6096c2b7903307d60fc47ff8f1d13b913fe12d845788ae4022139c25b208a093c3448a5d0a16096c8228c3500b21a2c88e85f1095a103c7b18749159a0f5c36584ff08f609c413988f68f570ccc50b445787d640ca1bec67520be04dc0ce866508ad096e1be825b14ba1a2c3f280950bb621b42868ab50cea09241ba833903760d5a12dc7ab0d1629743f2825b012a176c2868ab484b71f94488850b210a250c1ce898704b625ca4c3c39d0a1614344c3494394aa1434525491193a214344f0437d86fa1eae52e891114350df6345837d019e176c2ec83750f5610ec28689e1156a289451684ad0742103476a47ab8d160df406785db0bb21eac1c983a7144228b4413894317a628e2516d085074d28862ed85d9210a27ca3d5c68b019e176c2ec8a2113621eac78e868b019e17644f08525095a10344ed83f11ded288634580cf0bb6176462a882713e6250c6098a3886fb0df41c98a5d0a161f94510897304b62742510c50b072614344f08987930e096e199825a8fcb176450d47ab9e3a27ca1bec7e5144229743d588190f6e3e841be4a218fca176452e886d8a26143443647e58d1629743f2809494371a2c04a47e58a1617642ed850d13c2261c55a833322f61f9450bc39d04b5283e201889c940f28fc2e98a1a92d325942ed8968940b174c2e7892e929b253442f49339256174c4994a01a1ae052a204c5f7081127ae2e785db149926764ce85cf204126764bc85d31339045612781148ae715cc27084c1098609424dbc31d042126be2fc8f3484a30944122802e934f337c7f68251005d268e3f189a087870f0c3f385648ae714d433384e0822b14d408a85710ae61e524d0c13d226d265e480896d16be226a4c8cf9505951396876858d0cce15cc272498b880a2cfc40344098a721004204474d8ae21d324bdc6c50a8524c683881d6924f0074051449d8e86127446a41b1836230e246ec4c5041d0a8601682a0836b2c240da874291ab12fc33b48bb8c3243aa397c72f005d1fa62718795828e1e522d7c6670b5e138a3edc6b30fb51eae04987aa8e5f1cbc27147e59492176452a47e18d6614743edc41111851f460ad82868f5725bc2ec89868f53110c51947a383f2035a3cac135005d1d960858fe28e5b131c455471b820e052a38ac37907191a3e1bc8210852f0de414b436d840230a211fc4291d3104a60b5812884073fc45f34095812a033c4ec8a1d03fa080c65885ff2291080e54d8c13126107f606789d903fa25ec11f88dd17e2218404a86c5143a0cec1b6852b04050db646e8bf9150108fe06781fd14a228744ec897b06760d2c08c90750e59080e4ec83a1047d07f60678a51143a27643f287e906da23741d08681034630a41db8cb10d7607f410182d909220f521b6c675012a033c50e89d915362e9419d83a106da2a243508561179a24c22eac54f146116ee28e88c2871315543d540cf812a033c3638a5d06560e24280c39307890e2628586c70711135e28e86dc88af075c2b0811700a10f462fa8f8c847f14042b240cf812a260406786c51e3a142c1c440cf812a27444d480cf13761b1428e85650a9e32e2067c0cf12a60f443628ea3047d0f464e68715106d08fe19a89cd0cf2273c25c8f851a321fea067c675139a275406786a10ac2045c48689cb0f2e3e7a067c9cd139e033c25689ca812b025411f89d9143a0f4446e81a308ad0f4626b85d5000a025411f86c90a8621845f3851d11861a2409986dd071a22ec1e88ced08fa2ebc50a44d7847e0e9c2ea8005012a135c50e89d9074219cc25e8f6b17ce14743598689070204cc2118c83115616ec1a1822711e5175604a823f1522135c2ea897a88af2a241d08f6f0a9e115c3d145d597ce1474461811907d62c3226bcba50129115e0cd8742847f08fc04a8f850f52) (ReplayFast.packedGroup 6 0x172c08a8093151a274419984e58d0612dc7ee4347822a024c00489d3152624b446b8333068e17c430c8a730d1a142c1a58119023a2c4442d8a8509ca112c374c3eb1f2d1a3608a80091e3a274a30cc009022a0d1c4e9867d0c0d0456004868b0bb2174c08a899d132a44742ec85d3132a16342e988a1120a12b44bf808d0c3210ec23846198ba6255208ac5d30bb6024c004861913f219f408a86930a263dac44241158012174c2ed861913f2176456a8093022a282c3338fdc822b00242e985db0c3223e42ec8ad50126252408a850b087615cc5af8405155504562ed85d30c32002408a46198c321a2c88e8619012625ec2e985d9001227bc30dc7ed10f9186604986190b1a174c2ec8009213a27ba30cc093001216bc2f884ad0c32449c87685d30876144c7f687e3134220444328b5f1039186600480930b5e3c742f8912721da174c4598fed0fc6268441e851318dd181e7fa80928b5f174c2ec8009127e23c452e843b095a0d965af8aa481270024345809306ca16bc04a899d072a04f4125860709a2026417e831d0c32173c54c8a4f1caa3ba230cc009072a42f452640998bf20262303c0091bc60e522f7c1630e9916be1b285af019f1a2c88e80ce8b5f0884049458d8bea1da2110c6c50bea002419084ad0c7e315c25582210aaf264416443658012176c2e983651576143408a4365812600242ab8ba906c9155e2fa85d30bb216342ab8769156516362fa85d30bb21da44ca45578bea1da428685d30bb228dc47843658bea174c2ec8ab30642092c04cc0bf059e02646fb434793a6259c54541159e3a27e2049c009012604541a381af133a25d4480875b095a0a544b685ef0886112c4858970868f142c004868b068e0e542a1813d0a22253438a85570b9e281454c8365149d155e549892d06ca2932268c8d70b9e236a1a3c68d0d16033c88e83471256284c4e68c1314f90d1e3a48237208637441f585670c9613441a3864c8a9b3c741ca4115812604522a1ca070b9e28621cac9d30b9e275a049c0090bb6174c049850d0a2626244998a2713c62aec55c886f06ca421452b43658666335208acf1d022904f653d85cf14fd04560048d9513a5024e2e98009012625542e985db00123c744f189f90c0e40cc11b83eb2085024e2e985d91e3a27ba004c09300121a2c36080ce81270024049868b012a045409e824f0a9904f60498009027a0e541b284bd0a863f7448043659302155a08ac36500121a2c04a81150125150e1ca8009027a150c44889688aaf24344eb8b9f1375153642c9008872b002409e83950cfa1534049868b012a155c2b786930a1615cc36e840b0806125c25a889d124609a486743958126002409e89d5072a275a2a6c09300121a2c04a845706cb002404983650cfa1a2c04a86930a1615cc00480930d1602542ab83eb132e150e84e809288db100c7b343658126002434580950aae275448688ad06ca272a1cac6c90baa393a1b2c08d08da2d7c221844b07d6273c58484bf0a9a04640cd81c8827b04f4822824f0d1604f488e80090126155c8228237186a0fac1b28b19035e2404609895c86cb24344568b5f139504f650d8009812617642ed8009027a297428986c113e622045f3896102322fa44cc413d8a8600242ed85d9012619cc3458a5d0a16144c2c6813d0c320d94429881f111220fc4fb82950d1212f45f386b311860e541c083a70266100c7658c83046200ba09ec009012617642ed8a5d0a16144c2c6855708761ccc2b98425027a21e41b281a3102504f62b984030816155c2b78be7025e04f41348479219e10ac49184b48b1b27cc51c888111863dac380842503462b1208ac56f049e04542058403109621ac3ca8269046a3c94867454394ba144c28586c90012176c2ec80930c36150c2d788812002163230dc0090bb6297421a84410a2610ec28585d901261ba42ab888112c2186a374c6e910ce207c5af88128dd31ba424b84b501de0de437f84fb1ae51cce48989dd16be22da30dc9f3213a266230cc52b027224c4274458d8d922f9c3598733026624622abc56f200114a6127885902290676127819c88af04545788f8908060cfc3ca40098126002436285f5064218fc30c861b0966035c1c5c55d1461096e339895e8013024c12d838b186a17c487690450ade1a245f388bb00120e9c3b8438b8126096c2f886c5186a43b4822856f0d122f9c5188af7117600242ae861b075e1dc212dc09304b625ec1c5850b095a1a2425e8be70fb610a4211438b8bb2096c0498f1d12f620ec161c6791e09096e049825b0bb2258452e843b0a2612b440d880f16be218a139c4bf0e8615342ab878284b7297421d85d904b6240c44f8b5f095a25f212dc5d914ba10ec04984ad213a243c4588b5f13b5024e12d86c104e6024c1c589cd130a096c2b7852920ae093c66f85f71ec640d4578837100ae228c161852901260e2c12d856f20ae093c66f85f714e20fac22b892a8a53024c1c589cd12de3e04049838b125625bc4e6833304b6402466f83eb0bee14a43f2834a8a5329c422bcb5f11a10e2e12d809304e6176c1c5824f13ca19f449a8457033a3c1443944578bb6093c66f85f7153e15bc82b83eb16be239a1c5c09304e6176c4f2898d1f02096c13980930bb6279449a900919be0fac35485f7153e2d7c4738f1d0a16))))) (q (q (q (ReplayFast.packedGroup 6 0x2994175838d0a4a009c30c81150056131c06b8f8902ce156c2138e60822b02cc1b8821114ca0bac1c68525174a009c30c802b098e035c0b3855b084e142425388a90cb610347d7410f85da016c1c1823e81670dc4087866506ae093c1b886c9021e19941ab86ff0c4602cc0878371180a0c043508f5d0cc2196418c8e6f04c616f4002410f86e20844195811504921b241b883c7021e0ad42929040856b0dc41ac8319022a0d044238a65180a093c13786cb000a0adc5f382370c5e11642538475128e07d463f8cd10ced043e1b886c9021e14941e1410f86e204541b9810f00aa052c0838c890632093c17e8237180a0adc04a862f08b211d42539131072a1c446688795056a1eaa08ac37104220c7418c8373022a14948a88165075d04561b88373021e0d7c1ab833f1f7219a432f86751402008408a87c10c5d04561b8811519120e4c1ab8331180a02541ca86070b4e11943888cd10f2a1eb65e687ab928a175c4a84795905628ea087c6c90cea1474087851d0f290dce1b88a64860319941ac835700aa1a8c124837306560c0462a40b38016106c180826f01651e8647a8ac71476068c4fa475b89923bca388c71113f910b67a6842d0eb6140a331c6a11eba1964331855f1f82142488a81d2873715ec1cd85a721311e562b280f10c7a125c25a478b9eba43340158cf688c73c3c01584628f0b137c89e47138e2605dc0b88df08c3733bc6638dc90c35144e62e850f0a2623a2396cdd30e5a00ba3c1c8190ed324dc28788208eb7034c3ba474d8056104a3a4ce951d1236323a1c19500fd1cee31e828c8e67453c693471191fa29140d18ace8e0322342eb88828dff1e141e346939caa3862346c68d0b3a1684776468d9d76166c762468b9026203c40a8bab10151a0e74e8d9d02e2396a33ec057082519ee7508dcf05623ac233bc88b111221744388bab10fd199e01580210295195e7c784b4880317dc2008b148c5f0bac8cb83ae8b4f0be42d3462386020f0230dccc71be918663648f7c86e73df404f410f86e6138427183ff026a019e08780668c0f035484845ef86ae0d6402a8f4084a731c41298445888a0d7a26ac3f509aa191c2c045e78d42145a05fc0bf0a820b9c89f45d38e061c443e54425884a16ea2e7c5211185172e20587351ba116be2b784ca8b331b0412585f91cbe0b2203cc7a100f221ca2bbc7dd1012226a2b9c67515d115c63c585768aa71014352410f8cd6043a2a6c56f0e99150e28e873a8377195c0dd452981b6179a266c02b09991446260908c89f31a1c2cc42ef83ce154a133c01f05dd05ee0bd826689cb131433b44db81ca3ad2268c0e51ad5130e04384f8888b015c44b42838bea1112135c26b06260a0a24ecefb1b0a10cc77c4457859e0b3418982a882a7235422f80d302a612720dac0d3036904ee126813a889f19d425e8be70d6604d445542db8cea0b6c840884884af095c4f240938852024a087c33f0f2a043c43543dd8c0640b4317439580123e12096c37510d604b21b9c3710cd6130c260806686cb09ac1a3d1310706394a0d8c0c5036104b6096802900cd095e55f8935182628a2110c4990c4506ce7368ed91ade3b747418e0f0a6e1f7a0cec01f0482451a09ec257049e229208ac7ad03e2054c1ac4069a0de075a013c069049a090c01340cf91ba13140d98e52812719ac1a090cc80d30d5c1af814110d5009e013886b06b10026345800901260454002822100d217e4596837314163cdc1ba86690ae20fac4a68b0102321e5409e851109b501a600481150442024c345800500d206744a68529027a14442a64069822a088400484d100d2173c50281150442002404980cf14ea2a641ca8347149e3b942a143478442024c004868b022a00147c4866920b61fc2067c3950cfa1a2c002824f0bee1a9420484050b1e04f478e8aed019d01a60048221022a0e5433e868b000a024c54a8a93125a01a44a68aed14f6115c5d98ee913d501a61ca854306763b945e68a4d072601a2110c5db022a174c00489f90126088455d89610fda2212110c5db022a174c00480930d1600141108aab0a1a40f2110c5db0ba627e412786a5080a3ecc55d41158012024c08a84ad044217c47f6824f1ba2199c2b8866907ba0d1c33d8f3706ca1e5451743658ae219a489c835c868f274c42d8f1d0a22142c3f48a7a8443286c08ac0090126058c08a82210be2093c4528dd10cd2095a110c5d90012174c049816313de04541be861a82c717d419c82490642113c1678287050a0dd403f4115822a024c2d785f121da3fb43ca8be6822b174c0498009022a17c41278f371ba20fac33483dd02c61434289886e82c71a4c819902e822b12b42e985d900122acc478893f154a0fc41b240cf929a142c2f74093812604540678009072a42744ce40cf819e058c08a809312da00244ba85cb12e619ec0d786930a1615cc212901512e1058e08a80cf001225d42e589730be2024c579898a819f0454067822102c509ce7df8b1882c709cc1998115012618642f890ed00120d1c46c8bed22563fb478e885d005e142c0b18b190e9a3efa1a3c2730666024c272834684e7045430380930c3217c4876867313aa243445689cb22563fb404680a7005e1f8c36289a1106e0474000810704e6273c231844b16a61ab2303c619068e19ec3034619868e) (q (ReplayFast.packedGroup 6 0x2e7c53142a9902a223442a860f1041051e2eb8146854f38546bf81771d1909b647f888d158644d4568426b91d6157c23a854681270e543d2847509ca05743d080930e220fd4322823b0d71024e1ca80928487090c289424d9116220c0da8c448487143c4f3836d14b506d644183f510e904568658115096906ce720816d1abd068e38987331a2105763d08c450e21051e47f88e314dd047e08f849c826f12cc3bd411f823e35fc21c8ef4823f10fc2188d80822f199c33e40cf80b60e541d380ce81271c443d08c490125003e36f831f001e051a087c5d91056175c4ff81a315a1033e86d81b2801f047c0074061a0061a7c0da8d58804f04dc25680b3180a009c12781fd00c20e5486d8ba5074e103409a8ed4804f018409b86c506ae19942d5865f0cea045c335837d019e118c1ab866b067e19a41af814121c210340ae810f0852009a09bcc05026e016c059839504230e9c1a9415d82ba23cc1368210826f018409b835716960d64121824d0262009c09dc429056d04de34480610cd6033c09b8061004e1a243358341018210a436582f7068d033e4858555004e0f7c74880ce826f04dc292834c822b03547bf411382262512087c3e9004d0346176832e80c303445a38669141601840688b470cbe101c0688b470cca02cc1d38675022a045c1ca90db021e04b6264805b000a3c02087c06101a2092433a8b470cca045408b813b025a0cfc292810f018108ee3018ac2821f17ec33580b5021e0b2208ac0d10492045419085f51ef104560688c1502320184124917701660e9c20681fd028e0e5409a8115000a132402d8f0c822b2d1c19f865f0cca19ac124813b02d219d41a28597022a08ec75441159ef20a9c1358114854f031c06a804084770aac18986f50552375c768803d042e08ec395860b1fae1b8c55488af1d8e09dc6bf426b8f320a3212bc805059106ce0028842828f26c418f8389074504d60a381b3156d034603080d1169e348c06884ad0166018409a8323081a07f4059839521b6018409d80a7026a0e9c0a38ef91bae04b401683c9054e3b4412b82370b0a253c556808d11f9095e1ca808121b60e9c1a283571d520cc42be803d0562085c04987a7122a08ec340872b0c9a12ec2d440d180c204ec13580d1049e100409640d180c22d3c059806104d60e5486d80d1026a0e5486d81fd07fe08dc12b871108b61494193c555064d095e5f18d890bae095a1ffc35f06ae0464198809307ea13643238581104e1eb4415426b80c204d405983a70276029c1359171049e0d7c1ab865f0cd20cfc1ca82a721b60ffc02d84c91bb63b4c75582b11f16252a1ffd00922720f5c54b8499205109ae0308b4f016609ac191c9b1072a0342135c0b304d60c8c2ca8253872a132486d8f8b04a50e2686d850d063d0c8e13580610276029c09a80b30b260e5486d83a703fa10340a38dd7064608dc1c1c5870b0a209a191cc9d0cea0d7c1ab8ea9023219ac198865f12ee024c76884d90562191c3d58580826b14ac09a431f937e0e641ce89ac826b04fc09a426b8a4a01820aec28d02ba0a22129c395099229a477489fa81a328ec4fa8adb067603420d9c3f107ea2a9a0a3c3f307ea2a82089cc1315b5034651d8bcd1289024e232893680c30e0c030406787fe1c02030c06704a601845a38249182a0c8c335865f0682199c04987770aba43342508f4d04d60c7c1464093912e013c3338445222a1dd464480c501a6010424184b480c3094c0a383590cbe114c0a3835906be09341a0865f0cd6093c129806700c21d4c86640618166051c1af8359049a21ac198866504a6019c33a8093022e0344030842681a30d641a0865f0cd60e9c88a88f7219a0e547a190db0365024e059824f03fa08dc1d380d100c2003c345865f01260e240028113105a361421e838a81a30d04059816701a20dcc049863688cb2b045e68a2a87173bdc6c1843f1dfd094e0338465180a30545a3866504a60c8c05985630f4a142c0fe838b074e129c24f91970ee9129e26a84a71105135626a85d90e01135625384d510e9131e1ca90da88cb30140a3835906820d7c121824d005e19a432f86650cd6093c03380b30cea131c279816708ca0344069840d022e0dcc8148636898f0d641988c7f084d119688a84f319120fa4475847508c5051e602806701660e9c0a3824f112e11147f2900900b60e541a9d0db09923b820a3c0b303fa019c1d38675028e0d4c1ca90db0532127c44588751106045c3808c4886a702cc2f7877506a612b423241478166019c1d38147072a436c24f8478894f1a541ffc5db0bb222021c5c9b11e8e436a0a3c6750bde1dd433283530e76465a033c067168e3054335865f028e147427083090845019e28e8067026b20d41ac4067826a147460285bb07d6019c1c58023072a208440a8b5f10d10e2e3ba838b0d8a465a033c3ff00cd024e32f809288f32824410446586e60a3222cc84d10820cec213c395001e20844268bcd11150e0e077821084db031c136437381a20314197437182fa3a2a1b2cd5b05ea3ea2180c2950c1a17aa15bc10b08f21a2415ac365018102ce05983710c32084411fc525071908463bd86d100920d7a08ad13f058d02ce0598371071a084429281150cca0d5c13786630fd50456059837114ca084433a8f350c7a164405983710422) (ReplayFast.packedGroup 6 0x11bc0e9420387120eac55e820313f50eae4fd83a320c6221a1d1c5250e290e2e6ef85ea8713003c4cf437f872a1cda1bec8b90246279a1bbcab115460fc45444375801e06ba1b7c15b032a04ae029815b08fe1a74838812b0272103439a8a0a86db15848cb4363892e1e8a1afc4df222d0d7600f836286b30de43f38a6486a710641a9827704fa1a347538ec322aa3bca1a9cd7d0b3635ea1a8c39513fd0d3607b83478a6e0bba14cc29912110d061a3834100122a721a3c3411f0a2a721a0c34120d2217a1a0c9d7001e0d044bc4345897a147c343900709c6100c21684228683418c5f4907b14fd0cfe1bd8a4284d70dfc135433d80c6021c24390588677075c0e9810723090ce66bc85371a6105d60b981751a7d0896112800f04b10c9e30186410d7a14dc38143238a2e0c7e3308a0a85ff08e417f4309874e002a180c6c904350bfe007895a858b01441628f3a85d310e42f042db806a26f20b7cdef1aae0b6c0b781791a290b6e6ab875d1a010b2600e874c856f346c41042b58052007412c429b9d761234760407980f2182414d42a98a56268c3f1846c854f147400d40a5904221a40a68737014a1fdc40a4299926e048c44c426d8c06419a00bcc45002e17a205dc0bb0a2107560a181d509cd09ae29685928137104c33e809a84a711f423f91111e69093e2cf83c4849b0c74124c379078d090e29d87ca83ff07fc2bd423588a218740e842058d123bbc28441ff8c0e465c32b41fd84de433a0ddc7af22e506d607784b480cb130403241b38d423d7400586a309da0bac1d583bb0785058e176893a8283003c3c04075837e01d2092c3eb0b75018625f812500c205020aec9f103a5054e36487f2828f15346e84141824a2c2209ec31d0b3104ee12a8a0e826303b416741258176054a08fd03713a9044e37485ba8217049445740d98d8a2c8a061c87b089621a2049caa108962b02042c7e3226d0186030918b104901ae09a806a806300bc08581050a05009e241804f1831003e0138031001e33240b140278166009c1bb800f0062093c1ca90db1ba219a42b385f119920dd409e808508f2024c06188e311fa0c0447d40c391c62262049c9b921c63ba2042c395125229a45368301142100c6059802700620ddc263403181660e9c00780310bea04c2018c02706ee0e5406180b3074e003c06c8093037e04c42f9803113be1ee44dc87bb13ea24544fe83b903fe081414a83b720ca2f3450182ff0c220cf42258fe7160900c6007802706ee0e5406c80c30c5204ec08983b903fe081419d8681076e1ae435d82d90922452c1b78729010a00c408f8fa28277003c01380b3074e024c09885f306ee0e5406c80c3148a28ec4908a23077207fc102813b0f9a1f3c5228681076e1ae435d82ff0c220f5209dd06b174a28aa098c6750d8a15cc5918fdb0015024e06c80c3004e0ddc1ca809311c622e2049c0d90186009c1bb839501660dd404988e311fa2f4c44c40d9804e0dd41bb839501661162061c00f004e0ddc05983951392284419d80c301b20ce2061c0b3004e0ddc061411f8ad21a0435c914b0b5a16742c1400f804e0ddc059800f072a047c5728a6f13fe04c452389ff0d82304c4a8413189923ba208fc0b3004e0ddc129800f0166009c1bb839521b61b04061811f173e40ac48a411f8c062e7c4a7410f851e1802067ca9b14ee112c54440c3872a2cd2049c8c7109a238c508400f804e0ddc05980cf004e0dd4007807f04f2024c0eb80490da2248c17490ce8127009c007827f05020dd403f80c3012606cc60d40938166009c1bb8375001e0a0413f8279072a030c86d83a702ba01fc1ae83410e6244c448d816717a2024c39e8e171c9a05ac74740c3804e1894007c00f174a030c013837701660e5486d83a70532043c34482da821f003c061810f004e10341ba866b0cbe0d0404d886b06120ad4365410f8186003c013837506aa05140a081310cfa099c09d40c3801e009c1ba8377016619d42b8810f0492047c1ae83a703fa19ac332865f072a02fc86d8135054e030a08fc10f0492003c0138377016619d41a88141072a0e9c0fe90db05320ba408f84950eca09a411a8d61219d043e0078571004e0dd41bb80b30cea0e540da83a703fa436c14c810f028e0e2c47581d7090217f20dac00f01660e542b8802706ea0ddc33a8351028204c41d381fd21b60a64087811f028e0e2c27588aa836706ec1ae400f872a003c013837701662f9c1a883a721b60a64227415d953a29444ec904f1535045e13482868127019c154400f872a009c1ba83770166024c0d9840d0d3a11f4007824904ce115a007c095021e090c1f5800f074e057408b8efe82bb045c70b8d8502ba05b43838e4c8367024c05983a7004e0ddc1ba8395012a003c14c8675023e030c21584291ea6090c1c584eb09e6158c15381a3026a10fc41387950f4a341414c89770f560a540d941478ed2143c55b8ac30a5e296a08bc1470f55030e03381b51df1024e05983a7004e0ddc1ba8395012a003c14c867506aa0d4408b811f0856024c0878243071623ac27880410b66030a087c0670499024e33a80b3004e0ddc1ba8395012a0e9c0078117023e199c14c810f0a16158c47584eb0bfa09ac3d0826d0bae024a087c095074e003c1c58327012a144c3d0810f048609320a3c14715ba))) (q (ReplayFast.packedGroup 6 0x1246aa8039072a1272024c0490b76054206ac03904c9032e065804f0b75032e00180d51b9e032c2608e3e819700cc0aa80cb080e000c06a8dcf1f3217ec20c8c2d185e3cec28340d580661064001817901aa38fc28385550aba087473d80f31ccd0356065804f095a00cc75f8eb9085e000c0bc879301aa355475e80db090e26ac2cb8482819703ec75e8487019503ee2038003042a373c20c817901aa38fc065829b1cf603cc5e78e6681e71cfc31340d580663afc0278eb9085e000c0bc87931aaa1b543708fe918c23b048af8420819700cc75f804f1d7210bc0bc88930ec61a6c1ca8518809f00cc75f800302f2013c75d869d1b9e390c75e84590196013c75d8e431d7a121c001869d1b9e00cc0bc84631c7e39ec06e80d50386242c283855d0859032e0278ebb0066100475f40bd801e1d3a027c0bd1aaa015c20386d102fe013c0018479185a30bc065854308fa3cea05ec0bd1b9e013c02b8033000605e46168c2f00da3cc4344847909ba032c233880702160aac0a082888197125402b8407185e1d5476684b4817b000c34e404f8006013c03ec69d1b9d013e0828e3f020e399c0f180f302f2056480b8725017900ce2af803300061494279854308a100ce0198eb90a4a000c34e8dcf09be015c2af8ec11cf605e43c2871b029611cc73386971d7a070c29b880c806739ec2af84070db23554070829b1d7605e42198039019601ca001c0331d72000c6e78e7b039a399c0ed81bf02f2013c6aa80e10839013e0018dcf039a399c02781bf080e30b4617807d092a1b440bf8e3f01f6028c2b084b481f703ec6168c2f08ee120475e8f3b1d8214dc24482ee80fb07a40018dcf009e101c6168c2f1d7601f424086d11e7605fc283407d80663ae41e581e91d7e10bc03180031b9e39ec0e68e6703b6020c02781bf02f2101c6168c2f014604ac3bc82c1177a3cec7508eb11d82011410b8c6100fa1d7c26785c7029e113a095c2ab02f230b46178eb301ca082439290510dae318476082c51e763a8415f80451d623b0c10b878c8067000c6e78e7b039a399c0ed804f037e101c23f83a5006604ac6aa40339d7605e46168c2f01c20824392869915be00cc75081b9177610dc7598ebf007f1de44754033a0e211fc6168c2f1ad20aec1628eb31d620a6c37d40038272399c73d80031aaa036c01f8eb900ae06fc0bc8407185a30bc0198ebf09be157c2b188eb1d8211f40f083a5081a082475d85790b561c9425a8ec300121b6c24c868d05d100ce06d81bf02f2101c01983a51d7610dc36a86e30dce41fc34c820922c2077c7608eb7092e177c3f38eb10a523aca1d2c495180a1d5488e84b4806700cc06d8c2d185e119c23e80911e761bcc760869922c104e60448eac81ab07741b484bb0e41000e01f8eb9074a06fc0bc846302b638fc09c8e7b06d21c9480b80031d7611d422d4003807e3ae42318e3f037e05e41d28e7b06d21c8c83f8725202e1c840ee805f02b604e42038453071a020461781590006247c04882ab08ce44e420683d91d9a3af425a848701aa1264367832f1d8a0b64759403f807e0e9606e8e7a807f101c01f8ebf08aa38fc36c81bf02f2355473d83a506d1115601f8ebf037e05e420384ef1d821b646aa8e7b03c2107610483a5894e1c9201fc3eb083a38fc01f8421074a3552210ce6702f210f436a86e705271a6405ec6271cf500fe20e8e3f07d606fc73d80bd1d7610bc1e5803f08ce11a475e83a51aaa0a4c76085451f8d0e962dd814e807f00fc0bc84e3074a3554267814e817b39ec20e8e3f007e06fc0bc80bd08ce024437986990412078426a40bd9cf600fc0df8179080e139404886ed0de61b3434c8209017a07840ef8ec11d6e128462885df0ffe3af46108454883b142c1c6803f037e10843b186f3083a024475d846709cb11a47a18ebc884306fc0bc869906d239ea20ec3cb085e00fc0bc8421083a45942cb80bd091e3af47628e7b123e0aac0068eb3055e3d6475844e38daa036c45f44d589f63b02260c105001e351a03bcd5502f201da25dcfe915f6107400a8158829f0414024817f029d129e56f8ffb1d85127e14d8892893b1ac41324453831a114a241c69300b63b1223cc00f19a511d602b8753020e0f5c20785f7134e232a237d1651d7511b6004820288cb0acc085446382fe056a22dc7731ccd11661fe8d54880310d476143fd886e0f3c2438ca50da905e60bc8e7a87cb14740a6435f820a0d7a0bcc1791c7e05ac70483e51aaa101c0b986d91d7d05e60b4911507ca35540b484011c1205e475f8e09080e114c3bd807f001e073c7618ea109de3ae42bf804309e63aec14d83cb0862224c2bb83fc88a70134479827d218d10060b483e51aaa101c38c43e580da05f41f28ebf09e61002228c00f02991006036817d1d7e100414d8ebb02ee38241f2810501c205a4007835f1d72309401c89b51125053e007814e889f03ec71f4151801e0542222c4fb1c7d10b610e8e66884f071c45a87568827110476144098b8a3ac2203c0f12235100627783e487ff13b476043f1971a2e2c35640178ad6005a193c399064d0fa60b6810a87ab16d45ac8107049610221e3ce971f0d080e1018a4087871fec11b83b70f860bf4147917c87133c245ac42038712080c5348399048623ec10185d314d10eee86886ac8757) (q (ReplayFast.packedGroup 6 0xc70483eb09a6004c05684e90fb102b602480fa811f11a412e401380923afc07980111d7a021c0248ebf002a3adc0ef82e5011e35540018e0909a60fac00980dd01ca373c75980470ef23b0c13e8ea10a7213a46a2401380223af404381df05ca023c6aa83cd00063824269804302f2416488189e90da61d64802872107f6119c2348dcf008e1e643de81bf055601dc3c38eb300262ef411e8eb0811f017421e80e10156035200acec1080e00543ff8ec4802b005476081f9080e125c41180491d62004475e85e50006382475f8eb909a63b0c21d84e914f9005676081f9080e125c4118eb100923afc0088ebd000600546aa815b032a13ec75d83cf1d8610d43ff87e71d8a30843fe868d1d662d8c3158616802b012475f841301c2000c70480351d8207e420384971046012475f82650dc641fc0568dcf038e023c33d80151d8502b63718f9d0dc241dc0018e09006a07e4203849710463ac40088ebd02f241c434e87ff06c61f9c15581bf1d8a30841688eb3047a0a745b38013024d020e38484db0e8d01262af8ec08023004402480ad07fd012673d801101060122056ce7b03c202b46e780031c120374008817909e6109c71f40ad88ee39ec0088c2d092601241ef80d11e7902061f687170ece224a008c0111b9e101c2498477010206fc8ae40818022373c23b84931d7e39ec22f80031c1205e41e483d907be3ae475d84d3085e02c2008cebf00063824044803b1cf603740e380ad1d82004473385451e563ae42698081025238fa040c1d722bd004673d80ad1d82000c70481c71d7e03dc0ed808103ee0044369836701963ae43918f2b1fe60332008c725002102b622180ad0006382401d8ebf02f2101c61680dd03c2071c447820908ce04243928eb920a2318405e8eba815b355406d80ac817b0f7c24d8f3d017a12d2068c3bd017b329c06c40ad9d7a3afc0018e091aaa00d40bc80710dce1a6c7218b891d7102460d68072810b000c704803b1d8602146aa80db05120054056844108ce3afc04888510179021615580890006101c026815b01a219ec14282e7010a0cbc73d810104ce3ee2042c2e7095a18ec119840d0f5e0212068c0d11d860aac13e8eb3055e3ac4762862b1ec23adc1cb8e7a81a30aac095827d01a23aca095c499055602240018e0902f2101c33d8285105218e400691970762119c1068e7a815b016400a843908823aec75f83d716b900560018e09007630bc02c80151aaa09f475980ad1d8a0b6431585b706820aac1578eb11d9a0892056c0151aaa09f475980df0006382401d80ad0dda023c15580d1855e1022056c0151aaa09f405684991d66101c06880d703de04ac73d40d185e60be47588eb7055e134473d40ad802a355413e8eb301be000c704803b015a0aac068808e815b000c7048fe9002a355413e8eb301be00ec056846701220346733817905261bca056c00f045212640ad8059036a06ec2f882450552103c58e83d708de3af200ac0031c1200ec0bc806d09c61b5437e84670dc21b8c3738fe91f3a1a648518eb3055601640018e0902f202b476280d10eaa3aec0b083c9002a2e9c20a40d19d8a16247218ebd01a23aec8678f3081a30f3c0b040ad82f2101c31c80d1076202b473d413989f60652014c0031c1205e42798028817b02f473d412b9c7e028e0ee80031c1203740bc84268107000c70484770106373c37980dd038e1a6405e404f8eae38fa024cebb0926101c6168c2f009204ac6aa855f096a3b040278dcf008e1584051412b80923aec0018e0900da038405086e10dce3fa434c80bd037e071c6e7915b0d3a151475c8c25093d02f60bc855f0ec23b02050c0030f3e3822024cebb000638240bc8e6701ee07040ed80491aaa00d407080a10e4a1c8c56f8ff300e606ac05e8c2481433aec0248d5501c2000c7048e6703b607040bc82088093399c00184070abe3b040248dcf008e074405040cb800638240e080f702f23afc06587871aaa042475c40838006382423384770fea373a008c4071152124c0018e090e3a069c0088eb310520bac1c340118006382407b81db0e3a06ac2988407115204ac76280111eba3aea008c1db0106018c2478010825705e417682f91d6601dc75b410987b201341da40cb8006382404080e122c205ec7608eb909f63cac75d8531086e0d82040c1db0006382407b8e3f01023554070865d02f61c7475c81ab017b14c479540818006142c0ca8e3f1c1203dc0bc815b1d721e1c3e4870480ef039444a404f9cf602042468063000638240bc840703c203740e3878f04120b4439288a9202e07bc3728e3e8093000c704803b01021234031817901ee079c0e28e7b01ba189c48f878f0e460aac1688ff30356069c29882911e520a84758403398c241543c3402b880e1ffc76080031c1205e424c8e7b0bbe03940f08e67038214dc104918f0d6900a68b48e3e8007032c75d8495005238fc082804f000630b461780331ea616ec27b8793005500ce0658ebb009e00cc00183e109c202f2015c633051100a60278eb902f201240838e67025600a46aa80390fa601da014c04902560424015801d0052032c75d8c2d185e3cbc602872d0ade0252095c04f1d7200cc07dcebf01e710ec7614049809e3ae40198ebf000603cc21e80491aa903ce0198ebf009e3ae400181791cf6) (ReplayFast.packedGroup 6 0x2ac2047c07d1aae05f473e8e030a6e37ca02fc073072a003c39b814d095a021c040805f009e343c0478d0d02de01f473e853719fd023e0a68737061a17c433888ea810f17c425683e7072a003c039805f009e1b140438a31029a1cdc68540878be212b41f38395001e01cc02786c5010e28c40a687371bfd021e36284ad009e01cc0078395010e17c41f3808f02ee05c40be8091151228c45d08a80812310e4518814d1c4a38742798dec811f2184445886910f610fc809408780be098c766408591fa23bc22588de8103030c445407d90f62ac42878a8880e714940394077a1b6011a039c6c5009e159202fc04f095a17c433886c500be01cc2c790430cc219a432d804d22662332039c6c5009e159436285f104fa09fc25584ad0ce223ac80e83ba80bf04dc0ad9042809f17c425686710d8a156c027863f09661ffc1dd404f8ab61574302404b8c1a06ba024c37d12b5011e76d8ed7086e35ba021c869232a205201fc18306bd00ee17f89f4806b019439740178c06005a019c9f1059500ae39b84fe805301fc19d40158ce226ba009c40304a10046016802104b1003686d8e82800739ec01580131d7200340088ebd0006382400a8dcf08d21fd4378907f202e00ec0148eba802b00ac00a8013001a07840088ebd000638240218ebb00660cf401f9017006a3092021c02b002a004475e800d09120784043840709e600a471f8f4f00be087c0708d55008e022a01fc015001a07840088ebd00660c3c19e403b802a004475e800d0912078404380630066440a01ac79d009d00ce01580131d72004475e800d0912000c704817901ba03846e78d550f3a38fc76180f508620202015c0131d72000c7048ebf09a613a40798c05072a2a0200ac0af000638240098eb90086004475e8179002a38fc0158d55006613cc75d8c25012100ce6aa8eb9000638240bc8ebf0332134c21e84e910ad00ae00a8e3f001a153c00880031c1200ac07b8e67127218d2015c0151c7e101c0198eb105ba0b7c0154033802a38fc01a8eb305a2004c75c800d00223af40018e0902f200ec76282e51d6e07d42a88ebb007e00cc75f879d1b9e11a476187f5138216c201fc0031c1206fc0e381931b9d00ee0088ebd001a12240018e09017207bc73381c1068d00d620382d705b200ae75b82611d89005605b82d100223af40098eb9079a000c7048043001a0784043817901ea1d5c3e380151aaa028c6e7803500563aca01ac21304fa3a8410b8eb105720a8a015c0111d7a0b5c16982d91d6e3ac40158ec4802b3d3c37380a08027005471f80031c121d5c80b8725002605e401a80af06d100d600680151c7e000c70480f500223af424481e1010e05e46168c2f16e21f5c06e80e11d66373c6aa8047007e0dba00ac015006a3554761844108723afc2798eba806b004c0088ebd001a12240018e09006a0d34733403582b60134006854f002230b461781ef021a00d475d849507ae3d4c01781b709ee012c133403582b6061c75f8401002b005475f803b1cce01240f780351c92355201ac0111d7a00340018e0902f2101c02e803501c201cc3708fe902be0b4406b849508dd01260018e0902f238fc0248d55006a03843b54049802a3afc203804d011500ee00a8ebf001a004475e80031c1214dc1b086b51aaa1c740ad9017030e013a00ac013001a07840018e0902f230b4617850b002a3554026803b041203746e7847f07b641c41b68048807730bc391907f007630b423f80031c1200340f08013002a3554838836d009a142c1ed804980223b0c14280b912ae2ef424a8c211ff21a34549403b800638240098dcf010a26ca00ac03504ca3eb40fd4013800638240df81c700f900360088ebd0006382476080491d7e00342438ebb002a004c6aa803504ca1b8457d84fb009d004e760804900223af400684871d76000c0098eb909f6000c7048ebf09a6004475e81791c7e065407a807f011e373a00acebf0006104c6aa801301e63ae2009c13902b500360248ebf001a104c6aa8ec10006004c05e8eb8802702b4006c0131d8a005475b81df00923afc76080111d7a021c0018e09080e00ec6aa803501c2099405586e30dce0b5c16e907f0d323acc469800d03e6373c73382b9038205ec8388eb88077004c76280151d6e012475f8ec100223af40018e09080e01dc04f803b05ae0b7475988d304fa07cc0fb8ea11cce065407b81c102b63b0c75c857f079a0d9c3a586af0e15027e76080631d76017c22240779d82012400180dd01ca373c75980b903ee1d0a01dcec100263b1425280151d6e077c0088ebd010e000c70484072206271c367907f201a1c840068dcf008e00ec0df81c1013e399c15581f301ae0bb40d08eb28077077c0088ebd010e05e43c7400d83be000c7048179038e26cc03b820705563acc1d8800c8027005475b81df00923afc76080111d7a021c0018e0902f217fc17280131d7202c46e7803b01ba071c06580ab1aaa056c0ca84fb1d76018c1e787ef13d20d4c39080771d6502ae02e80aa8197000c70480b11b9e037400a8eb705ca077c0248ebf1d82004475e80870196355402e843720b23aec32e84448197000c0098eb900923afc76080bd880e0134368819509f6100475d40ab81560992058c0131d723b042038c2d185e125c838804180823cea009c0491d7e)))) (q (q (ReplayFast.packedGroup 6 0x1dc040887b00ca215436485d50a7d021e0438119110601dc434887507ee02bc03b800f010e3c1c690890a815f398c43d4087911601dc43481d10336021c6b3800d10ea02bc81d887a815f019442a807700e6131448591791a4212d4016866c810f07440cd888b001e023c4108391018501de039806510aa003c04780770f6620840578087110502be032885500e601dc3648671043617dc33082530a6501de007808f015e01da039c00f00e6023a057c00f02322f9c39b408796660372039c23700e502163cb8fba80ef2fa4420406580ca030a039cb1910810196007808f00ca174c40a40658732003c121808e80ab03cc0b9817d1a51011e027827f00aa162c023807280ab0d540a6835d00aa1f8c03284e0808f09c4023407386aa05343398f3501b501961aa83e480bf15d40a6809d2231011e32c866104c6128c00485bf0992113201ac035008e19e401a404780121a4401a4041829a19cc6a4403596d6200450687f9009e17b44014033872a080a00dc0350a3a00cc00d85bb084a0e540278be7097a465c2a180410eea06040238e99022a080c03b8072808f1b0479840358066147400d85bb084a400c18485f90ce63cea019c033095a00cc2dd8473006a00cc23f85ba806b0c2401985fb0ce63cec1ca85bb0a3a150c2b28d1f0d4600cc2fd84bd0ce600d41d390db025a1a247a580ae806716ec0238be701b614840b481810316017c7f084bd08f600cc0328115000a131c042404797ce16ec26f805f1fc20e540328095074e436c023406586120a0a023c041008d017e1eb8fde808333b40bf80ef04be12d2019c00d04322f9a006cbe701aa14747b58033097a0754067804100be036c1ca83a721b635bc76d800d00a6222c4468441206d00361d390db1db635bc0be800c80bf035428e8f6b0066017c099867321a6021c032836d0222059c12f40878a3a00cc25e84e100be051409981d50ce600bc06c8633046202fc27e808681b3017c00a81030fc1035602f8282819f1b4407381d280bf3dac25e851d0d421964211878b00163e4488387190a0606cc3ff8d9280830104351906c8083401c7b59073097a1a1c28f842307ae04cc7b6803303aa19cc01786330462150404380d5068900ce7b584bd0ce644545f3814302660734019851f0d0e401c282911107ae04ac01786330d5202ba019cbe7028a073409981431ed612f4339805f00821a2430f80331066067c2658343044e08c405f82cd0bf2241c2dd403397ce073402f804100660e541d380cf21b6320a067cbe7028604cc30f8689028a073425e867309960d0c113876c80670efc8268032808316ec5f381cd1ed6445433984df2222033c798850701e2125c02040cf97ce137c02f80d9039a3dac88a80cf0a9a2cbc123813a819f016c00283950eb5017e06c8be7039a04cc0a18f6b222a06fc33980db063a310428e85bb084a1b242bd91111c86033c7908ced04b6001402f8109072a020206cc32117ce04cc09885f5039a0b2c51e86c5142a0364005413184461b1c192891c825715d428b84f8801b0e9c006412980fe04c4368412780ce014a084c68302ea042208fcb7716f21ab2086cbe906a10426693817d1c7104060ae82c681f744543ba8167124e073a07bc00f01a103ce6a087c51c7503867198d3902da37ea06ecb6b0185036e007838081870e54426405390ba003c04780dd109e030c2bc805301b6413c1a040db81c2030c2bc800f011e014c06e884f01b61afc2f88ee90bfe183431f885b04f64112070c0c30af2003c047805301ba213c06d904f06823dd432d82728187036c06180e10d860dec5cd833f10b60d0433f85c907b9038642780e10682413c41b40e1909e038406d835b1f5620da070c0c3001e023c40b8239163220da06ecc9f01b70e5443040bd873a42f41dc83070179036635083c681ab15bc4e240d1872a2692067c1f116e903362bc83828163168c1b540538186014c027834080a7030c06780b100a6272c1ea80d080a7030c05880cf08ce03344ea80d5139e133402980d1921a2754301862913520cd414a8bcd072626045cd86c306f6016c1e082a51d9d033606789cd019a0d2c0909069106d033619a89a881631ed43d888ad019a272c08d89d50c0602c44e6812317f23d441c583370c9219141f583f907de17a45a186b71b1e178c318844703da243418287908163033c06889d50c0603344e5862901aa273c058864520f902c64ea86b70a9e02c451985670ada3d0c29a89d31cae102c13581631cdd035680a809313a5034645682371b860d3c83d89cc819f047c00489d880a7282c12586c10bf2363c39a89d313aa014c7e78600819b22b406689cd15fe40442a940cd8246370c325823707d61a92065c64b07d6402c1a740c394362dac54840bd86663ba463c8b191eca12440f08cc2816f0e8485b40b18d6e153c3d485e8815f08c416640ad964202ae6678433197d028e4108909024224da050c99311de2fc44f6403b8076245204fcb19011d024e34283108123180c0d7408f872a2dac41840878e823f7a042cefd1b0a376477d83fd1dfd013e2f8804f0ce20362039ca9b019e3e6a027cb6b009d017e74d8d9b1bce1f5472c404fa23a017c362804f1461017e0278073072a021c2568081001e053439b805f011e02140489135012502464c983771ae2) (q (ReplayFast.packedGroup 6 0x19cc355843d086e32bc636840d08fe119c1678b4d0566042c0b4878280ef2be460b8437183901c611d8ac080cb2c8467180578d4e1aac04a809b1a5a015c02fc07b07e1016611c896a807302d401c82710c9e194c02c8d2d0b8619bc1ca820300b630dc6a64039812a01dc05a80950172017c590809b011608dc1388c430072000c63d867509e62ed40328bff02e2027c37c4065800631ec07186a70d5605a488f807107e21d445ff405f8172125404a843f08762c6c2798525012a02d433886510d4e19bc339867500ce030c14f8065029a017c08390d3096902e605a8b0f012a19c43378cbf0136001465b82710b2e13cc5d180b900ce05c45f540b9800631a461982d5012a026c65b80e302d2447c8a08b7f17d63d3c3ab40b5816a2c1c64280590172324c6968c87018e165c2cd8c9709320bdc31040c7990a01646968c870872000c63180e30ce21a9c33986ab0cea031c20a83d919160b6c20f811f0ece3c1c37581690ded031e0018c6301c6321423980ab17ba322a05cc003051502d65838c93087e0252056c06d012902ae642847f168901b6036803f0155026e2208b84811732dc21f8ce280ef02b401fc03f034a2c4a01fc43108722c3a010c6a70d5619d45908bff19c605dc0b883f1007e2ed2001c021000619c433980b506320ca405c807704ea2c1c64980c7118a033c2148095232e08fc21f808b01363212067c07704ea324c05c8b07190e032621c8094818f194c2158221070901de00186530c9e01dc010859f000602d43299131219d030e063843f0185031e0708b0f02ee2dfa05cc02106520a0411f87191a12022e353866f0ce61aac33a814d011502d619580218006194c01080b504ea02e205ac39500060084190832d0636194c89780d7018e303c64986290b2e0bf4338866f0cea00ec05a899b0bba03243be8c8115f623045ce8be50eae2fa205ac66f0cea02d486440c780060084329826f017318e486740b5816a031c29e866f0172007a063c66f0ce63ec205cc0950ce21a9c33986ab0cea04841fa811f05e2321205ac66f0cea42f44ad40218042000c1b986530c9e03c405c910d065d008633886a70cde19cc3558675018e033c0f881f501aa036c05a8be5173a049c8cb816b0b6a008206ac0c70a7a033e18983ac818f031c00186530c9e09d486785c3085644c44ab40c98ce219bc1ce8a62818f0e5433790db190101de21585c28043053408f400380ee000c010866f00b6132467840779f0a008600186710cde0012001c02100ee0324337831b050215446498c8700061684236402180ee03b4353866f0ce61aac33a8281004205940a780c701170dfc08f40218c9e19542ae8cb50a06022c01088ca80ef032433780cf06560364101801f01aa0c8406e877f0ce21a9c33986ab0cea0a245838003056a16845c98c8700ee352c08f40d981b2002406ecc2304f6324a06cc32b019e032406ac2370efe0a22067c63901920c8418d80cf04f602540b480d518862c846788c2305c6036465f8433087a333c67184ed09e633ac5da8bff0922021206cc6710ce61034239847f0952336c5ad81d90916121206ac0950cde036406a8f31186e00ca06cc6710cde10ec21f8af915fa2c942bf859d13de3c7410140d58cde3304619859d0065033e04a86710ce619d41448c93160e004421f843911963f6477140c984ee09d404a8b07192610fc21c8c851e62321a063d11503a1030e577820b15e902565b58094817f19fc2b480251dd22fa41ce8ad3077242f407c86150c2605ac0474095872a025205ec07f0e32075a01ace93006902de36084fd021e080a04aca9b143a02541a080b713b102560278094816b036c64940b386b2092204cc321049616340068098815f155c0ce80b4814b3ba463c8491073a0ccc1db83b916323d9407281e10149029e0538a5914922dac8078a5a814f2dac52d804f14aa2ee45244015863e005201ac0350179020e01a8082814b00d4661408f806a1f5a00cc0350031021601a870c80ef01dc647408181020ac41598c4a8103301c1578c0a80ef01ec5bb40738d4e0f143bf4065853e0d543c44061919603bc07e405394c2266a021c4d701ee1b7456180430242149400f4043816603445f489fe805723fc30188fc803f003c0398077010e018404080531042010c0328737029a029401580c70192029c0748461003e383470382a3055a382a032c053104201dc0308081010e2054089886880a701dc030808110d201cc0328855010a023c4418f5700a5023e2fc80151c02198420d8255025102160438815001e023c43a8de310810186043807700ca215400786a1010a22340278061056e088c2ac8737029a10340358b7e80c30214446804f1106003c043807710d2222c63a806110e90216350888b00ca21543648603015e145c0428882815f149c0438077008620844348815001e023c50f81c910ea046425f831709cd021e03b806510aa1b2404380af0bce133441081b1017e12fc8bc800f011e2084445806510aa037419a8bcd0726093a05fc00f011e222c830819b07220372057c087009e223403b8073111602040578c2b2012080a057c077010211ac4344087810e0494043806510aa222c007808f015e12fc8bc820f017e066c06e839110420c5439c857a817f3224057c07710d202041d580870336) (ReplayFast.packedGroup 6 0xb0c4c9403d82d200e4007807516d60b0c03e8d65156100e65b582c311dd002605f80a4800b003c5998992800702540028003193e0024563803784da2b3a016c00f13260d2449e4009993e000c0048021927a003c4c989ed146a0ccc6088ace8013327c001800f0142007c1bc813c8007000c002cc9f000a0e545684005872a003c64f80a1210a007a001d00f0129000601680090002008433886530c9e19bc00180370009000e00480210c4a000c35386ab00bd00de13c85be801302540018009190e10d46494009812a000c01f8c850876324a001c00100061a9c355863f0012000401086710d4e19bc33986ab0cea00dc0c3807f09e63f2c0028cf103d20fc40eb8078806f000401086710ca6193c33780368013000401086710ca6193c3378009005a00de67180050b7e09e4647402d800200f2004c55f00020084329802d00120bec0378279219e0182004c02d0002000c0108169032200246738c73175a33845fb80f505b21244047402d806e00b42928194806f000400186ab0d4e18fc01086710cde323c6498b9d03d2049c08f816b17c900b6010818d191d0026010819100b1000600480210d4e1aac04a80570322062c0008b8707e210d421d8b81007e2dfa000c0570012008401686ab00060004167827901ce0aac0c2819102d2193c32a807b17ee31cc5d68c3d02ae328c3ff8502805b09fc01040018042002402b818b032202541ca86710cde19cc000802d128a24dc1fa803700f6014c65b403780a62dfa016c0210012015c0c58001214207441bc8395000600b45b48b7316ca00dc15683b316de28f45bd402d8042002402b818b000242840e8837903220e546a8803700f6000c639805d055a28f462c40018042002402b818b030a06441ca81d7009a00b4000803900f6307201cc0210012015c0c581d7072a00e40c88185009a19bc33a823906f2229c4b582bd147a01ec02e400180062da45b982b30001013604a80210ce2193c33786730cea19544a2893705320fd45bf804d0ea6141202bc39500120084001866f0ce619d413f807f00521cdc02b82790fa21aac00182cf0ce21a9c33783f116d22dcc5bf80010afe0acc4a2405d8006328c63983b317ed01660c58b8680af0084339867503160532029c6710ce6344a01fc0210ce219cc69a40098ce21aac01080ef0932002425a8467012a194c32786a70cde324c002803f190a02ac026815b1a5a05a464385c3086a0bdc64780d703d2076408f879b17c900fe33780090ce2324c002802101de025400184310876321c64785b90a4a431a004c6710cde19cc2568095192610346428009026900f6001882e8043008402c803e8043008404a803f0882015a010c05d1636019c04a803d00ba19cc33886ab081a2c6c0338b1300c6000c5818053004218a4353863f08e612c458b87ff090e2c2c0418af480bb014c00186710ce6016402e806718e632dc20688e507ae13ec2338b550cfa3f645d68b8700ca3072033c4ed00a5017602c8095087e014c2768ce280b3016404a86710ce610340364059895a0082029c053012a00fc01086710ce612b4206809b0115014e339867100a60084256840c80a7019c029803f0042016433986710cde025425683950269016625680ad00b212247a18cb280b32fac05684f3174605c425584b3000631a404a805d0c5219c4337865500b2330465f808319360be406b81f10a922f2c2e08cb30a6e1f7c5bf818f003e176443b405980061a9c3558dc480a7025401f80210ce219cc02c8bb100e633842798053199501ce04a803f088233aa02ccceb000631dc04a86710ce610e421f8ccb197623941eb840d17f62d5c7ec846702e20162033c067007e00843388673012a3314256840d190a10cc2798c8680cf025401f8067087e324a033ccb5007e000c33886a70ce61aac5ce8c63190a23941eb840d1fb22d1433e8467181e047c032c2b307d101662328c1e80a710cc256840d197500fe01086710cde19cc256840d161e01ac0048b20807b00fc59040398ce219bc3398b49156d00de338866f0cea01645314021806e008401c8003012a0a1c029806700ca11fc01e4067887610fc58d4065961e110465b4053804200e40018671050e025401b8673081a186c24a84b501d600f63558003007900de0108039000619c43378675012a0a3401b80650a4a019c3bf80c30abe046400480530bae010a032c039000600843388287012a19cc355840d08fe00f61678009045600b40324037812a000c338867309e6062401f80730592426a016c00301022d0459b82ad1679008601c80211642308c6718057013d00865908095006e00e4001867300420a1c1f1802d04ce232c0364021804200f45908039000631ec6118bff1f9633c427982d9092202145da40219642142c01c802080cb19c43378673129e254449b8d6d1289008624c8095000619c43398c7b18460a1c377806d081a11fc010846708ca2d6a01ec55f19d500de5908065007a00e4001828d000631ec65480370a161a9c33786730d5619d41e28bff00e6077c1d98169031e06a41f881bf0d2a354a037c55f1969019601c8c22807b019401c809500ee338c04a8039000619c4339809f16062c2c58982d700c610bc587840d08e611fc2338b1715ce121c01e80df056601bc0ef8af4813f025400186710cde))) (q (ReplayFast.packedGroup 6 0x744005805b0902148c0a987bd096a465c021801f092a126407d8205006600840d1400b9f8202a4005401d8232074436481f3003a156c127401d8d9202cc08c81d1002a075c0549115193e007c00e87bd0abe05ba00ecc9f0d9202cc00f800f002a3364051830100ca024411c81210ff60202003c11903a200540eb9105000e007402c80571fa6002a02cc11903ae005425687bd00a212ac25981d10af607c428d80d68083016447940319e860c22014c03101260002011c1eb008100063598029080a000401888ed232e100c02f80f101de01ac4d183af004603c42bd406b848a045a011c0db0045017e0008029080a00c42b784b5092a1452014c02907b211cc208402980ca00b402f800107d6009401480ac80bf000400780d100ca017c06780650ff6032a02fc47f08fa017c1208e290035017e23f847d00ca0fac0128585046e115a000c6b3001e00c4256868900be19842b7800080bf12b40188689097a003c897804f08221d5400086cb06ca1dc2011c51d004501562c2802480a701540798e5d02e2367a018cb6b006600c4010804f080a02b41f580251c8600a68098053012e00a2018c03300d60192011c15b033e03041e9801f015e35dc0648ee7092a0f5c7a98be70d6612f401184fb020a00c402f805911c102be0ad80c107a6007c05780b11ae612f401184fb1c8600a46ba9115067103061e9801f02b635ec06083711de103060ad8d7b1d160f4c26f801f02ee384a00bc05d018201dc03a804f095a019405b801716bd035602980288183027434080630d71021e0318086812b10dc04a40b1886a0252057c4410129026629881bc8007152400140978aaa000a030c0151871017604b804b0066025c2ff809901a201842fa805d018243bc1d38f92814b0e7404e4097813203440308096813318a4031809d1962027a04bc08701410246012809f18260272044c6810139021e774809c80fb0cd4199808280df2fa403e406d988a0092030c5f5002a0c948a484ad096602ba012c06d00c2006c0124061811201b404c806101220c0c1db806d01320e7403740618112021c012804f00ca01841ba40878a3a0092030c239069e422420b402580da0264037839d004a021c1ba402580de01b40128003001e06bc350809900c200d4048408780da02640448b9f0122013c03282390ff6021a012c097097201b404c806f073a1a0400781af004a029419980b10d7101961ca806480870e540214049872a0122015c3950055007e1ca801e80770e5401d40a3872a028a067c395218103361ca8ddc81970e5441540c7872a1322061c3951aa502fe1ca910081770e5450840b9872a29ba05bc395130502d61ca8a52815b0e5455740ab872a23fa050c39512d5027e1ca8962813b0e544ad409b872a263a04cc39514d9025e1ca8ac081230e54572408f872a24da045c395125102261ca894e810f0e545224085872a291a041c395137102061ca8a2a80ff0e543e6407d872a245203dc395119d01e61ca88c680ef0e544844075872a229a039c395117101c61ca88e880df0e544fe406d801e0e5403688fd13fa06bc037801f20c62fa466c8ac080df0e544fe86810d923dac124803d00ce39fa036c39513fa06bc1ca806d17e2007c14b80670d1d01b61ca86810d720e4c5f8803d003d01ae2e6809480d30e544fe860313fd019e1ca800f0656018c18e806900ce019411c8071012a0fd40664069872a2544301894e80cf0e54195807100ce13242b7800f0196018a033c395065613242ff856f001e018c18e83290232048c01581fd19be40242fb806880c702440684053897e000a01bc54b000500a62a38002802b005400689b700ce0c742bd823506f61b240078037072a1034014806b0752018c0298101012e12d40078029081a0dec0358065010e02542ad80430bae1d22033c6c904990196007899b00ca007c4fa906306660b8455b406580ca0e8c531406580ca0ec44e18a3b0486174c47a4065801e266a029c05322310006000890680c700042ac40618002158202fc0010c6501760008ae880b7000479a4059800208ba02bc0010c79014e00087be809b016c1ca80db042100fe87482ad21b100f61bc8a64806f000436485fb16b23c8404e85b5221e427c81184568043174404a400587320f0a001cb6b072a00f404a8003000a2b1c01b8ad08007000c5518005158e0fcc11b80210bea0c84167808908e1009e11c8416802f0fcc04a4005959e0084002809915a1001601086c1040628d405b8dcb14bd000e001801715a2001488e8ac6800b28d40018005127a0e240134005800a28d200bc003002e2b1c1ea8020807b3f440134017802e00b62eb8094802f000c00b802c804f003c4c94017802e2b3a001c39516d600f401389ed15a200d40014027801e009c1ca9069132500f60138395001e07944c98395004e079400189ed007a165c052403d8006013c1ca8ac713da02fc10140038006009c1ca906914bd009e013839516d6007a01cc3f50129009e04a8b6b007a000c00d8b6b0586009c5638039007e04746fe893c804f00e401f811d1b8e000c5b582c3009e2b4401c8a5f040200fc08e803d001e05a40138aa303960224046893d0bf22b3c166834b051e1924393402781761dbc20285f701fe009c2b18322807f003c5b5803e807b2dac007803d007f) (q (ReplayFast.packedGroup 5 0x861ea8048803f08dc11c904300c9006e03c801b066a00fa00ec01d001e01c404d85d301010076027804880371fec010834e8027030c3e54007800e1f2a006c3790021002e2a780368003147401e800b097a0004270400b807a002c03285bb07d601b2005cbe70b76003409980130015003601e800d001616ec0008047018100362e78403025e0944005c00b001a006c26f81468037410c005c2a700160cc401e8029001a046428e87770a9e0d2c007809d18f20282005c03d0052008c00681190b76147400d8403005a309c019854311da125c4a088cb012e06d422e8025018e014c00f813f001602dc03b801d00e9002e01e854f001500b625e847b006216ba014c03d0052007c1bc803d001a00a400f852104be06d40cb402982d20042011cf6b0022050c09985bb080600f47b5911d005e12f41d380db009a131c3448c8300810076225808d1bca33e404a8de0801b00f401185bb080a102c0288357001a3dac02580290bf2095c360828f003900a602585bb080a102c011805106ae00340bf8289007a1014205800d1ed601440828403005e137c1348033004a031c2b6804300520e34316802c801b041488a87750292031400640518302245c3ba80c5001e003445e404b820a172c2dd40238b7610142058403020a1cd4011877502fe1124017822d0511008e32f8665097a031406981f503de0594011800d801a30e2021c02500ee027c0258bda807b1a1c188403b9666019200ec01d006500b605580b90ba6021200ac05d00ee013c0168065013e009405f906b1f3e0e3c2218014805b0e4c05280a1065615ea010c0790246020200ec025018e417200bc00f01410046364803d0a02004200ac19b006d004600a8c9f00220074010801f000e2fc41a5834f0c8a00ec02780690d71005664f800f002200f43648501002d004601e8015193e1b2401280110086014425780bd0736086c032802d206d0146008803d03fd004601e857b002a0084007804f095a12cc25580bd00c23d6c0f882f5050e014415a80112232026422f80d4803b327c00e4021801e327c010805c802b327c007801500b6017200ac059002a327c003806f009e37f40324059993e0054027806500b2003c05b8077004a025c5f0809e80b700f42a780070d9214046744059895a005664f8015001e0274010c007004100560078c9f0a9e0054031902480af022435d403d863a003c64f80070079012601c8064807b00840488076804301f41a5401d801e001c03a8be900e500560038be880172fa46488350800f327c0078cd9000e0dfc347803d0726012434080670d71001e08c81d7002a007407586dd000e) (ReplayFast.packedGroup 4 0x16d6000400180110d1e0bf40338631000a00340014005800a290c001400580060214007800701a1000e0018009000a03dc066810c800b0024002800f00510016001800900260014012800b0c06048c1a7801507320e7c03f8bf91ea2046c19b838b0c9201142f483cd0986006438f874516da191450f8c530d6d005635c864517f1002e012807900560e6438183270c821af40cd84430015004e040800f014e002403885d301350026263801304860022009c0090006021405d80350105002600b80058006003c0434003803a003c001809b0012023c00280808013000c007809b009e01940098026800700740078003013e0e6400484ad016d002600a854f00ad000e00e8009002618a41cc80210b4a1c0c0cd80030246006c00f400389b2398c25b864320f2000a010c04f00ca18a40df87cb0ff6048411c801f866a3684874870321b203940ed82d3061613d41044009803a013c0328009010500760278065001e028405d8013098e1f0c1478055009e019411b823907a2022a009c00f003a028405d8013003a007c04580a70042008c05a401f803a003c05083eb0176007c3fd40298142029c03d8e7901750076007801d0102026c002808f0102013c01d401d803a00e488e806480470fac1fb870f00c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41375 : (runProg 6 (evenMask 217) (s41375,get4 s41375 0) p41375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h93 h94 h100 h104 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4715 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,(R (R Z5509 u93 93) u100 100),Z770,Z770⟩,⟨Z1744,(R (R Z6344 u80 80) u116 116),Z1744,Z1744⟩,⟨Z2826,(R Z7078 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4891,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5670 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1966 104),(R Z6534 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7442 u80 80) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5196 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1196,Z5984,Z1196,Z1196⟩,⟨(R u107 Z2237 107),(R Z6733 u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3388,(R Z7796 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z575,(R Z5369 u117 117),Z575,Z575⟩,⟨(R Z1443 u91 91),Z6142,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6849,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R (R Z5538 u93 93) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1789 u43 43),Z6392,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2874 u117 117),Z7155,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z295 u69 69),Z4947,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5715,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u71 Z2021 71),Z6580,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z456,(R Z5233 u93 93),Z456,Z456⟩,⟨(R u84 Z1221 84),(R Z6022 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2272 107),Z6757,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3469⟩,⟨⟨Z606,(R Z5412 u117 117),Z606,Z606⟩,⟨(R u63 Z1566 63),Z6200,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2623,(R Z6881 u116 116),Z2623,Z2623⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4811 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R Z5579 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,⟨(R u57 Z2939 57),Z7229,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4971 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5784 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u112 Z3302 112) 126),(R Z7594 u28 28),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨Z483,(R Z5299 u117 117),Z483,Z483⟩,⟨(R u121 Z1271 121),Z6058,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6792 u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3521⟩,⟨⟨Z653,(R Z5435 u91 91),Z653,Z653⟩,⟨(R Z1654 u94 94),Z6244,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2662 u116 116),Z6900,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4847 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R Z5639 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6492,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7298 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5013,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5864 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u110 110),Z6690,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3351,(R Z7740 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5336 u93 93) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1352,Z6104,Z1352,Z1352⟩,⟨(R u112 (R u104 Z2488 104) 112),Z6822,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R Z5467 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z6304 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2690 u20 20),Z7016,(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4739 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z780 u48 48),(R Z5515 u93 93),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1757,Z6356,Z1757,Z1757⟩,⟨(R u63 Z2830 63),(R Z7097 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z247,(R Z4898 u117 117),Z247,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5685 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z6544 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7450 u28 28) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5992 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2241 107),Z6741,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3415,(R Z7813 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z582,Z5377,Z582,Z582⟩,⟨Z1464,Z6160,Z1464,Z1464⟩,⟨Z2596,Z6859,Z2596,Z2596⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z5548 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z6404,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2878,(R Z7170 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4952 u91 91) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5743 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u104 Z2059 104),(R Z6594 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z3201 126),Z7531,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z462,Z5245,Z462,Z462⟩,⟨(R u84 Z1225 84),Z6030,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u112 Z2280 112),Z6763,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3473⟩,⟨⟨Z620,(R (R (R Z5419 u91 91) u93 93) u100 100),Z620,Z620⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),Z6208,(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2631,Z6887,Z2631,Z2631⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4822 u93 93) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R Z5588 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z6448,Z1876,Z1876⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4979 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z5828 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6640,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7639,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z487,Z5304,Z487,Z487⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6070,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2344 u110 110),Z6800,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3546⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5441 u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,⟨Z2667,(R Z6937 u80 80),Z2667,Z2667⟩,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4857,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z5645,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,Z6502,Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7349,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z5019,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),Z6700,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3357,(R Z7751 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z546,Z5349,Z546,Z546⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨(R u57 Z2509 57),Z6833,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5483 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z6316 u80 80),Z1706,Z1706⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7038 u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4507 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4746,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z784 u48 48),(R Z5519 u93 93),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R Z1761 u100 100),(R Z6364 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2839 63),(R Z7133 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z269,(R Z4925 u100 100),Z269,Z269⟩,⟨Z1025,(R Z5696 u100 100),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R Z6560 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7461 u80 80),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5218 u91 91) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1208 u20 20),Z6000,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2258,(R Z6746 u116 116),Z2258,Z2258⟩,⟨Z3425,(R Z7828 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z592,(R Z5393 u117 117),Z592,Z592⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6172,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2610 u116 116),Z6865,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4797,Z35,Z35⟩,⟨(R u65 Z854 65),(R (R Z5562 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,Z6416,Z1821,Z1821⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7192 u28 28) u80 80),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4960 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨(R u104 Z2072 104),Z6604,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z3229 63),(R Z7568 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z472,(R Z5256 u100 100),Z472,Z472⟩,⟨Z1235,Z6040,Z1235,Z1235⟩,⟨Z2295,(R Z6769 u28 28),Z2295,Z2295⟩,Z3498⟩,⟨⟨Z629,(R (R Z5425 u91 91) u93 93),Z629,Z629⟩,⟨Z1606,Z6222,Z1606,Z1606⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,(R (R Z4321 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z5596 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z6460,Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z7269,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4992 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,Z5835,Z1129,Z1129⟩,⟨Z2140,(R Z6648 u116 116),Z2140,Z2140⟩,⟨Z3320,Z7652,Z3320,Z3320⟩⟩,⟨⟨Z491,Z5310,Z491,Z491⟩,⟨Z1317,Z6078,Z1317,Z1317⟩,⟨(R u63 Z2415 63),Z6806,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3609⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5448 u91 91) u100 100),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1674 1),Z6268,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2672,Z6978,Z2672,Z2672⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4864 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R Z5653 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6512,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7375 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5042,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1169 71),Z5964,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2223 107),(R Z6710 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3375,(R (R Z7764 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z551,(R Z5355 u100 100),Z551,Z551⟩,⟨(R u84 Z1431 84),Z6124,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),(R Z6840 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩,⟨⟨(R u71 Z745 71),(R (R Z5495 u91 91) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1723,(R Z6324 u80 80),Z1723,Z1723⟩,⟨(R u126 Z2809 126),(R Z7051 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z5527 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6376,Z1765,Z1765⟩,⟨Z2857,Z7145,Z2857,Z2857⟩⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨Z1044,(R (R Z5702 u100 100) u117 117),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6568 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3119 u116 116),(R (R Z7472 u80 80) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z440,(R (R Z5223 u93 93) u100 100),Z440,Z440⟩,⟨(R u84 Z1213 84),Z6008,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2267 u43 43) u48 48),Z6752,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3441⟩,⟨⟨(R Z598 u80 80),Z5405,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R u63 Z1557 63),Z6188,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2617,Z6870,Z2617,Z2617⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4803 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z882,(R Z5574 u93 93),Z882,Z882⟩,⟨Z1828,Z6424,Z1828,Z1828⟩,⟨(R u104 Z2914 104),(R (R Z7200 u80 80) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4964 u91 91),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1105,(R Z5779 u117 117),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6616,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7589 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z479,Z5287,Z479,Z479⟩,⟨(R u57 Z1245 57),Z6048,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,(R Z6785 u80 80),Z2313,Z2313⟩,Z3505⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z5429 u91 91) u93 93),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6232,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4843 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,Z5614,Z915,Z915⟩,⟨Z1897,Z6478,Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z7281 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R (R Z4998 u100 100) u117 117),Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5857 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6664,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3324,(R Z7735 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z515 u43 43),(R Z5324 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1337 u94 94),Z6092,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2431 112),Z6811,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3635⟩,⟨⟨Z705,(R (R Z5452 u91 91) u100 100),Z705,Z705⟩,⟨(R u65 Z1692 65),(R Z6288 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R Z7007 u116 116),Z2680,Z2680⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4880,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5666 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1956,Z6524,Z1956,Z1956⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7404 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z396 1),Z5048,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),Z5974,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2232 107),Z6725,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3382,(R Z7774 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z559,(R Z5360 u100 100),Z559,Z559⟩,⟨(R u84 Z1437 84),(R Z6132 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2560,(R Z6845 u28 28),Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u71 Z751 71),(R Z5500 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1730,(R Z6336 u80 80),Z1730,Z1730⟩,⟨(R u126 Z2816 126),(R Z7073 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4723,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,(R Z5510 u93 93),Z772,Z772⟩,⟨Z1746,(R Z6348 u80 80),Z1746,Z1746⟩,⟨(R u63 Z2827 63),(R Z7079 u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4892,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5681 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u110 110),(R Z6536 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3033 57),(R (R Z7444 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z405 1),Z5202,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,Z5986,Z1197,Z1197⟩,⟨(R u107 Z2238 107),(R Z6738 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩,⟨⟨Z576,Z5371,Z576,Z576⟩,⟨Z1458,Z6144,Z1458,Z1458⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6852,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4787 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5540 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),(R Z6394 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7156 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4948 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5730,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),Z6586,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),Z7508,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,(R Z5235 u100 100),Z459,Z459⟩,⟨Z1222,(R Z6024 u116 116),Z1222,Z1222⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6758,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3470⟩,⟨⟨Z609,(R Z5413 u117 117),Z609,Z609⟩,⟨Z1574,Z6202,Z1574,Z1574⟩,⟨Z2626,Z6884,Z2626,Z2626⟩,Z4069⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4813 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R (R Z5581 u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R Z6442 u116 116),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7241,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4975 u93 93) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,Z5786,Z1118,Z1118⟩,⟨(R u121 Z2119 121),Z6628,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z484,Z5300,Z484,Z484⟩,⟨(R (R Z1282 u91 91) u93 93),Z6060,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2334,Z6793,Z2334,Z2334⟩,Z3522⟩,⟨⟨Z654,(R Z5437 u91 91),Z654,Z654⟩,⟨(R (R Z1655 u80 80) u94 94),Z6248,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2663 u116 116),(R Z6915 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4853,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u20 20),Z5641,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6494 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),(R Z7300 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z5015,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5866,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),(R Z6694 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3352,(R Z7741 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z523 107),(R Z5338 u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1353,Z6108,Z1353,Z1353⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6825,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),(R Z5468 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z6308 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z7020 u116 116),Z2731,Z2731⟩,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z781 u48 48),(R Z5516 u93 93),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨Z1758,Z6358,Z1758,Z1758⟩,⟨(R u63 Z2833 63),Z7112,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z259,(R Z4899 u117 117),Z259,Z259⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5693 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),(R Z6546 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z5209 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5994,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,⟨Z3420,(R Z7815 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z586,(R Z5378 u117 117),Z586,Z586⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6162 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2605,Z6860,Z2605,Z2605⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5549 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6408,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2885,(R Z7178 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z303 7),(R Z4953 u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1076,Z5744,Z1076,Z1076⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6596 u116 116),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u126 Z3204 126),Z7538,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z467,(R Z5248 u100 100),Z467,Z467⟩,⟨(R u84 Z1226 84),Z6032,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u112 Z2281 112),Z6765,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3488⟩,⟨⟨Z621,(R (R Z5420 u91 91) u93 93),Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),Z6212,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4823 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z5592 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,Z6450,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4983,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),Z5829,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2126 121),Z6642,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7643 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z488,Z5305,Z488,Z488⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6072,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2345 u110 110),Z6802,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3547⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5443 u91 91) u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z6262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z6939 u80 80),Z2668,Z2668⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4860,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R Z5647 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6504,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2963 121),(R Z7351 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5031,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),Z5958,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2217 107),(R Z6702 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3359,(R (R Z7752 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z547,Z5350,Z547,Z547⟩,⟨(R (R Z1363 u28 28) u155 155),Z6116,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2512 57),Z6835,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R (R Z5484 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z6318 u80 80),Z1712,Z1712⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7043 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4748,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R (R Z5522 u93 93) u100 100),Z811,Z811⟩,⟨(R Z1762 u100 100),Z6368,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2842 63),(R (R Z7135 u28 28) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z270,Z4929,Z270,Z270⟩,⟨Z1027,(R (R Z5698 u100 100) u117 117),Z1027,Z1027⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z6562 u28 28) u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7465 u80 80),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5219 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z6002,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2262,Z6748,Z2262,Z2262⟩,⟨Z3427,(R Z7830 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z594 u80 80),Z5395,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1553,(R Z6176 u80 80),Z1553,Z1553⟩,⟨Z2611,Z6866,Z2611,Z2611⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4799 u91 91) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5563 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z6418,Z1822,Z1822⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7194 u80 80),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4961 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z5774,Z1088,Z1088⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6606,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u63 Z3230 63),(R Z7578 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z473,Z5272,Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z6042 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2306,Z6772,Z2306,Z2306⟩,Z3500⟩,⟨⟨Z632,(R (R Z5426 u91 91) u93 93),Z632,Z632⟩,⟨Z1614,Z6224,Z1614,Z1614⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5606,Z908,Z908⟩,⟨Z1893,Z6464,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z7270 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4994 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5853 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6650,Z2151,Z2151⟩,⟨Z3321,Z7659,Z3321,Z3321⟩⟩,⟨⟨Z492,(R (R Z5315 u91 91) u100 100),Z492,Z492⟩,⟨Z1322,Z6080,Z1322,Z1322⟩,⟨(R (R Z2423 u43 43) u48 48),Z6807,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3610⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5449 u91 91) u100 100),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1677 1),Z6272,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2674,Z6988,Z2674,Z2674⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z163,Z4865,Z163,Z163⟩,⟨(R u84 Z999 84),(R Z5658 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1951 104),Z6518,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7379,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z5044,Z387,Z387⟩,⟨(R u71 Z1171 71),Z5968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2224 107),(R Z6712 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3376,(R (R Z7768 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z553,(R Z5357 u100 100),Z553,Z553⟩,⟨Z1432,Z6126,Z1432,Z1432⟩,⟨(R u121 Z2542 121),(R Z6841 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩,⟨⟨(R u71 Z746 71),(R Z5496 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,(R Z6326 u80 80),Z1724,Z1724⟩,⟨(R u126 Z2812 126),(R Z7053 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R (R Z5529 u93 93) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,Z6380,Z1771,Z1771⟩,⟨Z2858,(R Z7150 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z291,(R Z4940 u100 100),Z291,Z291⟩,⟨Z1046,(R (R Z5703 u100 100) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6570,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,(R (R Z7477 u80 80) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z446,(R Z5227 u93 93),Z446,Z446⟩,⟨(R u84 Z1215 84),Z6014,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2268 u48 48),Z6753,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3443⟩,⟨⟨Z599,Z5406,Z599,Z599⟩,⟨Z1558,Z6192,Z1558,Z1558⟩,⟨Z2619,(R Z6872 u116 116),Z2619,Z2619⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4807 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R Z5575 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1832,Z6428,Z1832,Z1832⟩,⟨(R u104 Z2920 104),(R Z7201 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4966 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5780,Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z6618,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7590 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z480,(R Z5288 u117 117),Z480,Z480⟩,⟨(R u57 Z1248 57),Z6052,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6786 u80 80),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5431 u91 91) u100 100),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1637,(R Z6234 u80 80),Z1637,Z1637⟩,⟨Z2659,Z6897,Z2659,Z2659⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4844 u100 100),Z88,Z88⟩,⟨Z917,Z5615,Z917,Z917⟩,⟨Z1902,Z6480,Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7288 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4999 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5858 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6666 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3325,(R Z7737 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z516 u43 43),(R Z5325 u91 91),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1338,(R Z6094 u116 116),Z1338,Z1338⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z6816 u116 116),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R Z5458 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z6292,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2683,Z7008,Z2683,Z2683⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4881,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1007 84),(R Z5667 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,(R Z6526 u116 116),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R (R Z7413 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,Z5976,Z1177,Z1177⟩,⟨(R u107 Z2233 107),Z6727,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3384,(R Z7780 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z561,(R Z5361 u100 100),Z561,Z561⟩,⟨(R u84 Z1438 84),Z6134,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2563,(R (R Z6846 u28 28) u116 116),Z2563,Z2563⟩,Z3756⟩,⟨⟨(R Z754 u80 80),(R Z5501 u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1734,(R Z6338 u80 80),Z1734,Z1734⟩,⟨(R u126 Z2818 126),(R Z7074 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,(R Z5511 u93 93),Z775,Z775⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨Z2828,(R (R Z7080 u80 80) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5682 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R Z6538 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R (R Z7446 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5203,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z5988,Z1198,Z1198⟩,⟨(R u107 Z2239 107),Z6739,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3412,Z7800,Z3412,Z3412⟩⟩,⟨⟨Z580,Z5374,Z580,Z580⟩,⟨Z1459,Z6148,Z1459,Z1459⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6854 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z5545 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z6396 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2876 u127 127),Z7159,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z297 u69 69),Z4949,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5738,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6588,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z7518,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z460,Z5239,Z460,Z460⟩,⟨Z1223,Z6026,Z1223,Z1223⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6760,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3471⟩,⟨⟨Z615,Z5415,Z615,Z615⟩,⟨(R (R Z1600 u91 91) u93 93),Z6204,(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2629,Z6885,Z2629,Z2629⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4814 u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R (R Z5582 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1873,(R Z6444 u116 116),Z1873,Z1873⟩,⟨(R u57 Z2941 57),Z7244,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4976 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z5825,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6632,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7596 u28 28),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨Z485,Z5301,Z485,Z485⟩,⟨Z1288,(R Z6062 u28 28),Z1288,Z1288⟩,⟨Z2336,Z6794,Z2336,Z2336⟩,Z3524⟩,⟨⟨Z657,(R Z5438 u91 91),Z657,Z657⟩,⟨(R (R Z1656 u80 80) u94 94),Z6252,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2664 u116 116),Z6923,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u20 20),(R Z5643 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6496 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2960 121),(R Z7303 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z5016,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5869 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,(R Z6696 u116 116),Z2186,Z2186⟩,⟨Z3353,(R (R Z7746 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z526 107),(R Z5340 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1358,(R Z6110 u80 80),Z1358,Z1358⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R Z6827 u116 116),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R Z5470 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z6310 u28 28) u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,Z7023,Z2735,Z2735⟩,(R Z4505 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4743,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z782 u48 48),(R (R Z5517 u93 93) u117 117),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1759 u100 100),Z6360,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2836 63),Z7122,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z267,Z4901,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5694 u100 100) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6548 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3079,(R Z7453 u80 80),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5210 u91 91) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,Z5996,Z1206,Z1206⟩,⟨Z2256,Z6744,Z2256,Z2256⟩,⟨Z3422,(R Z7817 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z587,Z5379,Z587,Z587⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6164 u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2607 u116 116),(R Z6861 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4795 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z5560 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R Z6410 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7184,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4954 u91 91) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5748 u117 117),Z1077,Z1077⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6600,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7549,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z469,(R Z5253 u100 100),Z469,Z469⟩,⟨(R u84 Z1227 84),Z6036,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2284,Z6767,Z2284,Z2284⟩,Z3489⟩,⟨⟨Z623,(R (R Z5421 u91 91) u93 93),Z623,Z623⟩,⟨(R (R Z1604 u91 91) u127 127),Z6218,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2633,Z6889,Z2633,Z2633⟩,(R (R Z4313 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4824 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z5593 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1883,Z6452,Z1883,Z1883⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7263 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4987 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R Z5832 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2128 121),Z6644,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R (R Z7650 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z489,(R Z5307 u117 117),Z489,Z489⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6074,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2346 u110 110),(R Z6804 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3548⟩,⟨⟨Z683,(R (R Z5444 u91 91) u100 100),Z683,Z683⟩,⟨(R u1 Z1666 1),Z6264,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,Z6955,Z2669,Z2669⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨Z141,Z4862,Z141,Z141⟩,⟨(R Z969 u91 91),(R Z5648 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6506,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2964 121),(R Z7353 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5032 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5960,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2220 107),(R Z6704 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3372,(R Z7753 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z548,(R Z5352 u100 100),Z548,Z548⟩,⟨(R (R Z1364 u28 28) u155 155),Z6120,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2518 57),(R Z6837 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3666⟩,⟨⟨(R u7 Z725 7),(R Z5486 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1713,(R Z6320 u80 80),Z1713,Z1713⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7047,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z5524 u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z6372,Z1763,Z1763⟩,⟨(R u63 Z2843 63),Z7137,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z272,Z4932,Z272,Z272⟩,⟨Z1032,(R Z5699 u100 100),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z6564 u28 28) u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7466 u80 80) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5220 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z6004,Z1210,Z1210⟩,⟨(R (R Z2264 u43 43) u48 48),(R Z6749 u80 80),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3428,(R Z7849 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z595 u80 80),Z5403,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1554,Z6180,Z1554,Z1554⟩,⟨(R Z2612 u116 116),(R Z6867 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4800 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z5564 u93 93),Z859,Z859⟩,⟨Z1826,Z6420,Z1826,Z1826⟩,⟨(R u104 Z2907 104),(R Z7195 u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4962 u91 91) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5776,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6608,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u63 Z3231 63),Z7587,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z476,Z5274,Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z6044 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,Z6775,Z2308,Z2308⟩,Z3501⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R (R Z5427 u91 91) u93 93) u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6226 u116 116),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2656,Z6893,Z2656,Z2656⟩,(R (R Z4323 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5611,Z909,Z909⟩,⟨Z1894,Z6468,Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z7275,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4996 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5854,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6652,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3322,(R Z7733 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z5322 u91 91),Z493,Z493⟩,⟨Z1328,Z6086,Z1328,Z1328⟩,⟨(R u112 (R u107 Z2428 107) 112),(R Z6808 u28 28),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,Z3613⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1678 1),Z6280,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2677,(R Z6990 u116 116),Z2677,Z2677⟩,Z4457⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4866,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5660 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1953 104),Z6520,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7381 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5970 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),Z6713,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3378,Z7769,Z3378,Z3378⟩⟩,⟨⟨Z555,(R Z5358 u100 100),Z555,Z555⟩,⟨(R u84 Z1434 84),Z6128,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2547 121),(R Z6842 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩,⟨⟨(R u71 Z748 71),(R Z5497 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,(R Z6328 u80 80),Z1726,Z1726⟩,⟨(R u126 Z2813 126),Z7059,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4779,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R (R Z5530 u93 93) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u43 43),Z6386,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7152,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4944,Z293,Z293⟩,⟨Z1047,(R Z5705 u100 100),Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z6572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),(R (R Z7484 u80 80) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z452,(R Z5230 u93 93),Z452,Z452⟩,⟨(R u84 Z1219 84),Z6016,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6754 u28 28),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3445⟩,⟨⟨Z603,Z5409,Z603,Z603⟩,⟨(R u63 Z1560 63),(R Z6194 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2620,(R Z6879 u116 116),Z2620,Z2620⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4808 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R (R Z5577 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z6434,Z1833,Z1833⟩,⟨(R u104 Z2924 104),Z7211,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4967 u93 93) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,Z5781,Z1109,Z1109⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6620,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7591 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z481,Z5290,Z481,Z481⟩,⟨(R u57 Z1254 57),Z6054,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6789 u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3517⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5432 u91 91),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1650,(R Z6236 u80 80),Z1650,Z1650⟩,⟨(R Z2660 u116 116),Z6898,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4845 u100 100) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,Z5629,Z932,Z932⟩,⟨(R Z1919 u69 69),Z6484,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2956 121),Z7289,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5000 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5860,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,(R Z6668 u116 116),Z2171,Z2171⟩,⟨Z3326,(R Z7738 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5328 u93 93) u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1339 u94 94),(R Z6096 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 (R u107 Z2434 107) 112),Z6818,(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,Z3642⟩,⟨⟨(R u7 Z710 7),(R Z5461 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z6296 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2688 u20 20),Z7009,(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4889,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),(R (R Z5668 u100 100) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1962 104),(R Z6528 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3022 57),(R Z7416 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z5052 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,Z5978,Z1182,Z1182⟩,⟨(R u107 Z2235 107),Z6731,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3385,(R Z7785 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z564,Z5367,Z564,Z564⟩,⟨Z1439,Z6136,Z1439,Z1439⟩,⟨Z2564,(R Z6847 u28 28),Z2564,Z2564⟩,Z3793⟩,⟨⟨Z761,(R (R Z5504 u91 91) u117 117),Z761,Z761⟩,⟨Z1736,(R Z6340 u80 80),Z1736,Z1736⟩,⟨(R Z2821 u117 117),(R Z7075 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4737 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z779,(R Z5513 u93 93),Z779,Z779⟩,⟨Z1756,Z6354,Z1756,Z1756⟩,⟨Z2829,Z7089,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4896,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5684 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6542 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7449 u28 28) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5204 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z5990 u28 28),Z1202,Z1202⟩,⟨(R u107 Z2240 107),Z6740,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3413,(R Z7801 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z581,Z5376,Z581,Z581⟩,⟨Z1461,Z6154,Z1461,Z1461⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6856,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4791,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z5546 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),Z6400,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7168 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),Z4950,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5741,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6592,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u126 Z3200 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z461,(R Z5243 u117 117),Z461,Z461⟩,⟨Z1224,Z6028,Z1224,Z1224⟩,⟨(R u107 Z2278 107),(R Z6762 u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3472⟩,⟨⟨Z618,(R (R Z5418 u91 91) u93 93),Z618,Z618⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z6206,(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2630,(R Z6886 u80 80),Z2630,Z2630⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4818 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R Z5584 u93 93),Z897,Z897⟩,⟨Z1874,Z6446,Z1874,Z1874⟩,⟨(R u57 Z2945 57),(R Z7248 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4977 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),Z5826,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6638,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3305 126),Z7597,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z486,(R Z5303 u117 117),Z486,Z486⟩,⟨Z1296,Z6068,Z1296,Z1296⟩,⟨(R Z2342 u110 110),Z6799,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3545⟩,⟨⟨Z663,(R (R Z5439 u91 91) u117 117),Z663,Z663⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6256 u28 28),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2665,Z6925,Z2665,Z2665⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4856,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z5644,Z943,Z943⟩,⟨Z1924,Z6500,Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R Z7322 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z5018,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5954,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),Z6698,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3355,(R Z7750 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u91 91),(R Z5348 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1359,(R Z6112 u80 80),Z1359,Z1359⟩,⟨Z2507,Z6832,Z2507,Z2507⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5471 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z6312 u28 28) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z7025 u116 116),Z2738,Z2738⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4745,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z783 u48 48),(R Z5518 u93 93),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1760 u100 100),(R Z6362 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2837,(R Z7128 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z268,(R Z4923 u93 93),Z268,Z268⟩,⟨Z1023,(R Z5695 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z6554 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7459 u80 80) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5216 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),Z5998,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2257,Z6745,Z2257,Z2257⟩,⟨Z3424,Z7827,Z3424,Z3424⟩⟩,⟨⟨Z588,Z5380,Z588,Z588⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6168,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),Z6863,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4796,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),(R Z5561 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z6412 u28 28),Z1820,Z1820⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7186 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4958 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z5750,Z1079,Z1079⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6602,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u63 Z3228 63),(R Z7550 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z470,(R Z5255 u100 100),Z470,Z470⟩,⟨Z1232,Z6038,Z1232,Z1232⟩,⟨(R u112 Z2287 112),Z6768,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3491⟩,⟨⟨Z625,(R (R Z5423 u91 91) u93 93),Z625,Z625⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6220,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4826 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z5595 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,(R Z6456 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z7265,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4989,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z5833 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z6646 u116 116),Z2136,Z2136⟩,⟨Z3319,(R Z7651 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z490,(R Z5308 u117 117),Z490,Z490⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6076,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z6805,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5446 u91 91) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),Z6266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z6961 u28 28),Z2671,Z2671⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z159,Z4863,Z159,Z159⟩,⟨(R u84 Z997 84),Z5650,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6508,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7370,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5034,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1167 71),Z5962,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2222 107),Z6708,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3373,(R (R Z7757 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z550,(R Z5353 u100 100),Z550,Z550⟩,⟨(R (R Z1365 u28 28) u155 155),Z6122,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2535 121),(R Z6839 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨(R u71 Z742 71),(R Z5494 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,(R Z6322 u80 80),Z1717,Z1717⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7049,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4772 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z5526 u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),Z6374,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2848,(R Z7143 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z287,Z4934,Z287,Z287⟩,⟨Z1038,(R Z5700 u100 100),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6566 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3118 u116 116),(R Z7470 u80 80),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z436,(R Z5222 u93 93),Z436,Z436⟩,⟨Z1212,Z6006,Z1212,Z1212⟩,⟨(R (R Z2265 u43 43) u48 48),Z6750,(R (R Z2265 u43 43) u48 48),(R (R Z2265 u43 43) u48 48)⟩,Z3430⟩,⟨⟨(R Z597 u80 80),(R Z5404 u117 117),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1555,Z6184,Z1555,Z1555⟩,⟨Z2613,Z6868,Z2613,Z2613⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4801 u91 91) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z5573 u93 93) u117 117),Z864,Z864⟩,⟨Z1827,Z6422,Z1827,Z1827⟩,⟨Z2913,(R Z7198 u80 80),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z312 7),(R Z4963 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,Z5777,Z1103,Z1103⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7588 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z478,Z5275,Z478,Z478⟩,⟨(R u57 Z1244 57),Z6046,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2310,(R (R Z6783 u28 28) u80 80),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R Z647 u69 69),(R (R Z5428 u91 91) u93 93),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6228 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6894,Z2657,Z2657⟩,(R Z4351 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4839 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,Z5612,Z910,Z910⟩,⟨Z1895,Z6472,Z1895,Z1895⟩,⟨(R u121 Z2953 121),(R Z7276 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4997 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1137 7),Z5855,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6660,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3323,(R Z7734 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z514,(R (R Z5323 u91 91) u117 117),Z514,Z514⟩,⟨(R Z1336 u94 94),Z6090,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u112 Z2429 112),Z6810,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3633⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5451 u91 91) u100 100),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,Z7001,Z2678,Z2678⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4877,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5661 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1954 104),Z6522,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7387,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),(R Z5047 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5972 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2230 107),Z6724,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3380,Z7772,Z3380,Z3380⟩⟩,⟨⟨Z557,(R (R Z5359 u100 100) u117 117),Z557,Z557⟩,⟨(R u84 Z1435 84),(R Z6130 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),(R Z6844 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨(R u71 Z749 71),(R (R Z5499 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,(R Z6334 u80 80),Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R (R Z7072 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4781,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z5534 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z6390,Z1788,Z1788⟩,⟨(R (R Z2873 u117 117) u127 127),Z7154,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z294 u69 69),Z4946,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1049,Z5714,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6576,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3123 u116 116),(R Z7485 u80 80),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z453,(R (R Z5231 u93 93) u117 117),Z453,Z453⟩,⟨(R u84 Z1220 84),Z6020,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2271 107),Z6756,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3446⟩,⟨⟨Z605,Z5410,Z605,Z605⟩,⟨(R u63 Z1562 63),(R Z6196 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2622,Z6880,Z2622,Z2622⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4810 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u20 20),(R Z5578 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1834,Z6436,Z1834,Z1834⟩,⟨(R Z2926 u116 116),(R Z7217 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4968 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,(R Z5783 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2115 121),(R Z6622 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3301 126),(R Z7593 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z482,Z5298,Z482,Z482⟩,⟨(R u121 Z1270 121),Z6056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6791 u80 80) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3519⟩,⟨⟨Z652,(R Z5433 u91 91),Z652,Z652⟩,⟨(R (R Z1653 u80 80) u94 94),Z6240,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2661 u116 116),(R Z6899 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4846 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z5630,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6488 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),(R Z7290 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5010,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5863 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6672,Z2177,Z2177⟩,⟨Z3328,(R (R Z7739 u28 28) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z518 u43 43),(R Z5330 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1340 u94 94),Z6100,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6820,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3644⟩,⟨⟨(R u7 Z713 7),(R Z5462 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z6300 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u20 20),(R Z7014 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4890 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1010 84),(R Z5669 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1963 104),Z6532,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7437 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),Z5054,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1184,Z5980,Z1184,Z1184⟩,⟨(R u107 Z2236 107),Z6732,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3386,(R Z7792 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z574,Z5368,Z574,Z574⟩,⟨(R u84 Z1440 84),Z6138,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2576,Z6848,Z2576,Z2576⟩,Z3795⟩,⟨⟨Z764,(R Z5506 u91 91),Z764,Z764⟩,⟨Z1743,(R (R Z6342 u80 80) u116 116),Z1743,Z1743⟩,⟨Z2825,(R Z7076 u80 80),Z2825,Z2825⟩,(R Z4709 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41375 ok41375)
