import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154631229498) (lf 1044949472155140108) (lf 57349)) (node (lf 2886000675) (lf 7084360466799689891884) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104516) (lf 8265096213702441074752) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905775456473) (lf 1103503965234642976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 106507) (lf 1138788) (lf 1044953870872805398) (lf 106507)) (node (lf 1044928033423917192) (lf 11543543852) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1744981) (lf 1117009263874310228) (lf 1744981) (lf 1744981)) (node (lf 3178789) (lf 1103500669115629636) (lf 3178789) (lf 3178789))) (node (node (lf 10403094675) (lf 1116978477548388380) (lf 8781587017975575740452) (lf 10403094675)) (node (lf 99517816152213) (lf 8486511179185817124916) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025179345) (lf 136354877866086) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359067) (lf 5903633718300100444168) (lf 3359067) (lf 3359067))) (node (node (lf 86871821664394) (lf 98967321215016) (lf 1071984269562069086) (lf 86871821664394)) (node (lf 15235326147) (lf 123157516943456) (lf 15235326147) (lf 15235326147)) (node (lf 16108085478) (lf 1130488178797658132) (lf 16108085478) (lf 16108085478)) (node (lf 92368037134376) (lf 8781541966586139164680) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 1204359) (lf 1035933476472012864) (lf 7305631310497920057364) (lf 1204359)) (node (lf 55528894341157) (lf 100067101720620) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 1008911876761583680) (lf 1695823) (lf 1695823)) (node (lf 3219847) (lf 1103500666968145956) (lf 3219847) (lf 3219847))) (node (node (lf 112710479093893) (lf 756690505076899868) (lf 8191210137324945391642) (lf 112710479093893)) (node (lf 94569476931722) (lf 100067638591540) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775720983) (lf 123152013983830) (lf 52232775720983) (lf 52232775720983)) (node (lf 3457325) (lf 1130525565549002822) (lf 3457325) (lf 3457325))) (node (node (lf 12147990677) (lf 8855392004271011168284) (lf 8781623047872106397734) (lf 12147990677)) (node (lf 4362510377) (lf 105565330604090) (lf 4362510377) (lf 4362510377)) (node (lf 1603345245797105700) (lf 1103472077786349576) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3539301) (lf 8191047997842755108872) (lf 3539301) (lf 3539301))) (node (node (lf 87971467526284) (lf 1116985074618155048) (lf 87971467526284) (lf 87971467526284)) (node (lf 112163408068740) (lf 16644489336) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175145169) (lf 1130488178931875862) (lf 16175145169) (lf 16175145169)) (node (lf 94567060422700) (lf 6051198665889813790732) (lf 94567060422700) (lf 94567060422700)))) (node (node (node (lf 2483134469) (lf 1117009265149542484) (lf 8191327227616722354196) (lf 2483134469)) (node (lf 810742502000967812) (lf 864785692495446060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14966972619) (lf 9150539935839179931724) (lf 14966972619) (lf 14966972619)) (node (lf 3178765) (lf 1130525563401519142) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 774704904928591900) (lf 6272640670563140157472) (lf 1187975)) (node (lf 7449468971) (lf 864790090541957172) (lf 7449468971) (lf 7449468971)) (node (lf 8120901719) (lf 123152416637018) (lf 8120901719) (lf 8120901719)) (node (lf 3309887) (lf 138004280246352) (lf 3309887) (lf 3309887))) (node (node (lf 12282224791) (lf 1035913683048103964) (lf 7674737355146901635140) (lf 12282224791)) (node (lf 4094124085) (lf 1035933479626129472) (lf 4094124085) (lf 4094124085)) (node (lf 9076870068535266394310) (lf 1130522262853320712) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506547) (lf 8191093033839028895752) (lf 3506547) (lf 3506547))) (node (node (lf 10671579287) (lf 954855485751328808) (lf 10671579287) (lf 10671579287)) (node (lf 5973352519) (lf 1080980466318344250) (lf 5973352519) (lf 5973352519)) (node (lf 2007267) (lf 138004279771158) (lf 2007267) (lf 2007267)) (node (lf 98965375336500) (lf 5903651734897633214476) (lf 98965375336500) (lf 98965375336500)))) (node (node (node (lf 73735) (lf 131950724382810) (lf 7969741119849947774998) (lf 73735)) (node (lf 1035927981061849222) (lf 9150539918246993887276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353743) (lf 136353133035596) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211543) (lf 138004279935018) (lf 3211543) (lf 3211543))) (node (node (lf 9731940489) (lf 864791194482769948) (lf 1044926384021225508) (lf 9731940489)) (node (lf 131952939434128) (lf 8265096207105371308084) (lf 131952939434128) (lf 131952939434128)) (node (lf 52232909938767) (lf 126458870415456) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342667) (lf 5534653800828964536328) (lf 3342667) (lf 3342667))) (node (node (lf 118757323341960) (lf 774711500924616744) (lf 1044949476047454278) (lf 118757323341960)) (node (lf 12886466742) (lf 1035944474742407252) (lf 12886466742) (lf 12886466742)) (node (lf 61030076801099) (lf 1130494775330652172) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539325) (lf 1044928581165465608) (lf 3539325) (lf 3539325))) (node (node (lf 10805829789) (lf 1008898682219397160) (lf 10805829789) (lf 10805829789)) (node (lf 58829979607107) (lf 136347495727162) (lf 58829979607107) (lf 58829979607107)) (node (lf 958549) (lf 1130534358689366042) (lf 958549) (lf 958549)) (node (lf 116560447463508) (lf 1044923083875680268) (lf 116560447463508) (lf 116560447463508))))) (node (node (node (node (lf 155659) (lf 131950724382778) (lf 1044917586854330388) (lf 155659)) (node (lf 15235063971) (lf 810742496966901804) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 9150539929242110165056) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905574121688) (lf 1130534359092019232) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1155211) (lf 1117019160754192486) (lf 6125039693076896153626) (lf 1155211)) (node (lf 58826892337187) (lf 11543593004) (lf 58826892337187) (lf 58826892337187)) (node (lf 12544308436063486623764) (lf 126458065109076) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211559) (lf 127556503167044) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 864776896133988380) (lf 1044928583178731558) (lf 12013756563)) (node (lf 134152566636692) (lf 1035926877187637300) (lf 134152566636692) (lf 134152566636692)) (node (lf 123709958062288) (lf 136355548954736) (lf 123709958062288) (lf 123709958062288)) (node (lf 3318163) (lf 7305586267904576503816) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 954863187835650088) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 126456051843172) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 1130496974890811412) (lf 16040902862) (lf 16040902862)) (node (lf 1035920282332479528) (lf 8191291192222633558024) (lf 1035920282332479528) (lf 1035920282332479528)))) (node (node (node (lf 1335435) (lf 112159514902604) (lf 7969732111551181389844) (lf 1335435)) (node (lf 88255274414894044227608580) (lf 864785690750566444) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449747535) (lf 12885721152) (lf 7449747535) (lf 7449747535)) (node (lf 3285391) (lf 1130534359360454692) (lf 3285391) (lf 3285391))) (node (node (lf 7526974222789667537028) (lf 8855193845887406506012) (lf 1044942876024799258) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 864790088797077556) (lf 24741897609229) (lf 24741897609229)) (node (lf 65427317907527) (lf 15033172054) (lf 65427317907527) (lf 65427317907527)) (node (lf 3424565) (lf 1130534361642156102) (lf 3424565) (lf 3424565))) (node (node (lf 14295670933) (lf 1080949679992782876) (lf 1044942877098541098) (lf 14295670933)) (node (lf 171528109326376) (lf 12214550586) (lf 171528109326376) (lf 171528109326376)) (node (lf 61029808136231) (lf 1103475376321282056) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 6125039683181291503624) (lf 3391851) (lf 3391851))) (node (node (lf 4228128799) (lf 864783493203755048) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 105559827677242) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 1130494776001740822) (lf 974947) (lf 974947)) (node (lf 1116987274648551468) (lf 7231790286609372577804) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 4630814725) (lf 123154631229526) (lf 6125012669280108625942) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 864785693569187884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 13690912844) (lf 16040845519) (lf 16040845519)) (node (lf 3293453) (lf 1130507971483648042) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 7084360458003596869660) (lf 7674728328156437577760) (lf 1695883)) (node (lf 12953428137) (lf 864790091615698996) (lf 12953428137) (lf 12953428137)) (node (lf 8120967257) (lf 1117019159478976602) (lf 8120967257) (lf 8120967257)) (node (lf 3162439) (lf 134705745428568) (lf 3162439) (lf 3162439))) (node (node (lf 10134659209) (lf 1035913683316555804) (lf 7674755369545411149892) (lf 10134659209)) (node (lf 4362575917) (lf 954875283403079756) (lf 4362575917) (lf 4362575917)) (node (lf 9076870068535266164902) (lf 1103512759717183496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424633) (lf 7231871349203642138632) (lf 3424633) (lf 3424633))) (node (node (lf 14966579351) (lf 8855392010868080934952) (lf 14966579351) (lf 14966579351)) (node (lf 5436383241) (lf 6711590970) (lf 5436383241) (lf 5436383241)) (node (lf 2023635) (lf 1130493676758532122) (lf 2023635) (lf 2023635)) (node (lf 1035926879402246196) (lf 7010456379322219577356) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1122439) (lf 123154362826848) (lf 7674728322658879438870) (lf 1122439)) (node (lf 2751782921) (lf 1116987273641639980) (lf 2751782921) (lf 2751782921)) (node (lf 1080987069898670284) (lf 116555346788436) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3326231) (lf 1130512370872401982) (lf 3326231) (lf 3326231))) (node (node (lf 10805715081) (lf 100066027847708) (lf 7969876235535350530084) (lf 10805715081)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 15034212510) (lf 131956428636256) (lf 15034212510) (lf 15034212510)) (node (lf 3178833) (lf 6124949611188743929864) (lf 3178833) (lf 3178833))) (node (node (lf 32437539397651) (lf 94569274638376) (lf 1044957172628963398) (lf 32437539397651)) (node (lf 4362592289) (lf 12214550614) (lf 4362592289) (lf 4362592289)) (node (lf 13355992207350703931434) (lf 1130511268005314572) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 774704907143184412) (lf 7969849198544423469064) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10805813393) (lf 123156577386536) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 136347495776314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 1130494776672829472) (lf 2007221) (lf 2007221)) (node (lf 123157517230176) (lf 7305649320498383061004) (lf 123157517230176) (lf 123157517230176))))) (node (node (node (node (lf 548883) (lf 1138746) (lf 7010456383720266088468) (lf 548883)) (node (lf 12013887651) (lf 810742498040643628) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 1035933474257289280) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007675) (lf 1130507971080994852) (lf 1007675) (lf 1007675))) (node (node (lf 1155085) (lf 16644104312) (lf 7674566195271317061658) (lf 1155085)) (node (lf 58827831861283) (lf 864791196093382708) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311307530437) (lf 131955623329876) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326247) (lf 1130514570432561222) (lf 3326247) (lf 3326247))) (node (node (lf 46732801187861) (lf 864776897476165660) (lf 7969876236634862157862) (lf 46732801187861)) (node (lf 105015642742935) (lf 8855473082258443518004) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709555343520) (lf 138002266234954) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473761) (lf 8781325793804024987656) (lf 3473761) (lf 3473761))) (node (node (lf 88521223397525) (lf 100066833285160) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704884293) (lf 126456051875942) (lf 5704884293) (lf 5704884293)) (node (lf 202317723713616) (lf 1130512368053829652) (lf 202317723713616) (lf 202317723713616)) (node (lf 1116985075625295912) (lf 1044953869933281288) (lf 1116985075625295912) (lf 1116985075625295912)))) (node (node (node (lf 1597603) (lf 116557292945492) (lf 7674728321559367811092) (lf 1597603)) (node (lf 99517413531813) (lf 1035922479140782124) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989319) (lf 1080969471202246720) (lf 6375989319) (lf 6375989319)) (node (lf 3482023) (lf 1130511269750145062) (lf 3482023) (lf 3482023))) (node (node (lf 253969) (lf 774704901707366428) (lf 7674755346455666966554) (lf 253969)) (node (lf 11611234445) (lf 1008905279020417076) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215151126) (lf 819286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227961) (lf 134705745313866) (lf 3227961) (lf 3227961))) (node (node (lf 7822230220957683957892) (lf 1035913683048022044) (lf 1044949474168406058) (lf 7822230220957683957892)) (node (lf 1405189058732654632) (lf 12214681658) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 131407277777095) (lf 1130511267736879112) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375473) (lf 7969714090555602108424) (lf 3375473) (lf 3375473))) (node (node (lf 6375596059) (lf 864783494545932328) (lf 6375596059) (lf 6375596059)) (node (lf 113263053914246) (lf 1116998268757737530) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007699) (lf 1130511268676403222) (lf 1007699) (lf 1007699)) (node (lf 11543863340) (lf 7969660049559096819724) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13221568645) (lf 131950724382806) (lf 6125039690877872898070) (lf 13221568645)) (node (lf 100616656707747) (lf 7822338316140471222316) (lf 100616656707747) (lf 100616656707747)) (node (lf 6510223437) (lf 13690945612) (lf 6510223437) (lf 6510223437)) (node (lf 3244303) (lf 1130512369530224682) (lf 3244303) (lf 3244303))) (node (node (lf 927828394321723526) (lf 810733700873879580) (lf 1044953871543894048) (lf 927828394321723526)) (node (lf 16174817453) (lf 7822338320538517733428) (lf 16174817453) (lf 16174817453)) (node (lf 16711950553) (lf 16107044954) (lf 16711950553) (lf 16711950553)) (node (lf 3342663) (lf 1130534362850115672) (lf 3342663) (lf 3342663))) (node (node (lf 14563860617) (lf 10469851164) (lf 1044949475913236548) (lf 14563860617)) (node (lf 4094009373) (lf 112162400665676) (lf 4094009373) (lf 4094009373)) (node (lf 136904835915945) (lf 666609718919331852) (lf 136904835915945) (lf 136904835915945)) (node (lf 3187075) (lf 7969741112153366380552) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777233) (lf 92365688324136) (lf 53328528777233) (lf 53328528777233)) (node (lf 1477229060987322376) (lf 6711623738) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2056371) (lf 1130511268944838682) (lf 2056371) (lf 2056371)) (node (lf 12080021511) (lf 6051252709085342334988) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 1122313) (lf 1080987065200279648) (lf 8781532967083465801750) (lf 1122313)) (node (lf 128104447402149) (lf 1116987273641672748) (lf 128104447402149) (lf 128104447402149)) (node (lf 1080987069898653840) (lf 1080980466318393428) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3277083) (lf 1130525565012131902) (lf 3277083) (lf 3277083))) (node (node (lf 14027071633) (lf 1116992773615976476) (lf 7674737337554715590692) (lf 14027071633)) (node (lf 12282388643) (lf 98962758090804) (lf 12282388643) (lf 12282388643)) (node (lf 1843297) (lf 136347495776356) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 7969624018563054534664) (lf 3424597) (lf 3424597))) (node (node (lf 50031738707987) (lf 7822230227550390878248) (lf 1044953874362466378) (lf 50031738707987)) (node (lf 12953567392) (lf 136351656640598) (lf 12953567392) (lf 12953567392)) (node (lf 131957301805228) (lf 1103496267310956556) (lf 131957301805228) (lf 131957301805228)) (node (lf 85771235967004) (lf 7969876220142187741192) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 123708011454621) (lf 1035920280386322472) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263389532298) (lf 16643981370) (lf 113263389532298) (lf 113263389532298)) (node (lf 7986798679) (lf 1130511269347491872) (lf 7986798679) (lf 7986798679)) (node (lf 131953610252400) (lf 6272640659568023879692) (lf 131953610252400) (lf 131953610252400))))) (node (node (node (node (lf 1138821) (lf 105562445103168) (lf 6051252713483388846100) (lf 1138821)) (node (lf 55528357404707) (lf 864791195556511788) (lf 55528357404707) (lf 55528357404707)) (node (lf 936861435992506508) (lf 12885606464) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007277) (lf 1130512369127571492) (lf 2007277) (lf 2007277))) (node (node (lf 81000834017446539126980612) (lf 819747501627473948) (lf 8191093043734633545754) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 100067638460468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9002984002601856041108) (lf 7114276950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244331) (lf 972886379015635014) (lf 3244331) (lf 3244331))) (node (node (lf 12147925139) (lf 918820093004709916) (lf 7969930279830390702118) (lf 12147925139)) (node (lf 1107989974220161174) (lf 12080463924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504007363) (lf 1130484879457419272) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7231817306008113594376) (lf 3391845) (lf 3391845))) (node (node (lf 720662262378037388) (lf 918826688061063208) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 136351656640618) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175194345) (lf 1130525562193559572) (lf 16175194345) (lf 16175194345)) (node (lf 810742500255236140) (lf 1071984263790706696) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1409359877) (lf 1035944471588290644) (lf 1044943975133790228) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 11543199788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027448519) (lf 131954281152576) (lf 14027448519) (lf 14027448519)) (node (lf 3211529) (lf 1103496269055787046) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 774704903854850076) (lf 1071984264998666266) (lf 385055)) (node (lf 15906218125) (lf 12080070708) (lf 15906218125) (lf 15906218125)) (node (lf 5973401685) (lf 868438) (lf 5973401685) (lf 5973401685)) (node (lf 3440955) (lf 1130522267685158992) (lf 3440955) (lf 3440955))) (node (node (lf 1252047976952643590) (lf 1008892085149630492) (lf 7674737351848366751806) (lf 1252047976952643590)) (node (lf 94905178124558541550665770) (lf 105565330784320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108608413863) (lf 1130514566271811592) (lf 128108608413863) (lf 128108608413863)) (node (lf 3482023) (lf 7305649318299359805448) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 8265060171711282511912) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1117004865827602490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 1103496267982045206) (lf 679987) (lf 679987)) (node (lf 864790093561856052) (lf 7231799293808627335180) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 11074183301) (lf 1138774) (lf 8191093041535610290198) (lf 11074183301)) (node (lf 819747502366670982) (lf 918828889097732140) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6510223377) (lf 1117004865827799116) (lf 6510223377) (lf 6510223377)) (node (lf 3178773) (lf 1103500667370799146) (lf 3178773) (lf 3178773))) (node (node (lf 5435957261) (lf 810733701947621404) (lf 7305658340891777351716) (lf 5435957261)) (node (lf 16174620817) (lf 8855355988668131672116) (lf 16174620817) (lf 16174620817)) (node (lf 12765696389844703002650) (lf 1117015860944076896) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490121) (lf 130857453920366) (lf 3490121) (lf 3490121))) (node (node (lf 14563942537) (lf 6641602578033813061672) (lf 1071984267817238596) (lf 14563942537)) (node (lf 11732417495893935505438) (lf 116560447062100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131957033582760) (lf 1130491476795719692) (lf 131957033582760) (lf 131957033582760)) (node (lf 3416479) (lf 7231889363602151653384) (lf 3416479) (lf 3416479))) (node (node (lf 10625756967207516225564) (lf 11274993704) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 50032947060803) (lf 123152416636986) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 1130517866014703642) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 12214919226) (lf 7231844329804901122060) (lf 12214919226) (lf 12214919226)))) (node (node (node (lf 11342520453) (lf 126452897726564) (lf 1044946174291296278) (lf 11342520453)) (node (lf 11342749833) (lf 9150593961442522431532) (lf 11342749833) (lf 11342749833)) (node (lf 6107619411) (lf 8855446078252865290324) (lf 6107619411) (lf 6107619411)) (node (lf 3178785) (lf 1130512371275055172) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 85767947239452) (lf 1044946175230820388) (lf 1812111379)) (node (lf 4094074917) (lf 12080300084) (lf 4094074917) (lf 4094074917)) (node (lf 53332287299617) (lf 1117019159479009382) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359063) (lf 7305577260705321746440) (lf 3359063) (lf 3359063))) (node (node (lf 85232590957989897410068490) (lf 8486313014205142695976) (lf 8781650092559614853200) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 12214681690) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929839) (lf 134705744805900) (lf 62129856929839) (lf 62129856929839)) (node (lf 1116978478823964700) (lf 7674737322161552801800) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 8265006124671624773776) (lf 9150666016837537234984) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921925) (lf 918839884214009920) (lf 44535388921925) (lf 44535388921925)) (node (lf 136356019617974) (lf 1103496268653133856) (lf 136356019617974) (lf 136356019617974)) (node (lf 116557561364538) (lf 1044942875085275148) (lf 116557561364538) (lf 116557561364538)))))) (node (node (node (node (node (lf 155653) (lf 9060515898) (lf 1044953870201716748) (lf 155653)) (node (lf 11208532131) (lf 7527082324569524437036) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920055308) (lf 8486457142587358347328) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136905708437736) (lf 1130525562998865952) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 221195) (lf 126452897759334) (lf 1044957169407737878) (lf 221195)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 14227898452) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195173) (lf 1130522266879852612) (lf 3195173) (lf 3195173))) (node (node (lf 10403111059) (lf 10469457948) (lf 8191327236412815376420) (lf 10403111059)) (node (lf 134152566751396) (lf 8855446060660679245876) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025179297) (lf 1117024657037197418) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391835) (lf 6051207670890045292552) (lf 3391835) (lf 3391835))) (node (node (lf 1286173) (lf 100066832891944) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1035951071812173920) (lf 13624729795) (lf 13624729795)) (node (lf 131957436235982) (lf 1130491477332590612) (lf 131957436235982) (lf 131957436235982)) (node (lf 92368305602600) (lf 7674755336560062316552) (lf 92368305602600) (lf 92368305602600)))) (node (node (node (lf 1335431) (lf 1080969472745799744) (lf 7453205263087864905748) (lf 1335431)) (node (lf 55528357404677) (lf 1080963977670688812) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436465227) (lf 8855446067257749012544) (lf 5436465227) (lf 5436465227)) (node (lf 3227907) (lf 1130525563267301412) (lf 3227907) (lf 3227907))) (node (node (lf 112711552835717) (lf 756690505345335324) (lf 7305793443383040573466) (lf 112711552835717)) (node (lf 11476942986) (lf 1080963978207559732) (lf 11476942986) (lf 11476942986)) (node (lf 48934106488855) (lf 1035951066443415638) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522861) (lf 134705745281094) (lf 3522861) (lf 3522861))) (node (node (lf 14295474325) (lf 9150539909450900865052) (lf 1071984265803972646) (lf 14295474325)) (node (lf 8120705077) (lf 112162400469050) (lf 8120705077) (lf 8120705077)) (node (lf 13134604253569890156580) (lf 1130493675550572552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359079) (lf 1044919785072312328) (lf 3359079) (lf 3359079))) (node (node (lf 1302559) (lf 11274764328) (lf 1302559) (lf 1302559)) (node (lf 116561454579844) (lf 954868679756480570) (lf 116561454579844) (lf 116561454579844)) (node (lf 1085498367919587536) (lf 1103469879702585366) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 94567328858156) (lf 6124985642184786214924) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 1044953870738587668) (lf 4630618117)) (node (lf 810742502202318980) (lf 8265006130714777223212) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16040714443) (lf 112156226535500) (lf 16040714443) (lf 16040714443)) (node (lf 3195149) (lf 134705745018918) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 7969741125347505913888) (lf 1302673)) (node (lf 4228243495) (lf 8265006135112823734324) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 15033172058) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 1130534362313244752) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1080949679992897564) (lf 7969885260326791331908) (lf 100615985488019)) (node (lf 4094124077) (lf 1080969475899916352) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394278) (lf 1130525561388253192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 1044925282630533128) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 8265096200508301541416) (lf 12819095707) (lf 12819095707)) (node (lf 5436399625) (lf 1117009263874179130) (lf 5436399625) (lf 5436399625)) (node (lf 2007219) (lf 1130534358420930582) (lf 2007219) (lf 2007219)) (node (lf 1008905281637974068) (lf 6051225687487578062860) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 188423) (lf 136348770959450) (lf 8191210135125922136086) (lf 188423)) (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 132506252353741) (lf 116554273046612) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227927) (lf 1130534359763107882) (lf 3227927) (lf 3227927))) (node (node (lf 10805715085) (lf 918834390011314204) (lf 8781397866791225835556) (lf 10805715085)) (node (lf 131954281644176) (lf 954862083760619572) (lf 131954281644176) (lf 131954281644176)) (node (lf 12913153249393756454942) (lf 1117015860944126048) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457357) (lf 5682227753418909384712) (lf 3457357) (lf 3457357))) (node (node (lf 118757994446984) (lf 8264916056523206393896) (lf 8191327255104513048646) (lf 118757994446984)) (node (lf 12886466718) (lf 116560447225940) (lf 12886466718) (lf 12886466718)) (node (lf 61030076604459) (lf 1130496974353940492) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 8781415865796572561416) (lf 3383707) (lf 3383707))) (node (node (lf 106113677910173) (lf 8486511172588747358248) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 819258) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958517) (lf 1103472079396962336) (lf 958517) (lf 958517)) (node (lf 12214919254) (lf 6125057699778824273932) (lf 12214919254) (lf 12214919254))))) (node (node (node (node (lf 286731) (lf 136348502523962) (lf 6051225691885624573972) (lf 286731)) (node (lf 11476983971) (lf 8264952087519248678956) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056315) (lf 1130494776941264932) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 15436144742) (lf 6272613645666841002010) (lf 1269899)) (node (lf 58827831877675) (lf 131952938975276) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974708232082422267924) (lf 1117009263874359380) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227943) (lf 138004280148036) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 8265006121918684200988) (lf 7969849215037097885734) (lf 14161240211)) (node (lf 105015642841255) (lf 1080962874132430900) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709958062240) (lf 137999045009434) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375457) (lf 7674521149379438624776) (lf 3375457) (lf 3375457))) (node (node (lf 18143888187405) (lf 100066833121320) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 131953610063972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974385) (lf 1130507970007253012) (lf 1974385) (lf 1974385)) (node (lf 1035920282600914984) (lf 1044949471886704648) (lf 1035920282600914984) (lf 1035920282600914984)))) (node (node (node (lf 1597579) (lf 1008918476045942860) (lf 1044925283435839508) (lf 1597579)) (node (lf 95119098552483) (lf 954857684640153644) (lf 95119098552483) (lf 95119098552483)) (node (lf 5302214727) (lf 1035933474525855808) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 1130496976098770982) (lf 3293443) (lf 3293443))) (node (node (lf 7527046280383705464964) (lf 9150341751067296202780) (lf 7674737332057157451802) (lf 7527046280383705464964)) (node (lf 1351112876580225060) (lf 918833285130829876) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 52232641372183) (lf 7114358870) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 1130517869235929162) (lf 3522869) (lf 3522869))) (node (node (lf 99516339626117) (lf 1116978477548617756) (lf 7674737340853250474026) (lf 99516339626117)) (node (lf 1405189058732654632) (lf 123157516910650) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 13208400242012121219142) (lf 1130496974085505032) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441003) (lf 7231844327605877866504) (lf 3441003) (lf 3441003))) (node (node (lf 6375612447) (lf 8265006128515753967656) (lf 6375612447) (lf 6375612447)) (node (lf 6912925767) (lf 1035933474257109050) (lf 6912925767) (lf 6912925767)) (node (lf 974931) (lf 1130496975025029142) (lf 974931) (lf 974931)) (node (lf 1116987274916986924) (lf 7305577262904345001996) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 9463472261) (lf 9060515926) (lf 7010456384819777716246) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 8855301941074556616748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125297862) (lf 112156897656908) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326221) (lf 1103489672254357546) (lf 3326221) (lf 3326221))) (node (node (lf 1302663) (lf 7527082315773431414812) (lf 1044942876427452448) (lf 1302663)) (node (lf 11611218065) (lf 8855301945472603127860) (lf 11611218065) (lf 11611218065)) (node (lf 136904298930389) (lf 15435874394) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211591) (lf 127557845344344) (lf 3211591) (lf 3211591))) (node (node (lf 14563860629) (lf 9150620974244193681436) (lf 1044946177378304068) (lf 14563860629)) (node (lf 4362575901) (lf 112162400550988) (lf 4362575901) (lf 4362575901)) (node (lf 9076870067985174806694) (lf 1130534357481406472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 7305658325498614562824) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 9150539916047970631720) (lf 14966841503) (lf 14966841503)) (node (lf 5973254153) (lf 136347495612474) (lf 5973254153) (lf 5973254153)) (node (lf 2023603) (lf 1130494776270176282) (lf 2023603) (lf 2023603)) (node (lf 1080962875676033076) (lf 7231817308207136849932) (lf 1080962875676033076) (lf 1080962875676033076)))) (node (node (node (lf 1237127) (lf 1035951068658057312) (lf 7969876227838769135638) (lf 1237127)) (node (lf 2751766537) (lf 11543429164) (lf 2751766537) (lf 2751766537)) (node (lf 1008921229322190992) (lf 1080980466318360660) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162395) (lf 1130514569895690302) (lf 3162395) (lf 3162395))) (node (node (lf 1187977) (lf 100066027929628) (lf 8191237164420267802660) (lf 1187977)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 123160269275294) (lf 136354475212896) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342673) (lf 7231754255613330292744) (lf 3342673) (lf 3342673))) (node (node (lf 50029725442067) (lf 819754099502645288) (lf 1071984267951456326) (lf 50029725442067)) (node (lf 4362575905) (lf 123157516910678) (lf 4362575905) (lf 4362575905)) (node (lf 16175177933) (lf 1103490769752735756) (lf 16175177933) (lf 16175177933)) (node (lf 85771235573788) (lf 7305793433487435923464) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 12953329821) (lf 1080956277062664232) (lf 12953329821) (lf 12953329821)) (node (lf 113813212455107) (lf 868410) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023543) (lf 1103475377931894816) (lf 2023543) (lf 2023543)) (node (lf 12214919268) (lf 7674584201973245181964) (lf 12214919268) (lf 12214919268))))) (node (node (node (node (lf 548899) (lf 954868683179196480) (lf 7674539170375017906196) (lf 548899)) (node (lf 15235113123) (lf 9150395803058917769260) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323533) (lf 105560230510656) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007677) (lf 1103489671851704356) (lf 1007677) (lf 1007677))) (node (node (lf 42334217805837) (lf 16644137080) (lf 1044923084815204378) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 918834391621926964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 136353669906516) (lf 119311307415701) (lf 119311307415701)) (node (lf 3408169) (lf 1103496271203270726) (lf 3408169) (lf 3408169))) (node (node (lf 10182836931262867980292) (lf 9150449837458353291292) (lf 7674737338654227218470) (lf 10182836931262867980292)) (node (lf 135802505322647) (lf 9150620987438333214772) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 134704670924888) (lf 6913040483) (lf 6913040483)) (node (lf 3490145) (lf 5903651732698609958920) (lf 3490145) (lf 3490145))) (node (node (lf 88521223397517) (lf 1116992774421282856) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778626117) (lf 1117019163639873638) (lf 6778626117) (lf 6778626117)) (node (lf 24696987728) (lf 1130514567077117972) (lf 24696987728) (lf 24696987728)) (node (lf 1116985075893731368) (lf 8781623031379431981064) (lf 1116985075893731368) (lf 1116985075893731368)))) (node (node (node (lf 7158066364012550996100) (lf 1008922873824018516) (lf 7969876226739257507860) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 94565114003500) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731143) (lf 1116998268758081600) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 1103490771497566246) (lf 3514795) (lf 3514795))) (node (node (lf 385041) (lf 7084324429206577840156) (lf 1044949473094664218) (lf 385041)) (node (lf 15906218155) (lf 98963160514612) (lf 15906218155) (lf 15906218155)) (node (lf 103367511405016791359471638) (lf 1117019159478976598) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277113) (lf 138004280197194) (lf 3277113) (lf 3277113))) (node (node (lf 1237015) (lf 85769021243420) (lf 1044953872214982698) (lf 1237015)) (node (lf 34638710399003) (lf 1491002) (lf 34638710399003) (lf 34638710399003)) (node (lf 131407277777063) (lf 1103490769484300296) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408241) (lf 6125057697579801018376) (lf 3408241) (lf 3408241))) (node (node (lf 4228112407) (lf 105564391079976) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 12885426234) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007667) (lf 1103490770423824406) (lf 1007667) (lf 1007667)) (node (lf 100067638829108) (lf 8191020978444014092300) (lf 100067638829108) (lf 100067638829108)))) (node (node (node (lf 10000375941) (lf 136348502523990) (lf 7231844335302459260950) (lf 10000375941)) (node (lf 127004935774371) (lf 918828887755554860) (lf 127004935774371) (lf 127004935774371)) (node (lf 7583965261) (lf 9150593979034708475980) (lf 7583965261) (lf 7583965261)) (node (lf 3260687) (lf 1130514568553513002) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 8264952078723155656732) (lf 1044957170078826528) (lf 1187857)) (node (lf 16174653585) (lf 918833285802065972) (lf 16174653585) (lf 16174653585)) (node (lf 136354476007636) (lf 16643981402) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408201) (lf 134705745477726) (lf 3408201) (lf 3408201))) (node (node (lf 10805747849) (lf 9150666010240467468316) (lf 8191327254005001420868) (lf 10805747849)) (node (lf 1564735) (lf 1035940076695896140) (lf 1564735) (lf 1564735)) (node (lf 136905372803241) (lf 1130484879725854732) (lf 136905372803241) (lf 136905372803241)) (node (lf 3219847) (lf 8191102041038283653128) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 92366090977320) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061658411016) (lf 7114276922) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1859795) (lf 1103490770692259866) (lf 1859795) (lf 1859795)) (node (lf 12080701492) (lf 6125039685380314759180) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 2751537157) (lf 1117015861950873696) (lf 7674737329858134196246) (lf 2751537157)) (node (lf 11342766217) (lf 11543461932) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1117009263874228308) (lf 1728595) (lf 1728595)) (node (lf 3391773) (lf 138004280098878) (lf 3391773) (lf 3391773))) (node (node (lf 1712273) (lf 12215091228) (lf 7969885242734605287460) (lf 1712273)) (node (lf 12282388627) (lf 1035926877187522612) (lf 12282388627) (lf 12282388627)) (node (lf 53332690018385) (lf 868452) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473749) (lf 8190984947447971807240) (lf 3473749) (lf 3473749))) (node (node (lf 85231410240267290920763402) (lf 810740297675210792) (lf 1044957172897398858) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1491030) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 1130517865075179532) (lf 1957999) (lf 1957999)) (node (lf 1080949681536499740) (lf 8191237149027105013768) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 12953329809) (lf 126455112319016) (lf 12953329809) (lf 12953329809)) (node (lf 112163810721930) (lf 7822338327135587500096) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712130791) (lf 1103490771094913056) (lf 16712130791) (lf 16712130791)) (node (lf 1491079) (lf 7231889365801174908940) (lf 1491079) (lf 1491079))))) (node (node (node (node (lf 1204357) (lf 1008911878707740736) (lf 6125039689778361270292) (lf 1204357)) (node (lf 29140078370853) (lf 100067101556780) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062963875027697804) (lf 12885639232) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16779215084) (lf 1130514568150859812) (lf 16779215084) (lf 16779215084))) (node (node (lf 95118293082253) (lf 756690503197851676) (lf 6272640667264605274138) (lf 95118293082253)) (node (lf 94569476931722) (lf 1008906384169500724) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098995421161226388) (lf 131948912263254) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260715) (lf 1103500669249847366) (lf 3260715) (lf 3260715))) (node (node (lf 14295408787) (lf 9150503880653881835548) (lf 8191291208715307974694) (lf 14295408787)) (node (lf 1107986125593821334) (lf 9150666023434607001652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504007331) (lf 1130485978969063432) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7305604282303086018568) (lf 3424613) (lf 3424613))) (node (node (lf 87971467575444) (lf 92365017006120) (lf 87971467575444) (lf 87971467575444)) (node (lf 117111747289221) (lf 1491050) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194321) (lf 134705744871444) (lf 16175194321) (lf 16175194321)) (node (lf 94567328596012) (lf 5534689831825006821388) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 2483101701) (lf 1035944471856726100) (lf 8781541973183208931348) (lf 2483101701)) (node (lf 810742502202319010) (lf 7527136367765052981292) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14966989007) (lf 136352327729216) (lf 14966989007) (lf 14966989007)) (node (lf 3227913) (lf 1130517866820010022) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 8264916049926136627228) (lf 6125057710773940551712) (lf 647215)) (node (lf 1062944631225090188) (lf 7527136372163099492404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 1117024657037197398) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162431) (lf 1130525566220091472) (lf 3162431) (lf 3162431))) (node (node (lf 1252047977422446598) (lf 1008892085552283676) (lf 7969885257028256448574) (lf 1252047977422446598)) (node (lf 94905178124558541550665754) (lf 105565330817088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135805726941383) (lf 1103496267042521096) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506545) (lf 7453223270889304653832) (lf 3506545) (lf 3506545))) (node (node (lf 10805829783) (lf 918826689671823400) (lf 10805829783) (lf 10805829783)) (node (lf 5436399685) (lf 13690830906) (lf 5436399685) (lf 5436399685)) (node (lf 111830139851395718072385586) (lf 1130517865746268182) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954862086109429812) (lf 7453160222693544607756) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 13221666949) (lf 123154631229530) (lf 1044925283570057238) (lf 13221666949)) (node (lf 1035920284480454790) (lf 9150503889449974857772) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965201) (lf 13691027532) (lf 7583965201) (lf 7583965201)) (node (lf 3195157) (lf 1130522265135022122) (lf 3195157) (lf 3195157))) (node (node (lf 2214731785) (lf 9150395794262824747036) (lf 7453232293481722200100) (lf 2214731785)) (node (lf 16174817425) (lf 9150503893848021368884) (lf 16174817425) (lf 16174817425)) (node (lf 1826911) (lf 15033204832) (lf 1826911) (lf 1826911)) (node (lf 3195211) (lf 134706148212846) (lf 3195211) (lf 3195211))) (node (node (lf 87970997764232) (lf 819749701456068648) (lf 1044946177512521798) (lf 87970997764232)) (node (lf 1432179870104141854) (lf 116560447094868) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 136355080093864) (lf 1103472078054785036) (lf 136355080093864) (lf 136355080093864)) (node (lf 3441021) (lf 7305676339897124077576) (lf 3441021) (lf 3441021))) (node (node (lf 87046201075363972919820304) (lf 1008898681950912552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829040083011) (lf 1117015860944044090) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007157) (lf 1130522264061280282) (lf 2007157) (lf 2007157)) (node (lf 12214951994) (lf 7305631306099873546252) (lf 12214951994) (lf 12214951994)))) (node (node (node (lf 11342585993) (lf 131950455947364) (lf 8191291199919214952470) (lf 11342585993)) (node (lf 15637749925) (lf 123156845821996) (lf 15637749925) (lf 15637749925)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 1103492972534120516) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 1008892084880883740) (lf 7969930278730879074340) (lf 1812127763)) (node (lf 4094074901) (lf 1035926877187555380) (lf 4094074901) (lf 4094074901)) (node (lf 1585320401457315920) (lf 15435907174) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408215) (lf 7674512142180183867400) (lf 3408215) (lf 3408215))) (node (node (lf 711654513434574986) (lf 810740299017388072) (lf 1071984268622544976) (lf 711654513434574986)) (node (lf 13356277955) (lf 131953610063962) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 138004279689228) (lf 61030076833871) (lf 61030076833871)) (node (lf 10470088732) (lf 7969885227341442498568) (lf 10470088732) (lf 10470088732))) (node (node (lf 1335331) (lf 131952670539816) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 9150503900445091135552) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 936836691678330912) (lf 2039929) (lf 2039929)) (node (lf 9328869434) (lf 7674737324360576057356) (lf 9328869434) (lf 9328869434)))))) (node (node (node (node (node (lf 286725) (lf 7114014727) (lf 1044957168736649228) (lf 286725)) (node (lf 11476967587) (lf 7822230229749414133804) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 954868681233039424) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905708437720) (lf 134705744969760) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 352267) (lf 1080990363466727526) (lf 1071984264730230806) (lf 352267)) (node (lf 32438747504683) (lf 126455380754476) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 8855473099850629562452) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260709) (lf 1130525565414785092) (lf 3260709) (lf 3260709))) (node (node (lf 12013723795) (lf 7527136358968959959068) (lf 1044953871812329508) (lf 12013723795)) (node (lf 134152566751380) (lf 9150593965840568942644) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025113761) (lf 16107044970) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473755) (lf 6124994647185017716744) (lf 3473755) (lf 3473755))) (node (node (lf 18143888236565) (lf 864791195288076328) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1117015865104990304) (lf 14161600707) (lf 14161600707)) (node (lf 16108085454) (lf 1130493676355878932) (lf 16108085454) (lf 16108085454)) (node (lf 1008898684568207400) (lf 1044946173351772168) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 1597575) (lf 1116998270033264704) (lf 7674566191972782178324) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1116992774689718316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 3252619) (lf 134705745002532) (lf 3252619) (lf 3252619))) (node (node (lf 112711552966797) (lf 8264898035527627112476) (lf 7674728324857902694426) (lf 112711552966797)) (node (lf 1417261) (lf 1116992775226589236) (lf 1417261) (lf 1417261)) (node (lf 52232641470535) (lf 123152416637014) (lf 52232641470535) (lf 52232641470535)) (node (lf 3375413) (lf 138004280164422) (lf 3375413) (lf 3375413))) (node (node (lf 12147925125) (lf 1008892084881113116) (lf 8781505956480817807402) (lf 12147925125)) (node (lf 8120606761) (lf 116560447045690) (lf 8120606761) (lf 8120606761)) (node (lf 1603345245796859940) (lf 1103473177297993736) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3408231) (lf 8781343808202534502408) (lf 3408231) (lf 3408231))) (node (node (lf 2214846491) (lf 7527136365566029725736) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 105559156588602) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974965) (lf 1130491477466808342) (lf 974965) (lf 974965)) (node (lf 1080958477629521964) (lf 6272559594774731063308) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 2483200005) (lf 123154362794070) (lf 1044957169273520148) (lf 2483200005)) (node (lf 1368103) (lf 864785693166534700) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 112156897624140) (lf 14966972615) (lf 14966972615)) (node (lf 3244301) (lf 138004279902246) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 819754098697338908) (lf 8781397864592202580000) (lf 1695889)) (node (lf 7449468967) (lf 864790091213045812) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 819290) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522881) (lf 1103503968992739416) (lf 3522881) (lf 3522881))) (node (node (lf 819742003734659206) (lf 1116978477548732444) (lf 8191246189211708604484) (lf 819742003734659206)) (node (lf 4094124061) (lf 1116998272918945856) (lf 4094124061) (lf 4094124061)) (node (lf 8781695141208057757862) (lf 134705744773128) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375481) (lf 8781388844198808289288) (lf 3375481) (lf 3375481))) (node (node (lf 14966579355) (lf 954855486690852904) (lf 14966579355) (lf 14966579355)) (node (lf 5973270537) (lf 14227767354) (lf 5973270537) (lf 5973270537)) (node (lf 2056439) (lf 1103469879971020826) (lf 2056439) (lf 2056439)) (node (lf 1008905281906409524) (lf 6125012663782550487052) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 319495) (lf 1106010) (lf 7305793441184017317910) (lf 319495)) (node (lf 2751782949) (lf 94564040491052) (lf 2751782949) (lf 2751782949)) (node (lf 123709085556881) (lf 1008922871206690900) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277079) (lf 1130511271360757822) (lf 3277079) (lf 3277079))) (node (node (lf 1187981) (lf 954863187030343708) (lf 7305793448880598712356) (lf 1187981)) (node (lf 131954281611408) (lf 8486457135990288580660) (lf 131954281611408) (lf 131954281611408)) (node (lf 12913148743045081579550) (lf 15033253984) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490125) (lf 5903588682303826657288) (lf 3490125) (lf 3490125))) (node (node (lf 118757994430600) (lf 774711501998358568) (lf 1044953874094030918) (lf 118757994430600)) (node (lf 12819284126) (lf 1117009268035223636) (lf 12819284126) (lf 12819284126)) (node (lf 58830516477995) (lf 1130507969470382092) (lf 58830516477995) (lf 58830516477995)) (node (lf 9328607239) (lf 7305766411889671651336) (lf 9328607239) (lf 9328607239))) (node (node (lf 12953329823) (lf 1008898682622050344) (lf 12953329823) (lf 12953329823)) (node (lf 99740291179273090748661770) (lf 126450951569466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040053) (lf 1130493677161185312) (lf 2040053) (lf 2040053)) (node (lf 12214919258) (lf 6272631652368769122316) (lf 12214919258) (lf 12214919258))))) (node (node (node (node (lf 548875) (lf 136348770959418) (lf 6125012668180596998164) (lf 548875)) (node (lf 12013854883) (lf 810742497637990444) (lf 12013854883) (lf 12013854883)) (node (lf 130305886871693) (lf 1008911876090413120) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007723) (lf 1130496975964553252) (lf 1007723) (lf 1007723))) (node (node (lf 1400971) (lf 131950724382826) (lf 7010483408616565243930) (lf 1400971)) (node (lf 32438747488291) (lf 136350985551916) (lf 32438747488291) (lf 32438747488291)) (node (lf 12544308434414017740820) (lf 14227947604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260711) (lf 1103512763743715396) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 864776897073512476) (lf 7305793449980110340134) (lf 1220629)) (node (lf 105015642841239) (lf 1116991671688265780) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709957996704) (lf 137999850315814) (lf 123709957996704) (lf 123709957996704)) (node (lf 3408225) (lf 7969669054559328321544) (lf 3408225) (lf 3408225))) (node (node (lf 10478020867438799962132) (lf 1008906383364194344) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1613893) (lf 136351656640612) (lf 1613893) (lf 1613893)) (node (lf 202317723713616) (lf 1130511268542185492) (lf 202317723713616) (lf 202317723713616)) (node (lf 92368305733672) (lf 8781587002582412951560) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 1335443) (lf 1080976069815566412) (lf 1044928581970771988) (lf 1335443)) (node (lf 99517145063587) (lf 94564040261676) (lf 99517145063587) (lf 99517145063587)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 1130507971215212582) (lf 3318163) (lf 3318163))) (node (node (lf 7527046286980976582794) (lf 92369446043676) (lf 7969885237237047148570) (lf 7527046286980976582794)) (node (lf 1351112876580175884) (lf 954862082686664756) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 65427317907479) (lf 131948912345174) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178809) (lf 1130522267282505802) (lf 3178809) (lf 3178809))) (node (node (lf 117108525670533) (lf 10469687324) (lf 1044943976610185258) (lf 117108525670533)) (node (lf 171531867521076) (lf 12214632506) (lf 171531867521076) (lf 171531867521076)) (node (lf 13208400238163494748198) (lf 1130507969201946632) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3285391) (lf 7305631303900850290696) (lf 3285391) (lf 3285391))) (node (node (lf 2080595991) (lf 864783494143279144) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 105560230330426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 1130507970141470742) (lf 974899) (lf 974899)) (node (lf 11543085063) (lf 7453151215494289850380) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 10000343173) (lf 126452897726550) (lf 8191048005539336503318) (lf 10000343173)) (node (lf 10847144907794660253702) (lf 9150449846254446313516) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 112157300310092) (lf 1712209) (lf 1712209)) (node (lf 3162383) (lf 1130511270018580522) (lf 3162383) (lf 3162383))) (node (node (lf 1695879) (lf 7822230220953321111580) (lf 7674755349754201849888) (lf 1695879)) (node (lf 16174653609) (lf 9150449850652492824628) (lf 16174653609) (lf 16174653609)) (node (lf 15101272277) (lf 868442) (lf 15101272277) (lf 15101272277)) (node (lf 3227975) (lf 138004280311896) (lf 3227975) (lf 3227975))) (node (node (lf 10805764233) (lf 126454307012636) (lf 7969930296323065118788) (lf 10805764233)) (node (lf 4094074925) (lf 112162400583756) (lf 4094074925) (lf 4094074925)) (node (lf 136905372803303) (lf 666609718516678668) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473785) (lf 7453232278088559411208) (lf 3473785) (lf 3473785))) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973352457) (lf 704570) (lf 5973352457) (lf 5973352457)) (node (lf 2056419) (lf 1130496975293464602) (lf 2056419) (lf 2056419)) (node (lf 1080962875944468532) (lf 7674539165976971395084) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 1368199) (lf 1035951068926492768) (lf 8191237156723686408214) (lf 1368199)) (node (lf 1333088032240467976) (lf 1008900880974168108) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1080978823360118928) (lf 1117009263874195540) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195163) (lf 1130517868430622782) (lf 3195163) (lf 3195163))) (node (node (lf 14026940553) (lf 1035927980323160092) (lf 1044942876695887908) (lf 14026940553)) (node (lf 12148170915) (lf 98962087002164) (lf 12148170915) (lf 12148170915)) (node (lf 123160269275294) (lf 1117019159478976612) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375445) (lf 7305541231908302716936) (lf 3375445) (lf 3375445))) (node (node (lf 50031738724379) (lf 7084360464600666636328) (lf 8191291228506517274698) (lf 50031738724379)) (node (lf 1441187619047702560) (lf 12214632534) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16175177901) (lf 1130512367516958732) (lf 16175177901) (lf 16175177901)) (node (lf 85771235835932) (lf 7453367386077380771848) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 15100813469) (lf 1116985074618499112) (lf 15100813469) (lf 15100813469)) (node (lf 927853687049044106) (lf 1117024657037197370) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147495) (lf 1130496975696117792) (lf 8121147495) (lf 8121147495)) (node (lf 126456052113510) (lf 7969732107153134878732) (lf 126456052113510) (lf 126456052113510))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868683447631936) (lf 8191048004439824875540) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 1080969471202082880) (lf 130305886822541) (lf 130305886822541)) (node (lf 208915397509180) (lf 1130511269615927332) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 80999653353768227677749252) (lf 6346436651858344083484) (lf 6125057707475405668378) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 954863188640956468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109380) (lf 123151745499222) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162411) (lf 936857582399258694) (lf 3162411) (lf 3162411))) (node (node (lf 10182981046450943836164) (lf 8265060165114212745244) (lf 1044943976341749798) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 126455917625396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181475939) (lf 1103458883646619656) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 6051225685288554807304) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 12215189544) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778691653) (lf 15436529766) (lf 6778691653) (lf 6778691653)) (node (lf 16175194349) (lf 1103496267847827476) (lf 16175194349) (lf 16175194349)) (node (lf 11274616843) (lf 1044957168468213768) (lf 11274616843) (lf 11274616843)))) (node (node (node (lf 1089541) (lf 1008922874092453972) (lf 1044942875622146068) (lf 1089541)) (node (lf 99517145063557) (lf 1080958476085575724) (lf 99517145063557) (lf 99517145063557)) (node (lf 7449862223) (lf 12885770304) (lf 7449862223) (lf 7449862223)) (node (lf 3383707) (lf 1130512369261789222) (lf 3383707) (lf 3383707))) (node (node (lf 647185) (lf 7527046286976412385308) (lf 8191327230915257237530) (lf 647185)) (node (lf 11611185293) (lf 1080962874132086836) (lf 11611185293) (lf 11611185293)) (node (lf 1777753) (lf 15435874390) (lf 1777753) (lf 1777753)) (node (lf 3309881) (lf 1130534361910591562) (lf 3309881) (lf 3309881))) (node (node (lf 1252017190627065862) (lf 1116978477548650524) (lf 1044957170749915178) (lf 1252017190627065862)) (node (lf 34638576115739) (lf 918839889314283584) (lf 34638576115739) (lf 34638576115739)) (node (lf 135805324288199) (lf 1130512367248523272) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441009) (lf 6272631650169745866760) (lf 3441009) (lf 3441009))) (node (node (lf 6375596055) (lf 7822338313941447966760) (lf 6375596055) (lf 6375596055)) (node (lf 126457193447558) (lf 112156897542202) (lf 126457193447558) (lf 126457193447558)) (node (lf 811091) (lf 1130512368188047382) (lf 811091) (lf 811091)) (node (lf 98965106671668) (lf 1044916486805815308) (lf 98965106671668) (lf 98965106671668)))) (node (node (node (lf 11074117765) (lf 136348770959446) (lf 1044923084546768918) (lf 11074117765)) (node (lf 127005875314855) (lf 918828888023990316) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192781) (lf 123158993305676) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293455) (lf 1103496269324222506) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 810733701544968220) (lf 1071984265401319456) (lf 1140957193)) (node (lf 12953395345) (lf 918833286741590068) (lf 12953395345) (lf 12953395345)) (node (lf 52232909840411) (lf 123152416669792) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424585) (lf 138004280361054) (lf 3424585) (lf 3424585))) (node (node (lf 14563942549) (lf 131951865233436) (lf 1044953873959813188) (lf 14563942549)) (node (lf 35738356244527) (lf 1117004869988712524) (lf 35738356244527) (lf 35738356244527)) (node (lf 136355549880550) (lf 1130485979237498892) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375485) (lf 1044926382142177288) (lf 3375485) (lf 3375485))) (node (node (lf 10625612834976808796176) (lf 1080956277062549544) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 136347495645242) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 1130512368456482842) (lf 1859763) (lf 1859763)) (node (lf 12080021515) (lf 6272613637970259607564) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 2751602697) (lf 15033491552) (lf 7969885235038023893014) (lf 2751602697)) (node (lf 15637749927) (lf 1008900881242652716) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 1008922871475208276) (lf 5839167571) (lf 5839167571)) (node (lf 3490077) (lf 1130534361105285182) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 864776894657544220) (lf 8781541981979301953572) (lf 1204243)) (node (lf 1482805) (lf 1080962874132316212) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 16107044964) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 8781280757807751200776) (lf 3490133) (lf 3490133))) (node (node (lf 85232590831888008332066826) (lf 810740297943646248) (lf 1044953874765119568) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 12214632538) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 1103500665357533196) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080949681804935196) (lf 1044942874816839688) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 15100813457) (lf 1116985074618548264) (lf 15100813457) (lf 15100813457)) (node (lf 113263322349706) (lf 918839882871832640) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 1130512368859136032) (lf 16712130743) (lf 16712130743)) (node (lf 1490955) (lf 7674611223571009454092) (lf 1490955) (lf 1490955))))) (node (node (node (node (lf 1335429) (lf 1008911878976176192) (lf 6272613642368306118676) (lf 1335429)) (node (lf 55528357437477) (lf 1008906383632629804) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062962225558880396) (lf 1008911876358930496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3187075) (lf 1103496268921569316) (lf 3187075) (lf 3187075))) (node (node (lf 112710479126669) (lf 7084306414808068325404) (lf 7969741122048971030554) (lf 112710479126669)) (node (lf 94569476931722) (lf 100067638542388) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098997070629994644) (lf 136347495645270) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3309867) (lf 972886379418288198) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626131) (lf 112160655638556) (lf 1044949473899970598) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 131953475846196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 55531981545509) (lf 1130488177992351752) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457381) (lf 7674539163777948139528) (lf 3457381) (lf 3457381))) (node (node (lf 87971467575436) (lf 1008898681950650408) (lf 87971467575436) (lf 87971467575436)) (node (lf 116561924366530) (lf 1117024661198012528) (lf 116561924366530) (lf 116561924366530)) (node (lf 16175177961) (lf 138004279754772) (lf 16175177961) (lf 16175177961)) (node (lf 954857688062918700) (lf 5682263784414951669772) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 4630585349) (lf 1080980467862077524) (lf 8191291198819703324692) (lf 4630585349)) (node (lf 774711505958748292) (lf 7822284272944942678060) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 16040730831) (lf 8486457149184428113996) (lf 16040730831) (lf 16040730831)) (node (lf 3260681) (lf 1103500667102363686) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 774704904525938716) (lf 7674584212968361459744) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 7822284277342989189172) (lf 3154468903) (lf 3154468903)) (node (lf 6510288983) (lf 16107044950) (lf 6510288983) (lf 6510288983)) (node (lf 3244351) (lf 134705745363024) (lf 3244351) (lf 3244351))) (node (node (lf 10256777031044682629126) (lf 9150593952646429409308) (lf 7969930293024530235454) (lf 10256777031044682629126)) (node (lf 94905178124558541550600218) (lf 1008911881861857344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131407143297191) (lf 1130517864806744072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 7674584199774221926408) (lf 3359091) (lf 3359091))) (node (node (lf 12819112095) (lf 9150503887250951602216) (lf 12819112095) (lf 12819112095)) (node (lf 5973270597) (lf 116554004594746) (lf 5973270597) (lf 5973270597)) (node (lf 2023669) (lf 1130525562327777302) (lf 2023669) (lf 2023669)) (node (lf 954862086377865268) (lf 7674521151578461880332) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 13221798021) (lf 7114276871) (lf 7231871356900223533078) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901350691461298487312) (lf 9150621000632472748108) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227925) (lf 1130525563669954602) (lf 3227925) (lf 3227925))) (node (node (lf 5435957257) (lf 98966515908636) (lf 7674593222366639472676) (lf 5435957257)) (node (lf 105564660367504) (lf 112162266251316) (lf 105564660367504) (lf 105564660367504)) (node (lf 53332690034775) (lf 1035951066711900256) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244363) (lf 138004683096174) (lf 3244363) (lf 3244363))) (node (node (lf 972865490509791368) (lf 7084324435803647606824) (lf 7969930297422576746566) (lf 972865490509791368)) (node (lf 1432179320012783646) (lf 1008922876978135124) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1117024664621465768) (lf 738667312957390860) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473789) (lf 7674611221371986198536) (lf 3473789) (lf 3473789))) (node (node (lf 10625756967207516225552) (lf 92366091010088) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979623499) (lf 15033172026) (lf 58829979623499) (lf 58829979623499)) (node (lf 991349) (lf 1130525562596212762) (lf 991349) (lf 991349)) (node (lf 105565331185728) (lf 7453205258689818394636) (lf 105565331185728) (lf 105565331185728)))) (node (node (node (lf 756683911430455428) (lf 136348502524004) (lf 1044949472826228758) (lf 756683911430455428)) (node (lf 128104447385737) (lf 1035922479141126188) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 1103496271069052996) (lf 3244321) (lf 3244321))) (node (node (lf 5570256915) (lf 85768618328092) (lf 8191291207615796346916) (lf 5570256915)) (node (lf 3557072917) (lf 12080332852) (lf 3557072917) (lf 3557072917)) (node (lf 1585320401457315872) (lf 9150666050922397696102) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 1044916486537379848) (lf 3424599) (lf 3424599))) (node (node (lf 86871888846986) (lf 8855247895680004816936) (lf 1044957173836922968) (lf 86871888846986)) (node (lf 13624713411) (lf 136351656640602) (lf 13624713411) (lf 13624713411)) (node (lf 13503521126143398363182) (lf 1130534357749841932) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 100066833522728) (lf 8191246156226359771144) (lf 100066833522728) (lf 100066833522728))) (node (node (lf 2617548835) (lf 136350717116456) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 112163071557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147481) (lf 1130517866417356832) (lf 8121147481) (lf 8121147481)) (node (lf 123151745236999) (lf 7674755338759085572108) (lf 123151745236999) (lf 123151745236999)))))) (node (node (node (node (node (lf 548869) (lf 9329000506) (lf 1071984264059142156) (lf 548869)) (node (lf 12013838499) (lf 810742496698466348) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323595) (lf 8855392024062220468288) (lf 130306155323595) (lf 130306155323595)) (node (lf 1121531563521933528) (lf 138004279853088) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 614411) (lf 1080990363735162982) (lf 6051252716781923729434) (lf 614411)) (node (lf 58827026571307) (lf 1116987273641803820) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308436063486623812) (lf 9150621005030519259220) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162407) (lf 134705745264708) (lf 3162407) (lf 3162407))) (node (node (lf 14161207443) (lf 7822284264148849655836) (lf 1044957170347261988) (lf 14161207443)) (node (lf 1098977826827436180) (lf 123157382692916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622460577) (lf 16643981418) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277151) (lf 7231799291609604079624) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 918834390816620584) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 15033876576) (lf 15235342531) (lf 15235342531)) (node (lf 131957436235982) (lf 1130494775867523092) (lf 131957436235982) (lf 131957436235982)) (node (lf 92368037249064) (lf 7969930263337716285448) (lf 92368037249064) (lf 92368037249064)))) (node (node (node (lf 1204363) (lf 12886007872) (lf 1044923084412551188) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 12215222316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6376005711) (lf 1035933474257403968) (lf 6376005711) (lf 6376005711)) (node (lf 3260675) (lf 138004279885860) (lf 3260675) (lf 3260675))) (node (node (lf 6346382602072256233604) (lf 756690506016423964) (lf 8191237158922709663770) (lf 6346382602072256233604)) (node (lf 33538124898341) (lf 12215287860) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232641470487) (lf 1117015860944044118) (lf 52232641470487) (lf 52232641470487)) (node (lf 3391797) (lf 1103512763877933126) (lf 3391797) (lf 3391797))) (node (node (lf 14295408773) (lf 85768618557468) (lf 7674728333653995716650) (lf 14295408773)) (node (lf 8120705065) (lf 12214517818) (lf 8120705065) (lf 8120705065)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 6051252706886319079432) (lf 3457383) (lf 3457383))) (node (node (lf 2214846487) (lf 7822284270745919422504) (lf 2214846487) (lf 2214846487)) (node (lf 116561924366468) (lf 1008911876090232890) (lf 116561924366468) (lf 116561924366468)) (node (lf 1007735) (lf 1130493676490096662) (lf 1007735) (lf 1007735)) (node (lf 1080958477897957420) (lf 7010429357724455305228) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 4630683653) (lf 123151745466379) (lf 1071984264596013076) (lf 4630683653)) (node (lf 10846892702916925472774) (lf 8486367059599694495788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040714439) (lf 1117004865827684428) (lf 16040714439) (lf 16040714439)) (node (lf 3260685) (lf 1130534359494672422) (lf 3260685) (lf 3260685))) (node (node (lf 1302667) (lf 810733698726395932) (lf 7305793446681575456800) (lf 1302667)) (node (lf 7449600047) (lf 8486367063997741006900) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 126450951569498) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 1130525566756962392) (lf 3547567) (lf 3547567))) (node (node (lf 10805764245) (lf 10469802012) (lf 1044943978355015748) (lf 10805764245)) (node (lf 4362575925) (lf 12886392896) (lf 4362575925) (lf 4362575925)) (node (lf 9076843046387410583718) (lf 138004279656456) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408249) (lf 6272640657369000624136) (lf 3408249) (lf 3408249))) (node (node (lf 12819095703) (lf 954855487093506088) (lf 12819095703) (lf 12819095703)) (node (lf 5973352517) (lf 123151745466426) (lf 5973352517) (lf 5973352517)) (node (lf 2023651) (lf 1130491477735243802) (lf 2023651) (lf 2023651)) (node (lf 98965107015732) (lf 6272586616372495335436) (lf 98965107015732) (lf 98965107015732)))) (node (node (node (lf 581639) (lf 1138778) (lf 7453367393773962166294) (lf 581639)) (node (lf 22542605918217) (lf 94564711579692) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178579089) (lf 116554944135252) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293463) (lf 1103490773108179006) (lf 3293463) (lf 3293463))) (node (node (lf 14026940557) (lf 100066027814940) (lf 7674728330355460833316) (lf 14026940557)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 15034212558) (lf 9150666047623862812768) (lf 15034212558) (lf 15034212558)) (node (lf 3539277) (lf 6051162634893771505672) (lf 3539277) (lf 3539277))) (node (node (lf 1269787) (lf 9150359772062875484200) (lf 8781623065464292442182) (lf 1269787)) (node (lf 1581121) (lf 14228570196) (lf 1581121) (lf 1581121)) (node (lf 13355992209000575549482) (lf 1103489670241091596) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 756690508365234204) (lf 7674701293364533772296) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 15100813471) (lf 9150593959243499175976) (lf 15100813471) (lf 15100813471)) (node (lf 99740291233317385855918090) (lf 15435874362) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 1103473178908606496) (lf 2007253) (lf 2007253)) (node (lf 12214952026) (lf 7231862344203410636812) (lf 12214952026) (lf 12214952026))))) (node (node (node (node (lf 286739) (lf 1105978) (lf 6272586620770541846548) (lf 286739)) (node (lf 15235080355) (lf 8486313016404165951532) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323589) (lf 105559827857472) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007707) (lf 1103486373316771876) (lf 1007707) (lf 1007707))) (node (node (lf 1663115) (lf 1117024658043895920) (lf 7231844337501482516506) (lf 1663115)) (node (lf 58827831894059) (lf 100067638198324) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308436063486509076) (lf 9150666041026793046100) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3309863) (lf 1130534361507938372) (lf 3309863) (lf 3309863))) (node (node (lf 46731190509587) (lf 8486367050803601473564) (lf 7674728331454972461094) (lf 46731190509587)) (node (lf 100617327796375) (lf 12080414772) (lf 100617327796375) (lf 100617327796375)) (node (lf 1013431976446263456) (lf 138000118751274) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440993) (lf 8191029983444245594120) (lf 3440993) (lf 3440993))) (node (node (lf 10478020867438799912972) (lf 100066833236008) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55531042021443) (lf 1491044) (lf 55531042021443) (lf 55531042021443)) (node (lf 24696987758) (lf 1103490770289606676) (lf 24696987758) (lf 24696987758)) (node (lf 1080956278606266408) (lf 8191327221019652587528) (lf 1080956278606266408) (lf 1080956278606266408)))) (node (node (node (lf 1597587) (lf 13691347020) (lf 7305793440084505690132) (lf 1597587)) (node (lf 99517413499043) (lf 94564711350316) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 126456722931776) (lf 7449731147) (lf 7449731147)) (node (lf 3416479) (lf 1103489671985922086) (lf 3416479) (lf 3416479))) (node (node (lf 7527046286980775231620) (lf 6641602571436743295004) (lf 8191246166121964421146) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 98961818337332) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215151174) (lf 136347495727190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211577) (lf 1130525565817438282) (lf 3211577) (lf 3211577))) (node (node (lf 117110136348821) (lf 1008892084881145884) (lf 8191291210914331230250) (lf 117110136348821)) (node (lf 171531867521064) (lf 126456051843130) (lf 171531867521064) (lf 171531867521064)) (node (lf 128108608643271) (lf 1103489669972656136) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309935) (lf 7674566185375712411656) (lf 3309935) (lf 3309935))) (node (node (lf 4228112411) (lf 8486367057400671240232) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 1080969471201902650) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007715) (lf 882787998591647766) (lf 1007715) (lf 1007715)) (node (lf 11543830572) (lf 7674512144379207122956) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 11074084997) (lf 131950455947350) (lf 1044919786011836438) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 105564659515436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223439) (lf 1117004865827717196) (lf 6510223439) (lf 6510223439)) (node (lf 3211535) (lf 1103490771766001706) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 810733700605444124) (lf 8191291205416773091360) (lf 1695903)) (node (lf 12953428113) (lf 105565196386356) (lf 12953428113) (lf 12953428113)) (node (lf 16711885013) (lf 1117024657037197402) (lf 16711885013) (lf 16711885013)) (node (lf 3260743) (lf 1103512765085892696) (lf 3260743) (lf 3260743))) (node (node (lf 14563942551) (lf 1116978477548781596) (lf 8191291225207982391364) (lf 14563942551)) (node (lf 4094074909) (lf 1008918478931624012) (lf 4094074909) (lf 4094074909)) (node (lf 132506789404841) (lf 1103463281961631756) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506553) (lf 7674593206973476683784) (lf 3506553) (lf 3506553))) (node (node (lf 1318945) (lf 1008898681950879784) (lf 1318945) (lf 1318945)) (node (lf 1477229061658427460) (lf 123151745499194) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2056403) (lf 1130507970409906202) (lf 2056403) (lf 2056403)) (node (lf 1116991672963498036) (lf 8191048000041778364428) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 1630343) (lf 1080987064931844192) (lf 1044942875756363798) (lf 1630343)) (node (lf 11342766245) (lf 94565114265644) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069898670224) (lf 14227783764) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3244315) (lf 1130522266477199422) (lf 3244315) (lf 3244315))) (node (node (lf 1319057) (lf 100066027978780) (lf 8781532974780047196196) (lf 1319057)) (node (lf 12148170899) (lf 1008905279020646452) (lf 12148170899) (lf 12148170899)) (node (lf 14966964382) (lf 15435874404) (lf 14966964382) (lf 14966964382)) (node (lf 3391829) (lf 7674476113383164837896) (lf 3391829) (lf 3391829))) (node (node (lf 50031738740763) (lf 7527082322370501181480) (lf 1044949476315889738) (lf 50031738740763)) (node (lf 12953575585) (lf 131953610063958) (lf 12953575585) (lf 12953575585)) (node (lf 15906480301) (lf 1130514566540247052) (lf 15906480301) (lf 15906480301)) (node (lf 1035913685531148316) (lf 7674728314962298044424) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 106113677893777) (lf 11275108392) (lf 106113677893777) (lf 106113677893777)) (node (lf 927853687049044106) (lf 16107044922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 1130507970812559392) (lf 8121147479) (lf 8121147479)) (node (lf 12214952042) (lf 1044925282898968588) (lf 12214952042) (lf 12214952042))))) (node (node (node (node (lf 1106053) (lf 105562176667712) (lf 1044919785877618708) (lf 1106053)) (node (lf 1351717) (lf 100067101327404) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697860) (lf 1116998268757917760) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056429) (lf 1103490771363348516) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 6641584557038233780252) (lf 7969732114849716273178) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 100067638427700) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1098997070630109332) (lf 6711623766) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195179) (lf 1130517868967493702) (lf 3195179) (lf 3195179))) (node (node (lf 10537312403) (lf 8486421093999130017820) (lf 1044946175365038118) (lf 10537312403)) (node (lf 1107989974220161190) (lf 1116991671688314932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181492323) (lf 1130480481410842632) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 6125012661583527231496) (lf 3375461) (lf 3375461))) (node (node (lf 88521223348365) (lf 864783491727310888) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 131953610063978) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192074449) (lf 1130517865612050452) (lf 132507192074449) (lf 132507192074449)) (node (lf 11275427880) (lf 8781650052977196253192) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 872488965) (lf 116557293060180) (lf 7969885233938512265236) (lf 872488965)) (node (lf 99517413499013) (lf 1116987273641410604) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027448523) (lf 9150666030031676768320) (lf 14027448523) (lf 14027448523)) (node (lf 3178761) (lf 1130514568285077542) (lf 3178761) (lf 3178761))) (node (node (lf 385035) (lf 7822194192156302082076) (lf 1044953871141240858) (lf 385035)) (node (lf 15906218149) (lf 1116991671687921716) (lf 15906218149) (lf 15906218149)) (node (lf 53332287348821) (lf 136347495776342) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359035) (lf 1103500669920936016) (lf 3359035) (lf 3359035))) (node (node (lf 10256777031044682629126) (lf 10469720092) (lf 8781650071668893925418) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 954868686333313088) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805324288167) (lf 1103492968507588616) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457393) (lf 7231862342004387381256) (lf 3457393) (lf 3457393))) (node (node (lf 6375858207) (lf 918826689000734760) (lf 6375858207) (lf 6375858207)) (node (lf 126457663250566) (lf 112157300195386) (lf 126457663250566) (lf 126457663250566)) (node (lf 811059) (lf 1130514567211335702) (lf 811059) (lf 811059)) (node (lf 98965375107124) (lf 8781316788803793485836) (lf 98965375107124) (lf 98965375107124)))) (node (node (node (lf 13221601413) (lf 1106006) (lf 7674584207470803320854) (lf 13221601413)) (node (lf 127005875298467) (lf 918828888695078956) (lf 127005875298467) (lf 127005875298467)) (node (lf 7584096337) (lf 1035940071327170636) (lf 7584096337) (lf 7584096337)) (node (lf 3326223) (lf 1130517867088445482) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 8486313007608072929308) (lf 6272640672762163413028) (lf 2214731789)) (node (lf 16174817449) (lf 8486421107193269551156) (lf 16174817449) (lf 16174817449)) (node (lf 12765696389844703002698) (lf 1080987063388242016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457353) (lf 1130534363252768862) (lf 3457353) (lf 3457353))) (node (node (lf 14563844233) (lf 136349911810076) (lf 1044957172494745668) (lf 14563844233)) (node (lf 11732417495893935505438) (lf 13691699276) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117024664621465768) (lf 1130488178260787212) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391869) (lf 8781397851398063046664) (lf 3391869) (lf 3391869))) (node (node (lf 10625756950164884652048) (lf 1116985074618384424) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50033081294923) (lf 737338) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 1130514567479771162) (lf 1728691) (lf 1728691)) (node (lf 12080734260) (lf 7010483400919983849484) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 9740061023700435124228) (lf 15033524320) (lf 7674755344256643710998) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 8486511174787770613804) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107603027) (lf 1008922871877861460) (lf 6107603027) (lf 6107603027)) (node (lf 3522845) (lf 1103490773510832196) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 954848888547131420) (lf 7969903257133114802212) (lf 1543675923)) (node (lf 3557187621) (lf 1116991671688151092) (lf 3557187621) (lf 3557187621)) (node (lf 53332689952801) (lf 16643981412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 7231790284410349322248) (lf 3539285) (lf 3539285))) (node (node (lf 85232590957989897477251082) (lf 8264952085320225423400) (lf 1044957173300052048) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 126456051843162) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929871) (lf 1130525561656688652) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116978478555529244) (lf 7453376393276635529224) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 15101075617) (lf 11275157544) (lf 15101075617) (lf 15101075617)) (node (lf 1679437) (lf 8486421113790339317824) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 1130514567882424352) (lf 16577781943) (lf 16577781943)) (node (lf 1491083) (lf 7674728317161321299980) (lf 1491083) (lf 1491083))))) (node (node (node (node (lf 1597573) (lf 105562176782400) (lf 7010483405318030360596) (lf 1597573)) (node (lf 55528894308389) (lf 100067101671468) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062963875027648652) (lf 8486511185782886891584) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3195139) (lf 1130517866685792292) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 7527028272577902870556) (lf 1044928582373425178) (lf 95118293049477)) (node (lf 11544125578) (lf 1035927981933772852) (lf 11544125578) (lf 11544125578)) (node (lf 52232775721031) (lf 737366) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375405) (lf 1130522267014070342) (lf 3375405) (lf 3375405))) (node (node (lf 10537312389) (lf 954848888681562140) (lf 1044953871946547238) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603345245797105732) (lf 1130491476527284232) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3506533) (lf 7969687068957837836296) (lf 3506533) (lf 3506533))) (node (node (lf 86321998758028) (lf 92366090747944) (lf 86321998758028) (lf 86321998758028)) (node (lf 954875284410613892) (lf 16107618416) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177937) (lf 1130534358286712852) (lf 16175177937) (lf 16175177937)) (node (lf 94564040146951) (lf 5903624713299868942348) (lf 94564040146951) (lf 94564040146951)))) (node (node (node (lf 1409392645) (lf 1117009264881107028) (lf 1044949472692011028) (lf 1409392645)) (node (lf 810740302977712260) (lf 864785692227010604) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893198023) (lf 8855392030659290234956) (lf 13893198023) (lf 13893198023)) (node (lf 3293449) (lf 1130522264866586662) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 8486276978811053899804) (lf 1044925284241145888) (lf 1187979)) (node (lf 4228243499) (lf 864790090273521716) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 16643981398) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277119) (lf 127557308473424) (lf 3277119) (lf 3277119))) (node (node (lf 12282159251) (lf 123155772080156) (lf 1044953873557159998) (lf 12282159251)) (node (lf 4362575931) (lf 105565330899008) (lf 4362575931) (lf 4362575931)) (node (lf 135805189808295) (lf 1103500665089097736) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 7969732104954111623176) (lf 3391859) (lf 3391859))) (node (node (lf 14966595743) (lf 112161460944936) (lf 14966595743) (lf 14966595743)) (node (lf 4765294601) (lf 116555346772026) (lf 4765294601) (lf 4765294601)) (node (lf 2056437) (lf 134705744887830) (lf 2056437) (lf 2056437)) (node (lf 98965106901044) (lf 1044917586317459468) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 7231862348606289805445) (lf 9329000538) (lf 7674593214670058078230) (lf 7231862348606289805445)) (node (lf 1035927981128999046) (lf 954857684774584364) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 123709085573325) (lf 9150666036628746534988) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162391) (lf 134705745051690) (lf 3162391) (lf 3162391))) (node (node (lf 5436088337) (lf 100066027585564) (lf 8191102056431446442020) (lf 5436088337)) (node (lf 131954281644200) (lf 954862082821095476) (lf 131954281644200) (lf 131954281644200)) (node (lf 53332690001951) (lf 9150621011627589025888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260747) (lf 5460866824533992112136) (lf 3260747) (lf 3260747))) (node (node (lf 118757994446996) (lf 774711500656181288) (lf 8191291226307494019142) (lf 118757994446996)) (node (lf 106115691372703) (lf 116560447176788) (lf 106115691372703) (lf 106115691372703)) (node (lf 136355549880488) (lf 1130493675819008012) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506557) (lf 7969759126551875895304) (lf 3506557) (lf 3506557))) (node (node (lf 10625756967207516209168) (lf 11275026472) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 58829979639883) (lf 131948912345146) (lf 58829979639883) (lf 58829979639883)) (node (lf 958565) (lf 138004279803930) (lf 958565) (lf 958565)) (node (lf 112162400985164) (lf 7674566187574735667212) (lf 112162400985164) (lf 112162400985164)))) (node (node (node (lf 1138699) (lf 1106020) (lf 8781587010278994346006) (lf 1138699)) (node (lf 15637749897) (lf 1116987273641754668) (lf 15637749897) (lf 15637749897)) (node (lf 116562394103954) (lf 1080980466318475348) (lf 116562394103954) (lf 116562394103954)) (node (lf 3277089) (lf 1130517868833275972) (lf 3277089) (lf 3277089))) (node (node (lf 10134659219) (lf 85769020981276) (lf 1044949473765752868) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1008905279289163828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585320401054597152) (lf 131956831289446) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490135) (lf 5682272789415183171592) (lf 3490135) (lf 3490135))) (node (node (lf 85772310036618) (lf 9150395800859894513704) (lf 1071984269159415896) (lf 85772310036618)) (node (lf 14161584323) (lf 1491034) (lf 14161584323) (lf 14161584323)) (node (lf 132507192058063) (lf 1130485979774369812) (lf 132507192058063) (lf 132507192058063)) (node (lf 954855489039663144) (lf 1044943974328483848) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 2885984291) (lf 819754099771080748) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 954868679890862144) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264583256) (lf 1103500666699710496) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 123154362794042) (lf 8191291194421656813580) (lf 123154362794042) (lf 123154362794042)))))))
set_option maxRecDepth 524288 in
private def p37382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38246be82a506c60d9c0008183030e48e46f0400181ae488c04081d50cf219ec30e86210cbe190c04a8001000600fc01b81351b3e352c0a48dc2a4931d4c33652479afa0a4436f8e0901ae488c04082a5055e0a8c714802d006201043d78de1030e0254320861d0cd6491c1b180cf0396071c1fa8ed71b863ad407d84d502e9491e3d78e2905221b7c15283671afa010470480d7244602046f08187012a190c310867b03a948ee14880c3059e0d8a148c6df052148968e4840b08123aa474783bb1d851b263a886c8a3ff1d4c32746df837a4892338c4ab19710a4614892371cc60214704922323fe030c06381cb038e070c76b8dc31bc2485c90d80fb2476035c06d80df1afa352c761804b01560fdc20484111d6a3a3c26a837702ea0f8c338872d0dbd48ee031808514ca02f4142828717d548a633c81d694cb03ec0318a64a3ff382491d91fea43b48a432a51ffa46e398c1b291ff0622391c15e820100ca3824911921d01a60d8c1b381d501d619e46a5861d04d21a1c123521da46e398c148876b06ca47fc1888e47057a019470492232466021490e92448ed70224045819d0ee20a2c3b5524586c603441b3842103aa490e05e9241917219e290ed1ff1c12035c06d8d7d1a960224025921d014e48fe0a4819aa3ff0d947049223246617442e28dc300c60c6c1b1836723fe04d432f861d0cf248ec0ea80d301ae036c6be8d4b04e648f6025807ca477060c91c8de12436061c0728d7ca473022c0be521ba436061c0448d7ca46717442e2806b00da0c6c90952318c3a18dc03b4a6f81f602f4532c64d0c9e194430e86210c4a19e4336866303ae05d426e81368f5f070c8fe47ad8cca1e8e396868c8f4304d403b879f8cbe196e3a886368c531d4c32d42918c520a441318a810ba217142df83650f3e0c0c1828059047a080c723831b04d205246a5479f84c608ec50a821f1c5118a63d7862885231eb4314829106c518a63d1879f244e48dc73180c30396071c0e181bd1dae370c6f080fb0c523ad48e48a6485231eb43d19231243a378491b8e63145a29bc14782910f421e7c913808506ca48cc1888ed71c8e485c12386890d161884312866d0db6194405e80d301a20dbc70480d701b6037c90d8d7d1a963b0c0ba804b086e00440558eb507ee0f8a918c9690ba217141b2923d0635299675484ab14c91eb63d687af06c51ec63b1873c8f5f072c0e381c31dae370c6f084d51d6a472491c8ea88f5b48dc7318a3915120a3c14887b10f5a1ebc4b49227010a17442e282d506de382491d836501a2108491e8e470636091c90e868b1bc2189432880bd01be3b0c919843724623b5a91ec2751db948ee1af8a26a47312ac5355237811a0a7a919c08500d625a41b283111c8e019410082bd048e1a2c3128651244e0b541b78e0924660344210843b017a48d606f8ec2a4673824044808b1afa06746f081870ed148c626a8eb4a45f10241f851ff81ea03ec8ff51bb811e46ea916c063026948ae17e8045044948a6123862d8c5a1a3a394c7590e51090e34780bd0c5a195211dc23b003a090a913d2231c12068c912c36f06c5488e0d181a5034e37846e192218116487290fc201048d4876081818091731d4432646299bc2382490d9217010613545378a2d051e22e40ba819d033619b433880530156188431483f70c9e1b7c1f180bd06ee037c74784111d85486e0c18185030e367c6be921980a6029a90bc431085a485675491c91d69484e0658364a423030c1b2520f80da48361018258a41701a4903520980da080c12d47378b1e18c63188736a40f03ac03e520580a201f2901c5cd0b8a09542a1520180a246a28ffcde123fb022c0c051fb8ba2171418d51f98992115c387420f841a083c2ec51f7899e4762319c6330e9d47d62f3861aa3e717b42ff418d82da06328f8c5ff0bba47be3178746a3db07a40d046a78eb21a9a8f5c12123c717a48f146358c6a47a63aa8614a3cf1d5c27d51e58be20eac25751e385d60c128f0c5f523b1477e27e87578e1a18be31787570c29081e1038032a3bb07a48edc123033547662f286048de31d2c37851d78bca15342f986028e031d8c38051d581de0b728e9c4af23a31bb437cc7630df11aa63a586a8a39f0b6c06851cd83de02740ce470f8bfe13ec238c7490e961c3a234c469018a11c28e5c5e1097211d4243429d811a081414e51c9811e10fc1c183f4a38f17a418146bb8ea21aea8e2c3c11efd470e36791c18e5a19928dfc0c9019a00ca8dec5df0a4a082630a871b0e961d6a103c207041217628ddc44107e946e62d191b7889203428dac5f30c0d46ce211845c8c13179430445058a0a46c621d846ea35f01a4075827900f946b6034827d00f946ae07782e289d334e426a8d4287db023c1be83ec89cf13a406784e6a35301a4076807ca34f06fc28291a5887613aa8d1c06908720eca1f6c405086e0fb28d0c4390761467e30783dd09ae1854380919d8ec61d5214dc20b0535466e3a387198eb21c628ccc60f0d430aac30a86a10e721d728cbc56f0c3546562eb85c904aa0c6a8c9c5d70b9207040e18318a32311ec23e8032a31f15dc2bc80bca31b183c26e847909ad462e26084c91819462626084c916d5461e8c38327131a12fc4c55187967212fc59e45ff8bba17fa8c2c45308ae314a8c1c3ab079d) (ReplayFast.packedGroup 6 0xc8419293152632066c17e8dc9253a4c6e96c8950a53b022407282b525394c662e885c5029e4c5e36f8318a62b04342df85c50b9e125c3028c8b186604444a7931383d6066a988c10d0ba216fc1828b18a61f07dc288469d84160a8a315c69d002a1c24315530d8036012c0d0817ea617054c1b85309828e0dc2983c59b0b094c162b9854a8c6718cc37a5303818606e416e82b503411c0e3ac87028e931d2c3a452fb8caa02f2977cdcf244236b2975c28513ed1bbe3ac86ee9a170fd47354a89854639223aac065243e091c93f8dcc850b0a1468585d10b8a2a24164836106c6070c0e387550635342e2e885c525de2e6c18b875584ea377a35bc255062d1a7e2a18547088e1612142cbeb0b7e174414286b70ec61a7c97d875525b60c1404581c302fa4b6c1a186df0342024458c8cf304420ab23aac2850d6e1d8c3aa83431a164baa97dd2fb25de373a980ce6b085e39d297fc08b053d4bf60e18364850b4bec14252efa4424bba97dd2fb17364bf41a985d10b8a09bc18b52fd8ba237248e38b19044233ca97dd22106a64bba97cc1b9248d4bbe2e885c5067b0c645cd4285868616fc2e885c50c160cec19e82e9050a2e6c58c830506064bbc96d92f7a4420c62977c5d10b8a373c13c8d1d25de0d8c0e3826f06354bd615482791c2148860e09220a5e3022c97852f3811600dc01c8d651b164bc6080819502fd4bbe030836706de371c06d83290d6a1acc384872d0c7e1a3403b921f0076372c1378dc8a5db07ac0d048b981c622e231ac6350d6d4bae3058614a5d310f42cb8584a5cf37342b18dd6a5cb13a468e52e3951229cc5358a5d09560f7474852e1887a034296fc3c31cad4b761bc8014a57f10c421692be928303844a052db82021eba90cc0c3018e486296cd2d925b6354c0c28d56a5b7062c0c38d80a5b3360c6e381891ab14b5e6fb81a71b6d4abe9578da1034a369296ac1a31bda06940d38dcd244236aa969c13501f603dc6c051ff817a47fc34b46958ea21a52968ce5323923942967c3f125620fdc966c037012d4b2e1008529049d4b26032921f049a14a472852c78e861a2a962c1351b554b0e33e863b8e8618ea960cd39239234d203fc07f010602146e58e2b038649d295fce37239238d295ec063017a496409e52b581ea03ec95a52bb85162cca95cc5291d494ade1be841ea56b1ebc6e552b3819e0d92958c08f23920fc46b684091d2d4abe0d381ad1b8d4ab62508c98a55717442e281bd06360d92954ce370a523a42953c7530c854a961e18e3aa547372c6eb8529239237528cec5bb0c2a467439e52a19d2e4a4475d47b18b761ec438b529f841214823adc75b0c294a7602a80a6a53748fc4a05299810a0194100927d052a1a2494bc7530d2d4a560a68d38a4ab4954345529380ca49f2948c44509dd4a3e1c991bca51b06940c380bd012e4a2e32687510c812506044804b014d22fe45f88d70442250291fc14d247d4a26025804d033d4a1e72b83c102a2396a917c437245d4a1621784331d21189631292838ca202f2940c06500ce38d293fc1fb054549f61008248a45f0224917527ba4f2091a913d2270d1949e634680fb244d49de1bc84ab075949d68fe802d054549ce2b1837909aa0fa2938d1c91d4149be031925ea4db03d407d87af1b9949ae6ea91c91bad49a603b8003026946b602791aca4cf03ec92f52658cc604d2931c08f086e0342930d2590179497e91d80bca4bb1d0c331525b80da01f292cc66324ab1d0c328523b8ca6489e8e08134a447488c6ee81b51b41488e0d681b11b7938562b18db694df020c0428dcc917302240cb92188d0f018c17e8329026a1ab4340c7510cbd18860318a6e8c3b018c01d80db052301dc05e88b90c6d00d670a8d23077e3862000d1fb00da00040448291244e00d41b083650592033c0e581c304b23b5c6f0803107ea3ad426a89de806b489c8fd86df1c12488c3438e290622370c031923b026a197c30e8637006a09cc6a5803b01b601da01ac291054a00043438e290562398c0ff91fb244e0c446e180630dbe3824911923b026a197c30e8681006a1984310861f010a022492a8ec324ae496401d91a91a95496600a837307e63ad41bb83a11d1d00d601a8053044a0bf46cf525783fe021420884091d1e3ad40248377002949568fd83111b86018c36f8e09244648ec09a86630c4a1944913829100020ac47318085089a037c92a836706c6072c76b850d242e13dc05e89e5051e267292ad1fb0dbe382491183111b86018c91d81350cbe187433c80df03ba13c427b84e71dad494e1b381d4a47703d407d87af1bc1489e34391fb00da38a4000923b04c609ac91e8d4aa3f71a1c7148e4704ca489c3438e291c8e07f40328001011248ec14882b11cc6021415e91fb24a6091c34587432466194406884210179494e14880010562398c15e808500ca072c76b9217249f02f432886250d16487a8fdc29100021b7c704923b01b6037c6a58ec300d2012c92781c723f60d84928c2c900f9493e1b182c923511a1e00082b50521196e32d8686a49b05246cf524b835a04d2923c193247129963a8868680032994063800094cb35f436f8e0901ae02049238e630002072c0e381c31dae370c6f0819d030e03ec03192172446299405e81350cc218843368173051e2542000c2910dbe)) (q (ReplayFast.packedGroup 6 0xafc1608e691cea14f41db5387a67649a40dc81c50386068c0308e711c06397406d8085057e4e1c05e864d0ca21d443a186790cc60da49ab5387838a033c0639383270b3abc8e483f51d420df41df8e84a707033c215842f1d423b5c9c0c53d0b114dfe9a28d60a6f3002c95f9269038638b497c8167262a068c0678061010a0afc05e86510e861b349bc8e370ac6391c2c4852724ee38d42988e44a6fb00dc01c8d6125e2361a9bcc00b019e031c8e483f51c6a0df41df8e30a6db10d4218921726074c0c2c45367858e398a9b1c563260e38229aec0cf018e01c470d91c907ea0df401a534989562f32981c53d048a3a92934c00b02ce4c549108da9267636ac95d8db70ac649a46e152bb819e031c8e483f51b6a49fe1be83bf1b6149a61228dc0a44f068c061857d06b6162c1edc36705c9091606785330b11002e0b39315037207140e192210346031c03085d10b8a091418f800b1b4a36b46de80db05864d649ae9303017a3554326864f0ca200dc3a887530e86190430f868b244e099c6d393391b5608041ed817f03064aec04a5227818e487c123927f1b55463e063921f048e49fc6f647a180c218fc384868f048e003c00287a0801707140d180c700c24d8c9b382c3231e002c31f87090d1e487c123927f1cb918fe030863f0cce49a28c7d36326ce0b0c0dc81a300c2036c06a8d5925e24d146c18ded01ee489c90f400ba6c64d9c16181a3019e01848c7872d0ca61a34123824d00164d229b4c435242d463e9b19367058648840e185d10b8a091418f8167262a06e40d180cf00c24da49b989950fea4db41668585173e38242ba918f26ef4954126536d96664bfc513828b1bd94da691081c30ba21714122831f16fd4d9e91081c30ba21714122831f0372071403092f31bde39c406d80770c7a1cb49b98b7ea6c7059c98a81c304c6099c9b393691c224d8c73953698186098c9b382e50372099c9b69221038617442e28245063e059c98a81c50346033c0309369010a08049aa872d16fe4df42b1937926ee4c64711537d837207149bd93731dae166476a537b9c0e1664704537980c206e4131826726da059c98a80cf0346071491081c30ba21714122831f01864d9c172936926aa1cb41008085018e185c2b193771d5e3b541f883f50b424ada9bbc2c32442070c2e885c5048a0c7c0dc81a300c210d405e8b7f0ca21d0c345824f0a524dcc9bacdf7239237d29b9c67f0cca068c0638061026a04ec07a84dd02fe060c0eb5369a6de4da499c8e5d26ee39829b4ce231c4e16849ba8e1ea6cf06e4131826726da48840e185d10b8a091418f81c50346033c063806106ce4d9c161936926de4dcc7068e23268a0a8c6af81fb269702049a5835aa6e706e40e293391cba39849b993778b42395c9bac50d09ee2e1a9b9d3390346033c06182e10b0a0ad47318d63086a020405e835b0ca64dc639686bea6df37b499c8de4a6db030c06d80d501ba37947038d591bfa0ad49b5c5a105c14da61618167262a07140d180cf00c24d5439686bf06b54d5e0d180c700c24d5a9b3c167262a06e40e281c30346033c06380611bde384406d93391c924d5439686650cfe4d5e09a81d501ea4d5a9b2c4f7248302f492081dca6c74ce472480cf0186031c30b82e5263216642d08e750ac639ac9b0c3f1256e0fd29afc2a505b90f6e91081b91b4a033c063802f01ea04041fa80151afe36dc1ed818b012d4c0e91081c51b7a4d640e18dad058606e46d280db034601849ae80bd0c9a1d4433c863725e235fc01c807704c6099c6d3930325394d7604280811b564d6e9a28d54a6b310b42188db7239236d29abc18302fd4c0e0c181b92442068c6d38da524a64c0a9aac2bd04020214329868d017a093c293857b0b12485c76b535381f606b4042833702e64d46997934fa4ba19ba9a6c5990b014d2e35e86c10e861c243458655049e4d2605e8527086a162490b5347a68e378299cc20526714d1e19b8e628da31b0c368534581120ac414f53438b3216129a0d28b01794cfe32780bca5f3036c06a8de925f2358299ec0f901ee372c9108da8a5a74b4c09a808b01ea05fa99dc08d0d394ce604682af05414cde96181d48d3f17342e2869ea66b0cdc0b94d85806e00e46c2929d1aa54cce06182dca66318ec322532f81f604d2996c33705254cae23c84dd09b14c9e2bf85cd0b8a185c993417d81160b7406180e502fa4c5e8fe810103414c563389221173617442e2931726294ca6045801b00b201540bf818103720682993c5410872168a992c61705460aea98acb9b0ce201c4988d2210ba217140ad92db06314bae03080db034e075409a8d81a4ba19f2338d3111b024bac1318671240f01a402692068ce32e6c97582631a3a4c5436f923304d609a46e48dcb1bbe080c188825b1b4214e46ea8163264a19c46ee532589ce14041e18dd8a63f139c6ee5315973617442e28319262a4c449848d808dd717442e283168c971bac361864aa62b4c545cd92eb04c64c7c1b180cb0186071c17282630ba2171418d826b1b92377c10185a104b6376429c93238786375298fd3111b022e6c2e885c502960c6298ad2eb04c6376c98f931505c94c863848648a63f376c07980ef1bb2371c28884f919c94c766e4931981ca0ad416e5315879a377c2d08dd8a62304349758b9b2622) (q (ReplayFast.packedGroup 6 0x4bac32f8665030e1d443968d610cf2194c9a281dd017a38ac27b82c11c764c1c723463f854a48622bbc0db0006068c2bb863f1b924ce46e682bd1cff09a43d045778346036c03080fb265e4bac32f8665030e1d4439686370d1a15dc5bdc06104ce191e01d80768aef036c0d185771abe4ce41348d63057a1e822bbc2691cfd00d60058003006a373c07d92eb03064b3201ac1a30c8e002c06d80c700c20b0c3d0826304ce00d414f857701f64cbc97586630306061c3a186bd06ae0cdc6b1929d1c1915de00180c7053e29bc0d180c300c24c546ef8dcd05c208042d085991bb237842148563017a4a8c32892c7049d00d632381a301b60b0c3d08267026617442e2831f0016073c00180cf0b9a15dc98a8dc926720ad46e6819d006a0b442c28de125ce158c8e492a30a962e522bbc1a301b60b0c3d08267019e018404180fb265e4bac332866303061cb43a180350ca61af416880bd06ae161419b816d24ca2de42bb8b7a8c8f073c0998003039a002c0d180611b9638b499786470cc635843a186bd268a38ac15f9355866e0d5a323c0031b96020c00580db0346031c0c381d526a619fc19b872d1c56191c14f82a5006e02529a9c0fb01064be40b94a89818e07ec1008a88a59b073c0998003039a4d4c73692cd1cca0f2c737850109cd4b360018dcf01f6020c0e78133039a036c0d180cf018601849aa81370cbe1d44320867926c2075c278846b07ee10449668d64a6c3030c0638185030e362c6b2805326af10440545355819e032c27385011cde128c98e8e68a6a7033c06583c3079239a4732931d86f60ec297cc66d0ea619ec423c1d709e2139a005c36701b6000c0d18061001600d46e5932f0cbe1d443208637108e382c952c03b04d601da423c0db00c2211c03b8037253a3582423c0031b96020c1b380db0186098c94e82dd1ac20a942bdc037254900d606d80030346033c06180c70c2e00d42bd93150c7e372499c8dcd057a1e8413182e51bbe16842cc8de126c24b9a31fc0db0006068c067806104ce07f43d0863f058a1c246f0868f25f115ee03081a3265e1994396868d0cbe1d4431b8641006a036c06788470af61e8403b82c5000a00ec93292f984964bce29385888af7036c061806104c6099c16e82e5054a4bcc2bd82c524ca166473093391c4d4bce04180c703f600141518d63254b061c04a457b8ca6020c0d180bd0d1a033c12785270b1249942bd9269999a2fac0b68950a4cb398c99c8e28908f01840d1932f0cca1cb434d868d0ca6020c06d80cf0186080415e80bd0f42093c131852705ba1624152829505264d542bd8337039639d201ac0db0346030c030884701064cbc32f86650ea21cb431b86530d1a1a6c73f826304ce4d1416e82e526320a947068e2704020af42cc8295017a093c2bd8e2880170d9c0e78003033a002c4238083039e000c0ce80610346211c997865f0ea218dc332872d0d1a39fc13382630cc61d0c33780fb030600d40ba84d5268a4c647118e0d03964d4c7084e7f81b6068c06780610f4201dc15e82c5000a092c9a285270b12398a423c0db0006068c1aa87a1057a4d146e643558006098c133931c806b060c06d80030346018401a872d0cca19fc997813b03ae375c27891c909ce37542558ddc806b073c06d863d006a1a3432981cf0006067406d81a3019e031c030803d06aa47241f8922f0816029473c8e7f053e109472682bd01790d5601d80051c360d54131931886ab036c0d180cf00c21e8412582c3058a149c735858923f500d6001819d00c201c403b826304ce00d498c8e1a806b033c06391c907e2102c98c80348017073c001819d0306036c09981a300c2372c04180fb265e1994331872d0e86194c337817302ea002c71b91c9245e4a9471a400b8106068c2e885c509aa39040e5831f1c5a2e6c1aa83df0179000e06780c70ba2171491081c3038a06e4005926900060c7c97c8e411bd24df49bc8e2b25fe0a8c152802d006205fc1fa81831c6e021c5bf9373268a1cb46b086470129000e93481b9038a033c99d9387108e4db40014847810a02040438ded1ac6394c968922f0956143472b84f7108d000e9c3933b24d206e40e281c3034601849798e491bda036c9b180bd0ca24d5c3a1800324c94d8e99d8ded019e0b1c73185890b0a166c29e850d1cae394427b84ab19514d5e93481b9267637b406d93870346030c06380610c9a19443a887430c8218dc33c866300ee04d49ab826301ea0d9c0bf818305ba4e2c1528094a5e74d8c93481c3034601849c4800325e604d415f9260a7134d8c9c392690386068c06780cb018e01849c4817f005a00bc07a83f5026a197c33287510e5a18dc32986cf00ee02f413182bf0582096c7358e750a4e14f493b8e68a6c703549b15389a70e49a40b39315037207140e181a3019e01849c49363271602f415f82c1051e37bc73a85890b0a166c29e850d1cda39a49c6c4f709562f1a9c5d2690372070c91081a300c217442e286510ca61d0c3968663026a03dc9c5937306322dfa9c5cd5925e2360a9b1c167262a06e406780db01ba37f46ac922f26c637da9c4c18302ce4c540dc81c30346018406a9389054a0a1c05e864d0ea218dc03b826306e205f29c4c0d5270e49a40e181a3019e032c03080950c8a190c3a187530cc6193c09d80bd0956) (ReplayFast.packedGroup 6 0xc6ee80830346033c0638061017a193c3a986970532158c9c2457b8006377404181a3019e032c0638061054600c40fd820507ea388c7578267085e090c293852907663a82039c4352556000c06780c700e64c546e5857b25ce47241fa8dd5259f0df4718c3bf1ba115ee00181a3019e032c063806105464d1499c803103f6355c6e4808104ce090c293852907663752039c4352556002c0dd81a300c2020c05e864d0ea218dc039857b1bd22dec9b7457b886a4aac0d18061010602f40398e310ca61cb4383864d0ea218dc320800b0376000c06392cf26424d6c26a8e53053e4d14152857b1add4d6e955800b0376068c06780c3019617342e284e309e213dc9ad8e511cae0edc23785a10a854d6e00193452672067449b818716f6357a990ce371c5613549a2819d1ac2061c49b52cf886a4aac0d18061010602f40398e310ca61cb4383864f0ea61b6c00581c70b9a171430583a90a964b3c6868e2d1c6e13541bc83e917ae13946658517066a0ccc25484a523394b3e21a81a300c2020c05e86510e861a2c32687510c82031c294927d05460a7c9a2933903f60a9412482670af6357a93ece5309aa332a718c0cf018e0f541fa803106fa0a8c72683bf25a101ce21a92ab0346018404180bd0ca61cb435f86510e861a2c32687510c82002c0dd81c7019e031c2e685c5264247241f883f50a960fdc9ad837d089a48bc9bc8e3100e635b40c392ce9c63020c7188d61007a061c04b407381060184294927d00e60efc9468d68a6f337d49b9c3bf1be14d6e00581c7037610d40d18061010602f4329872d0d7e4c848e4935b1bfa0f0c6fa535b827a002c0dd850d018e033c0e384350346018404180bd0ca61cb435f9321239219343a8864126b60cdc1ac8be717ba074c27b92cf0a5238ea9adce6d26b30f0c734532183464d0c9908e6aa6870cdc1ae45778aee37ba95dc56317a54aae00581bb038e04f400180db01aa03746e38def1c0638246ac8dfd268a48bc6f685779bee0cdc2b184d517a5002e09e800b0006068c06380611b4236a46de80830aee4d6495d8dab054600c41028da704ce4aac6e182c52686090c06a935aa687033c06585270a520ecc6da52ab8016000c6d0813d1b7a031c06792bb1b560a8c01883f51b6e13546d482051b4e099c14f93590aee020c0d180610b121614293937304860b0c6d692ab0b360b346d28dbb0a1a13dc4ed42438486092295dc00b25764d0c6e1537381ba166c6dd534386aa370295dc00b027a36f40018da1257636dc990c4d5231f158c666464984d2092209ec00b000617442e281cb03920c7c6d68da11b5204f41338da726724d8c6d54355819e4d0a09ec00b0392072c6d681bf1b4a0da400581c91b5215dc0018da10106072c6d682c3037e369406d81a3019e01841aa82490a4e16246e185291b6a47246db842f017a193432787510ea6190434b813d1b560cdc2b182988aef031c0fd8201054636aa1aac1c90016000c6d08da9039636b416181a30d1e1c2434587430d7a192409e93551b5504f600181c91b42020c0df8da501b6031c14f9345054a15ec6aa400b834601842e885c50266002c2bb8355027a0d4c161831f04d24c849b980d526f206fc8c78d590d164d143a18ded0d7a4d529bcc3530266000c0e682c3018e0184599833726f2091c0fd81fd054638346b1929d03c62d1a9bcc1a30f454dce13482c303461e829b6c42f08664dd29b1c33716654c8616180030346031c3aa87a38d161d0c35e835a827b15dc1348003027a373c2bb81330ba217143d1527b8ac6392209ec133001649e434d857700064aac6e38269027947fe1518dec86ab002c099800306aa49e48ff8dcf2556371a93cc1bf039637ba8ffc57704d204cc00583550d3615dc2e885c5027a1e8e18f87a28e7f1d6439f85ba8f472a240d1806124f6033c0638617057a0b147248e7505460a7c9a28585006235942cd82cd07ea39b420d8e6b07f6261a09ec0fb0aee002c09980cf00c2185c955813d1bee13543d182bd058a37b47049237268a16146ac859b059a37f420d83fb136d1e8e03081a324f2463a09ec1a3019e031c8e483f51bea00c425582a3027a37b433282bd0f46487a34dce712556380a1aac3670aee002c09980030ba217141a9831f16fe0d54270869b23fe2ccc04182c3018e018419b816d1cba0a8c14f934503f60a946bb824701aa00dc04a93210d1d47fe04182c30346030c030826304ce388c76a82dd05ca4ce498c8599054a168472e8d771dae3aec100833701aa10a48ff82928d37020c16181a3018601840df932f0cca1cb4346869b231e098c133936f05ba4d861008337257f0a9414952b58b420b92951c7430cc64cba270cddd037e371a1aacb9b16fe0b0c1a983670266000c26d81cd2546000c0d180c700c2185c3fa8b73094212ac26e84e11bb637545c391c9256a141c6eb80bd07ba19445ab874308361a2c1aa8754a56b472400180cf0186035406e8d571bb24d1428392e708de166c6f052a386a604cc00184db039a2dfc599816d03c223ca2bbc00b0266000c06780c70ba217146e58de9255606fc18f8e2d1c822dfc26a8e3723920fd471a803109560a8c7158337179901fe26a8b7e806b033c2c285991c89002e00580350aee072c72092bf256a01fc0018dcb01b6068c0678061265e)))) (q (q (ReplayFast.packedGroup 6 0xcdc6d58e5d095613929c5c00300164cec5379385034601841229367017a35a4329872d0d7e05b49c5535d854a4d729c5d33b26ce0d729aec00300164cec5378293052e07fc714856326b94b3e6d593491cb936362e885c51b0b09bc18c920c9ad3091400180cf018e4e5496783f487b736141ed83570006002c99d8a6f270a068c030824526ce02f432787530cda0cdc0b980fb078a0f0c75c8dbb029603e46cb43e987ee0fc21edc00300164cec5379385034601841229367017a193c3a986970cda030c063818307d20f6c96c8647066e0efc0bc800f01f20a4c6c682a500ae029a323cded030a36221edc3e903060d5c001800b267629bc9c281a300c209149b380bd0c9e1d4c34b866d0186031c6c2833707b605e46b4800f0c8e0a4c15280a7078635ca6c2c357001618fe99d92de87d3060c001800b267629bc9c281a300c209149b380bd0c9e1d4c34b816d07b635a41f48005007636147068d5f0c7e0a4a1f4c35707d214340e4939d273606149c58d7ea73b0d5c1f4850d0392002c99d800314de09149b393850346018405e864f0ea61a5c0b683db1ad2060c9c5936ca7370f0c6fe538b8006002c99d8a6f270a068c030824526ce499a1f4c4e707d14db66d58d551b4e486495fc1ff257d4d5e03081369ad3061c6f68de503fe0aa414943e9848a4e14001800b267629bc0d1806126ce02f41ab816d07b605ac0c1864f0ea61a5c30f8353019e032c06385bf0c2e173c0e683e9030a061c9ab80ff0c8e052c6b4936d092a0e641fa8033083607ec90c8015054a0de41498e52a6db03fc2df85d1060604c29abcd971b3236c627b8bdc9ad3033c06180c707e202a46b784d51aed191e02d8053077e35a21f4c00b267609141a980cf018e38246f68e03077e15dc6f8837d07e90f6e0058353019617442e2820304de09640a0831886af000c005933b14de4e140d18061048a4d9c05e86530e5a1c1c32887430cc6193c3a986db0cda182c6d8939506ae398c6878e5306f24db46f6938b07b64e2472e84d507d22f5c0ba84e50ac20cd419980fd095246721edc00b2676060c0c28d8900a64d5c6e84357848a36c49ca800300164cec5379385034601849b380bd0c9e1d4c34b833706ae0a4c152939a86af09146d89395066e000c005933b14de4e140d1806126ce02f4329872d0d7e19343a886370752030c06581fb0c8e4cec9b385cd0b8a096c2a085a107b60d5a9cdc2451b624e5419b800300164cec5379385034601849b39399817a194c39686bf0c9a1d4431b80c32732191e030826304de09d43238e26a7330b741b38356a72f2f5c5e684d5095636da9cac00b2676000c9c9d31527234b9c6f0538f8ac60fa29abc0c3018e4d5a9c4c00300164cec6e681a300c24e229c5c00b267637b40018dcd034601846b1819d030e24dc72e938983924dce9978daa926f135449b536d834606ec0df8dab1cba12ac26a84e4a6cf0afc9b34db180164cec06780c707aa0fc4202922f07ee36c46e8c3bf1c9936c69c2800300164cec5378061057e4db41df8dd11ad20cdc01b8db1251a06ec6f84db1a69236c29b6d373037e4db29b9d373057e4e14001800b267629bc030938903923774742938b1aed4e2615f93850006002c99d8a6f00c24e246d88d551b424e2e01e928ca713000c005933b14de4e140d18061057e02f432887430cc64cbc7185385848a0ea4005933b0006068c2198431084a49ac6f08e6300023b5c761922f1cea06fc0e48d7d066e38246e1818726a5091606785850b36002c12283c31d814de693c8e71037a380a9bac56317d50f8615f83370022004c0bc83e1053112b621784aca6db033c0639384895b4db421a9374894f03ec26a856102f2139419a84ad094e46729bac433037e49c29add1c91d5d4c860d1935b1cd64724734928589564af2685c00b267639240018a6f019e031c030803b03fe005414a83730ac6342a935d2851d5210ac75a413d9ce207246d640738c9a02f201ad22f1cd5002e01a800b00e604f48ffc3551da9002e99080cf00e61624293800b0376000c0d180c700c24e248ff8dc701b649ac9ba82a3006207ec1fa8243010e375a9baca6f1b9a0804121526b885a10c493551ffa7124c8406780730b12149c2c2800b0376068c030808326f247fc9be8243085a10c49ba537d81ba166c6fe51ff818e07ec10091fea46348c4326537981b6020c9c49321019e01cc2c485270b0a068c030937903fa090c21383550b363b029bcd37d26f14e269bc8267000601cc9c3800b037615cc067858526fa4dea9c3c3551bbd4df6039800b037604f406785850b1217342e283550b36151c713850d1d82472499c84f71d66398426a8337179d4de6039800b038e4aaa9adc42d086239ac8e48e68a64301cc00581c7006a0b0c955c3551ce500d601a8072a42f061c27b88a480e7002c0e380730af715ec16282c71c5915ee72382c31ce901ce955800b0376071c09e80030346031c03080731c8e37847048e751dae485c04180bd0c9a1d4431b857b1cc60a8c1028b7b1c5115ee0018de10106068c0309217017a193c3a986970cda033c06180c7066e080414982a5243605dc26a8eb523920fd4754837d077e3a3a039d2ab0016071c09e800300e639047388ddd0af6397419b9321085e10cc938d2711d5d4c862bd8e5d0402) (ReplayFast.packedGroup 6 0x187470d5357819e032c92b5353830605a4001800b267629bc0d18df51b6a061c6b6929d0c3a3862990c1830006002c99d8a6f034637b46d581871ac64a7430e8e0c839b194c39687070c9e1d4c36d86970cda29bc0d180cf01860734990817702ea004499a83371cd239d48e4938f1cd54cd6329872d0e0e193c3a986db25a237b472e83e307ee138c27884f708d6395a990c1a30186031c0c183d724324be47348def239206140c38e6b1b1635942b1805307ce0fdc05452f9866e2f5a90cce091cea486c19b82a502f2003c14943d79bda191c72e84e303a64c2460d40bb82d2000c005933b14de068c0678061017606f40df8d691afe49fc05e86530e5a1afc1eb4e15866e4dd2423cdbd09aa36da310ced709aa48521ebd33b26860f6a05dc1690016068c06786210396072405d8d7f108e385425691c927024c0419b921926a60f5a90ccdc3085e36da256c1c9039605a4001800b267629bc0d18df525f212b270ad33b1ca24e0495f4d7f9afe0afc1608e69270239d26bfd33b1c9239449c09366908f02ec31081c9039605a4001800b267629bc0d180cf00c202f432787530cda1a5c25691c927021a644238173001e03ec14c8e151b85211e31080bb0d3219343a886790396068c19b88471bdd1a6632887430cc64e22256cdb51ca239a407d9334817735fc6c680bb07af12b470440bb80164cec0b492bf017605ac0b68183000629bc06780c3019601840c2818707ae10a421792b11b2635bc748929d2432386c152803b03fe0a4c34c87430c46005492bc37307610f5e0c380bb02d605b490a921b1afa108c1ef83d7054a0ad47618bb7052e38a492b869926071d0c31152bfa5a210bc7314d7f8c42072c005933b1b1a35fc6e0d367273535fe31081c91b1a05b40c181690006002c99d8a6f0346030c0638061017a193c32887530e8619b434b86db0cc636646c891c91afe382493c8df707c2158c1f2829707ee024c15280ad1ab135fe0b681830392000c005933b14de068c0308185030e4cbc6bf8d55253a4db26c8c1831bea06140c38d911ada4a7490c92bf1c313666001800b267629bc0d18061017a19443a1866326e518860b4800300164cec53781a300c20f6c93f8dc1039a363400082c1017a19443a186630c422f769978dbc8c432f74005933b02d20f6c0018dc1039a363400082c124fe29bc0d184d51b3247246fb86211b6d36660b4800300164cec53781a31bea18846da4bdd8006002c99d8a6f02d249fc0d1806107b637040e68d8d00020b0405e864f0ea61a5c0c1816d17ba36647504bdd82da060c001800b267629bc0b4927f034601841ed8dc1039a363400082c1017a19443a186630c9e1d4c34b84d517ba47246fb8185030e364c6b7929d26ba48625eec4d502d605b40d180cf1bea36d47489357030e4ac426e844d0a1a2f726e0c00b02d249fc99d83db000629bc0d18061038e35a419b82bf017a370432787530cda1a5c0b9800f05260a94001800b267629bc0d18061273149fe067927326d23a849c1935aa4e716149c0859b1d42109c74b4dc18306002c99d816907b6071c6b482bf066e000c53781a300c202f432786530ea61cb434b86bf1b1a37047508ed71b33380c8e48185030e3abc6cc8d770ac6486415282969b8335a415f833709aa48541ac83691bea47242bb4d8d82d2002c06793029ad339a473891c909aa39aa1edd2d109aa39720b4c1691ad10d5e2b18e6a82d337040b48bd71b8205a4939835703460f6c6c681cb24f24d4c6d64d8d9b8249cc9c282450006002c99d8a6f034601846c693210179399607d8daa9b1b49fc1edcdc124e609140b583db03964c846c64dc1a4e60d5c122800b2676073c0de93791c9239d47328dad095639ac2b184d5193105a60b4927306ae4e14122800300164cec53781a300c24e7c6e080bd273a07349c580009b8349cc1ab800300164cec53781a3019e030c326864f0ea21d4c33c866d02ea03ec6d68da5039636f40eb84f109ee36ec23785a11b814e7e0b4927306ae4e14122800300164cec53781a300c249fc05e9321273b072c9cdce49058239d2990c00b2676000c06780c7039a00041608e5d09aa394c1fa837d1ba149fe1ab81a30c9a1d4433c927f108e49e293fc6510e86198c0d18061265e49cc06780c71b7a13546db927f07e949ce1ab9385048a000c005933b14de068c0308133038e04f47248e75058202f432787530db639949398e6a9ccb0d5c06780c707ea0efc1be8e6482d30d5c122800300164cec537816d02d24e6c0e781bb037a4de46d68e491cea12ac1608c990ac64c829cdc3db039609141ed8001038e002c99d8d8d27170b04967cdab1cba4a962558c9e9b1b0f6c0e3800b03060d5c9c28003267629bc0d18061017a193432887510e8618dc3318d8d030e369c9ab84ab1aee4a74711861d84d618726d3c0611aaa4a749528da69b1b068c03093791b4a342e255813687b7060c1ab9385048a000c005933b14de068c0308e491cea37bc1608185030e02f46c58d650c9e4a7490c87531c220a9430f86971a150d5e9c282450006002c99d8a6f0346032c030835326ce02f432786530ea61cb433686970e0e0d5c6b483db037606fc9cd938b273a05cc967800f01f203ec1498d7f054a363445c8da7055235529cec00b26760cdc96f539b97ae)) (q (ReplayFast.packedGroup 6 0x1b7c701433d9be210f40018585067a119e04783f107ea119c703c02501a137c630b833d011e110c1f883f506fa107c0128df09bcb4b7c968433d867a1354146817102da000c4238e6b06c60d9c97588a98dbe37da146c17102da05bc001806b051a3664738836506223904311826900060d8c0308ebb01ba37944548eae9bcb3aec04184231bca397415e924e9bcb3aec1ea81670c2e023414f93450dbe0b246bb841b033a0fec44f4d9981060cdc72e808d0d3a18741518e411d5e07ec10282c31c46099c01d8d990c463aea6ccc06101ba108c12180bd0a4e193c2c48753088e187c96e8ea0851b0a34311c43d260d0a36035833d051a35a4001836309aa05bc04186230c8622a6047844301a20b6c2c246439d56109c6f24623867a13540b688a8851b0cf426a817102da05bc041800300c20ea42188d991c0e113421e8e65006a39ac06a8037011e0fc41fa83f706e6025c32286430e861d4c311864f002a0a3405e4e65887a17342e292e906ca162418885469c0f05b426a833d0752366430b808302de13542188de5011e110c1f883f506fa107c0358df180062eda6f2c00300c239ac75580dd06ca0c4471b82bd1b4f0804134921d017936660358003115210f40b48e53011e0fc42c2846701a122a603580030c2e22a4047844307e20fd46c8c37d1b0b107c5dbc0e501a122a60b380030c2e394c7358eab011a1a7414f83631c6e09a49a282d10dbe0b240ce841b115214344528455113d0cf626a816f01060cdc19e83db011a1a7415181fb040a187474884ad08724c1a30ec08d054600c422183f4895b01847488eab1c6e386c22380dd084e0b0c13385890a4e090a19ec3370175073604780d081770ea405d844d087a05a4256858482d310f42e685c5011a1a742c285890b2e151a05dc4d50c2e002c047844307e20fd4018837d083e02441e182a30aed002e1e18eaa8007033c00180bb01aa03740058d571bb248bc9839394801702ec06e80d50016033c0b481bd037e0734958833d048a18745db8e711d5e3b5c19b92ba976f0cf45eb861d019e002c05d80dd039a091419e80d5256205a40de81bb066e36b473a8e6b0ac62edc9568e6e976f05a40de80cf0176037430e83371cda030c283846f0b4239ca30ec0cf0016073499d80cb1ca20edc29c8e60867b02ec06a80dd019e07349588169037e06f40dd800b267635a41ed861d066e0cf47578bb71d5a12845e64bb7839a05a406780bb01aa0374958833d1d56030c283846f06af1684759433d839a05a40df80cf001602ec06e82450c424cec1ed81bd037617442e28563067909162c293810b363a5a0e6c169037e06f40dd80bb01ba0354005933b048a073496792f906ad18ae76b84ab1b850d5e7388dad1cea39b46b284ab245e0d5c64c41cd82d206fc0dd81bd0176037406a800b267615dc30e8035066e2edc0e6862a976f4d246bb922f1d751a666be922f1d8518ae9cb8eae839b002c99d80bb01aa03740b481bf0aee06f401a83370376187407d82450166000c537837909aa3b5c6bb8563039a388c137929d03c64c6201ace711cda359426a80348c3b211c6aa922f1b7515de72e8d631cae13549178e52895b166c72b41698176037406a80db00164cec6f68d591bfa48bc6fb81691c12158c256835326f2135403a89dd04ea381a256c0bb01b603546ac80dd1bfa48bc6fb800b267637b40b48e090ac637bc256833706ee2f4c6f883d908222eda256c0bb01b603546ac80dd1bfa48bc6fb800b267637b40b48e090ac602cc0018a6f019617442e28def0aee0cdc70181c91b4a03ec0e68d851bc90736030803b03fe18ac14c41698176036c067937d0b0902ee0058003019e05a405d8dd523924e049ca40bb82d2000c005933b14de068c0678061017607340dd81bd037e35fc93f80bd0c9e194c3a9872d0cda1a5c36d87070c3a4e0425681751b223992256c61d23921a642568d9901f605e419b8d8da31e39aa256cdc3095a39d234cc60b1a1e39249688dab1cba398c07d8179199a0d14253461d9b6a394473484ad81f60cdc0bc41cd817605a4001800b267629bc0d180cf00c207340e581c91afe363430e84ad23921a646c8866d0ea6193c90c80bc9b2305d40bb80fb066e36b234cc0cf001605a40e58d7f00064cec53781a300c24afc34c80bc8c3b36340e681cb017605a4067861d1b22369c8e49219a5f24c026d3cea91bea49ac2148187256136460c1861d1b1a033c0058169039a072c6bf81c90176000c99d8a6f0346030c03080bd0c9e1d4c33686970db648646c891c91b3203ec0bc8337259a37ba6cccdad1b6e0f849c74d919cd20cdc6c8461d9b1a033c0058169039a072c6bf81c926764afc6cc41cd817605a4001800b267629bc0d180cf00c236340e68d7f038e00041608dab24da18749a881748c3b002c99d81cd1b1a033c0b48d7f00020b046f681c71b56068c0308183030e358c94e8e0d007609ac03b86370ea2197c99741cd9b1a002c0b4927f0176000c99d8a6f0346018405e864f0ea619b436d81cd038e000430e8175002203ec6da8dab23924e3c6db461da6a64724990800300164cec53781a300c202f432787530db602ec30e8df726ae4e3a30ed1c90306000c005933b14de068c03080bd0c9e1d4c36d864d0ea218dc05d81871b4e4d5c9c78d6f253a) (q (ReplayFast.packedGroup 6 0x2ec720836506222f7205dc2c108660f6201ac03501760a368e48ea1077e0f0c74283ed1d7502ee05d80351dae3abc14680db01aa380c6bb86df1ce24d1414c4be79c823b5c2e685c51d4218fe2a584ad8a522f92146c0bb006a3b5c757842f0106059c0018061051a39c41ae8e5d058212b472083650622488c9338846895b02ec01a8ed706ba397416083d98106018436f8e03034a369a1aec08300c2023434e8e4105460b140fd82051c46099c123868f0e12195405e81a51be10a3605d80351dae0a3499d82999c2a3972146c0bb006a3b5c2178083035e018416380bd0c9e1d4c34b8e41051a39742b1833704020a62146c03501763b5c2178083035e0184163828d01790d5e2b0919c851b023432787530c3e19343a88641006a020c0309345053e0a8c6bb82a503f600dc0edc8a9012a0f640b5c16b002900d605d8003051a0d5c1ae84ad006a02ec9b4808303620d5c146835d095a18941608061017a19443a1866300060fcc0ed863f1cda0d941888699a65e36ea31fc00307e6472431f41db80060fcc04181b10582018405e864d0ea219e40b681db1cda0d8c929857683b7018405e864d0ea219e48e481da895b06c40418337239212b434c80dd0006023c03680d301a210dc2938ec104ea096c4d1820304d6387a34cc5cd0b8a2f9c2a0827500ea268a233c0c505c90d76146800306ba119c01ac0db01aa037401a857787e61b7c6fe446781764da404181b106ae0d7431282c100c202f432887430d160a348e4800307e6119c2bb863f878639a436f8df50a1a36c22bbc08303620b0403080bd02da15da233c4671d2d15de32687510cf2076e00183c31cd2076c36f84f71be90fce04783f288cf0b0403092cb1c75076e73483630dbe0d9c0ed8df486bb02ec2e2828d239217342a583570362020c0018337057e15dc5f38beb0aea2fbc233835d01ba18fa233c43708cd15de25680d501ba1a62256c2bf06bb4da403080bd0ca61cb435f835c87e710dc07983e99c0e0fd21abc00306ae0fa499d83db1c920d941b1831106ce1b7c6d58ded01f612ac975816d17990fa62bb80bb06ae1894146808f02ce000c1f4829f054600c410283f5086e0fcc2bd82c506c6382c71d82c9268a1b7c6b0850d033a37a4135921687e7023c151803107e60fdc1fa8437053e0a948e493690362020c03080bd0c9a1d4432084ac8c7f38ec2948e968c4b000473a4577851a472405d93690362020c0308e631c560b141f486250d160b1413492c886af0a341f4835726760f6c31f83ed1ba10fa6047800301a6035406e85770546008c0688437268a35ca1abc0bb06a615ec14691c9011e4da40d8808300c202f432687510c820d5c1f4829f05460a9401883f507e610dc1fb84ada68a12b4454c037013112b66b983c31ad90fa605d9369010606c41a9857b00c202f432687510c82171414691c90b9a152c04783db1c5614a45f3816d0786395c2bb8437006e0fa404b4357811e020c731829f05460a94018820507e638a41fb9225007602646be428d9b3202ec26a8eb526d206c4041800300c212b472982c106ae0d647358365102202f432887430cc61a2c1468de49023036c45443599ca60cdc408880f01e603421abc0bb09aa3ad42568e53058236649b481b1010601842e685c5018a10e41ac80bd01b603546fb8d6f0dbe39ac19b8beb24620d5c5f7857517ce150413a82e113460ad41358e1a86b302ec26a8eb5095a394c1608d990362000c03086510e86198c34583591cca39aa1acc6530e5a1afc75a82c103620cdc1ac8367087248c40628eb506ae2fac2e685c505ca2fbc13a85750a822f9a918ceb50b9a171491844ad8176135475a93690362020c92784ad2431493e06a93451add48c62a592a917cd366626a8eab01ba02ec75a93690362020c00180611b32486472982c1017a19443a186630d16379403692311cd60a341b25231866e204406880ef243b3aac2868db11bed37961608de51c6d4866030808d0d3a0a8c71b8023006207ec10282c51c36099c121852707664aa26ccc4d51d56037405d8eb526d206c4041800300c2112c1d484ad1ca60b0405e86510ca61d0c39686630d161afc6cc8d691ccb0d946f2828d1c6d37960308269243d366626a8eb5058206c49a14d9184ea0b92256c0c90176135475a93690362020c030869d054638dc10282c51c3602f4133803b246102ee31180bb1d7612b42c480bb07863a842988ed490030b4c06844ad81763aec22383c31d410a36188932f108d05c61e18e6c8177188c0018617095a02ec047828c817712b42c28171017613540018e6b1d560d8c36f861d0a1a37dc321c4f71001187691991ce895b05c405d84ad09aa06c4041844708863a443219396895b135425685851b2218746f24d91800639ac7298363011a0b4414f44ad82ce000c06484431cd6394c1b1869d053e0a8c71b82051c36099c9a286df059235bc6fb819d030e226a05dc6230006185c05d808f08860a361f883f5004a364205dc0bb057e13540d8808300c23aac06e8427017a19443a1868b051a162429383c31d224e0471b8201049d0cf61be80e5083d0a36755844707863a4205dc4d50362020c146861d01764b42146ce53011a1a74151800b03f60814256417182de05b40b8828d067a36f40018d991ce20d8c1b392eb1be3) (ReplayFast.packedGroup 6 0x1094214842303b64852003c0130006001c2774bb7811a0342323c08f07e10f9e19b87fa800f004c22284490af6001c1e18e34800f020c0d78061017a193c3a986db0d2e19343a8864108821114064800b078637c4748930107ce0f8c2b180072641004e005808300c20f0c3238649002639c473481b100de47247358bb70af6189405e864f0ea61b6c92b8e8e976f16142cc8e728c93109c2119270802706bc32383c30016020c0018061176e15ec05e86530e5a1c1c6bd806f0026390443384e309ee37a407780d08027472404181af00c202f4005801325f2194c39687070c9e1d4c36d81af0016020c324401380de020c0d78061017a19443a1868b06e6004c1d98527049d35ee2e685c51d52152c6658bd7199a21942ba833719a220047284bb7800639d42c2858900de47242cc85271002463c72281af0016020c0018061058602f432787530db63acc73083e307f60cdc6bd87fb176d463e8c78e4490030234400829ea31f004c0d7808300c20b0c05e82430c9e099c3a98eb31c4e19b434b83e126723982323c3c30016020c03080c90842191c7388e69036247242238e6b0af6189405e864d0c9e1d443a986410db63a3c0039343231e39229a1d345053e359415283fb01313a3e9c783e31c920fec9a28d648c8f10841e1800b010601840d793430af602f432786530ea61cb436d870713be472432392f90c93113430b864909c611441f18c5125a24d1420d46499d5e39741f1934507f635da323c3c300c2002c9a18421010606bc2bd80bd13be193c3a9866d0ca61cb438391c90c8e19443a1868b019a0dcc00983b50a4e192270cc14f0069343632787530d2e19b40d78083242a1a741f08e188c8f06bc21080830c1634347208e371c8e2f5c66684e3066613dc27984a70c8e37a270cc64f0ea61b6c33681af08420314064800b0106485434e83e3066e0fdc1fc83fb02ee3a3c6be818300ae02a24efc0c9001617342e28e351d52152c5eb8ccd19960cdc2ba8e5119a24ce414f82cd1c32099c4ef5343835e108406480830886111c7488e35058602f4326864f0ea21d4c320866d0d2e1b6c98083e3000e0f84990ce51268a0a7c6b682a501314c0616180c50192020c1fb83f907f639e46b6934500ae39449b080aaa5d34dfc71552df8c4a49fe2a592558a52332a71fcd65268a3922323cda9029e38fa01ac0cd0ba2171401a816b862e051201ac1af0192020c01680f501fe0a8c0bc8175066e191a005c003006a002c0b580d301b6035406e92df24fe1b7c0448dfd0876495296fce6d234e37ba0b5c035000605ac27752dd82ce06949578def259b0c441b252c9a34e1b7c736526d811e0fd292ad23301a1267e00184ee82d7000c0058035088a267c734836508921894210808300c21b7c6fa81a502d64cec1888e5124da36d20b5c035088a267c0058e690dbe37d40d284490c4a1104210808300c238d4162826902d602f492a92c8933f000c005803508760f0c736836508921894210808300c21b7c6fe81a5133e4cec1888e571b7649b61609266933f0f0c01a843b001639b436f8dfd034a112431284410842020c0308e3b058a14a4134816b0486080472b400b806a000c00580db01ba267c93691a7257f4a446fa52b18ac62cc2936c4db2541399621d84451d2d267e01a800b01b6035406e927f0112494c19b80d30006267c27592ad24da48bc1f88dfd0816140c73252ad80da03424cfc0350882267a93fcd73234e3562936c3a90b9a171473a854b0c7e469c6fb8e091bd2158c256463f9d563b0c2b1863ea4a7493c8d38ded268a3562927cd73268a395a912ce63268a35f273ac5cd0b8a39d24cfc00b01ba035401a843b0892357c7558d73268a395c19b85630c7e037403a899f1d8309d4760463f875217342e2863f1c753a0e2808e65878a0efc741400b806a000c00584411b0b023c1fa837d004a0fc430b83f31b09076e2e685c50b0a16249488e648017076c01a80030016489470a92911d2148960058035000637c42774ea5a70216142cc8ea4a44706bc0418298a42f16142cd8ead8b323b026f8c44508923aa2005c1db006a000c6f88e15001613ac742c3c507863ab42808eaa8017076c6f88e15006a10ec0054e758b0a1624732c5990a8d37c601a83c31bcb000c2778d5f8876112476141db806a357c0ed4db1a66202626afc441011e0fd401882a308820f546af92d083b700d40018db11be200d400181db267639d46d3d33b1cc9357e00184eb078a0f0c6d3435b86ce0d6a0edcde5058e06bc01a8e8502d702340418061017a00d40019339268a0a7c15182a503f605ac9488e910c9e1d4c30f864d0ea2190404180611c3235b401d81da82d7020c03080bd0c9e1d4c30f864d0ea219046af803b1da238dc6b0837902d53b46030852904ce090a6afc64f0ea6187c32687510c82020c0308e1b1abe0de401b816b82d60252742c0031cca39d69488e509ccb000c1e18e571c0f10ec2774de5806a36c46f24df1a52249aa6f2c0031bca4a447544de580060f141e18ed11d86374621d850109d51a7632687510c6e398c046869d1c8e2dec9324db1800636620b4cdb11d22394421181691d2d36c61d4842b084a394c0b48eaa9b4f395c2808e5a9b331124277429981f64af205dced7058210cc041800300c202f432887430cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c36d84a5066a0a342758d851b4e3a1474f8de4866b020c0308007267605dc1ab92171b820cd21abc177000e4cec041806106ae129c6e080bd0c9e1d4c36d8177094e001c99d800b01063ab4146843b0882357c74f8eaa894f112421e8eba86af05dc003933b0016020c0018061094e370405e864f0ea61b6c1ab84a59c9239b431283f31d3e39aa1abc08300c20cd605e800b25f2194c396870702ee001c99d800b0006182c34e8e571a1e13941f98bd7199a12a42528e53066a0ccc1ab44a7887a39b497c8e5682ef001c00184a702ee06bc96e86df09de38d20bbc4a7000e4cec00184e306ca0c441e181771d4a0004277808300c239744cf82c124c13a96001938109de3a820bbc3c309c6001c001836506220d8c1b386df06a6129c226933b0016136c0bb850d0c4a4e042c28df50c3a35fe27b885a89c7129c00380030786138c7528d7f1ce24a447344d7fa676002c00184ef1a1b3a8472e8ed723920cdc95d8eae89c7020c03084a7000e0f0c6bf80bd2676002c75c84e31a193ae62538ea5000d0a3600580831dae39741468e9f1d5d138e253800700da002c0018eb90ca61cb438380072676002c5eb84e3066e13dc6f6482987f620a275cc0ef10cd129e003933b0106000c03084a706a61b7c1b1836525ba0d9c18883c31d7200040bb89db058202f432887430cc6267c2228bdda65e36d24cfc06117b905de0418061133e0b0405e864d0ca21d443a186790cc64cbc0bb499f80c2267c6d592a30cf93ae60308449088e3a846da8df509ee4cbc6c0cd8103b93a7e1bc938e817702ec72e417782ee3692253c3c3094e06bc71a84451cd1129e1e1800726763a7c00584a71a1b3924734862523923632253c00726763a7c6e0808300c202f4329872d0e0e193c3a9866d0786002c68684a725f2276e72e84451ca1129e99d80830c162f5c66684e3066e0ccc27b84f325a2343c2538ded13b6396a756d33b1b4e397274fc0072676002c22383c31cd24be47284e35835e06c473849db829e36aa49bc44d039e13dc2868cc286bb37bc15f8dec800f000c003835d0f0710843c189db1cea4a4449b49db80024da4219842f25420fcc93592911d5d1e0e210842509de19221aec007000648cc00589db06ba1e0c71d80f307e64c1c0688e370002023442f85631c551e0e4ed800700061b7c3c184ef1d051e0e003800b13b61e0c93f80008f07000c3c1836286bb276c00380030dbe002c22684ef0a1a0d747568de886bb1b7c741800306c60d4c005835d0c4a1e0e2c2861d05ae09a43c149db800e1b7c75c89db034a3a0c21d8dfc93b73ae400389db0002020c74f92191c7610e471a43d980c20f6274fceb9000e276c00080c900060d8c36f800b02ce3a7c71d8de907e638dc1bc918f058238ac99c9345053e382c6b0819d059209ac0c388a29d3f276c0038e9f00013ae600380030dbe0f0c75c81a5257e3a0a75cc3c3089a001c4ed800100061b7c005927f1c6a37a49488eb8a4ff020c90cc061058a02f432686510ea21d0c31b868b07b309a403b8005048d0d76162808300c202f432887430d1649ec001836306ce48641ec835d1cb949ee36f806104d2091c90f81fd26dd48660418061058a4d928c7c0070dbe37a400189db0002031406492330016020c03080bd248a193c0c387531ac21b6c9a2938f1c553ae62868ead9c8213dc6614e9f81060184162852904d229b24edc0c90006001c1b186df0016020c0b38061089210f474189db1c7637f4134801314da0af49278e570122061c14f819d0592228a536d3770179276e00386df089210f428684470192000c1b1800b07863a8471a8df509ee09a45e78cc113b60b2414f8a6d05163942741c1b1034a380a70cc2bd243d267e6f6817789ee0772003c00702ee39b4079800b0006267c98386251c3239a403791c91cf339ac732c0d1011a49ec42f4e198c4a495c716499f800e05dc7368e2d001617342e28439087a4b7c7344177800e002c00181770842267c0ed8e1907db4a44210800309d649ac74b83ed0a0239e41e58e9e9c33108400184eb075210cc9358ec307da3a0a4cfc421126e4da476b8433085e4d6c6bd4937884239d42c291c90b363aec2168eaa82ef05dc003899f001617342e2843b088a11246af8e6524fe38ea0bbc0070016000c70c81771c7603cc432886790ce03420bbc1af010601840038e19242e15ec05e800b1d5a0ea40bb92f923920ea403781af0106000c75c893724324b4275ccebb1cba03cc5db493780de002c001886701a2059c07980e501de493c6fe819d07c3061c49b4177835e020c03080bd0c9e1d4c36d86970cda002c761869d242a03cc19b820107c20f8c3fd817705260fdc0498183054a02b46be4ead8016000c2e685c50a9635ec92a8eac9c3306bc003800b0106018470c857b017a19343a886371d72277c21c8e3b17ae0cdc72b933916f6387a75cc1af0106018405e86530e5a1c1c00585cd0b8a0ea42a58eb91c8213941d58cca9d73002c92a81af0106018405e8ead80164be434e4e19835e001c005808300060184221843d088e3aac75d8e3b1d2e0b0c05e864f0ca21d4c3a1866d0d9a004c93b8dbb078a386475c40138a4e3ab42c04007800e004c001918f09dd495e2e685c5075249fa8c7c44526b13a3e3a986da800f004c00180070842) (ReplayFast.packedGroup 6 0xcd42b188671d2210e4755460b819a004c99d82d3244203240018181005a182c2e885cd0b8a0ea434e482f9b564bac6f642d3800e4c540018dd91bc20fcc97340b5800e05dc366800b0192004c98a80030af60b4c146882f2442060401680f505460cd42b180b510cf47241f98e96816b02d425284391d2120be6ec84391ba91b360648007262a000c21d8d5f0882376475581810ac600b41518e5685a7171400985cd0752152c0bb800700060b4c1f98ec31bb238ec75d8529244236ec2558cb485a7001c00580130af6032498a80030ba21714366922103020c7c01680f5054602d406d80d5105e0b4c2b18df7248e35ba417c5c50b9a0ea436ec54b03b62e52366c4210192001c98a8de11b96375c973808726724d141518dc91aae07ec06a8ed082ef108406680c90026001c001806101ba0f0c0bb800b105e4cec9b386cd2442060401680f50c161b7499d8007089a4c5422585391cc2217e76e85631d6520be00383c302ee002c009857b105d05de0648007262a000c6f89291088205dc2b18e90905f037421080c9000601843669221030200b407a82a3016a1b761ea91c925a236d4042925e816b1084003931500c202d404280bd0ca21d0c33186dd0ac604d46db46dd80c204d46e140b58842032403080b5010e02f492c92c48d9b037421080c9000e4c540308dd51bc247249738dd726724d1414f80871b92355c15280bd00760fec94580988d3b150413a864986320962272c5631b550b4e70492471af9076e73185291c55004e00380030c46076c31180070006192427286490026188c003869907861a742c28007000601b49c092ad239e375407782d905a605f234ec6490b0a166400980070ba217145bf831f2442377a34cc617011602240478d57083620a46eb46498026188c0038649078637642539221254a36ea324c0070892002c22384210192188c252800300c205dc6ea8085057e48840c080bd1b6a03d491d460b8ba2171418c826089d70b0c71542458b32377a009c623000e000c00981db9b9e39b404592390302008408081db088e4d62009c623094a001c0018245002613966ec83ed811648e40c080210202076e1f680d08027188c2528245000e000c1e1801327023754045923903024ab408083ec8027188c2528245000e4c5430b8e752392004c04580891bae106c1ee882e8027188c25282451cea472403783c30b0a166400982bf010a001c001806103b60344005864901de02f432687510dd23acc2cc858b0c4612942b98007262a0f748d98ed509ee4dea252c0070006036c06a80dd1bfa35cc9238dd8848b001c224800b088e10840648013057e0214311800300c202f432887430cc612941e18dd9094e48840c082451b751296003800300c2375491081811b6a03d409a424581ea342a009c623000e000c009933b1cae373404592390302040412292ad07db03948f64245800e37340458447078605da069c0070006373c724808b24e9004e00180131cea16242c2806f0a6220047304013848a001c06484430892111c0698177016a002c1618012848b035406e924e8027021c210800700c202f432887430d9a0f0c6ec84a70026488493b8dba82ef001c0018dd524ea3942069c0070006372c93a8e2a816b001c0018dd724ea394a005c1b3036e36f49108ddc800f05dc00380dd01aa036c05a80b10166034c00580830006018436f857706ca37f46fb8d5901124d1491980d11bda10e421e8df500023a7c36e87430cc61a2c93d8de906224cbc6d2417787da002c00380d501ba05dc12284a51aca18949178d8c89c738b431285cd0b8a152c73484a98a52331a252c00b25f20fb6001800b000e035406e80db24a638fc1f6806d267637b42548357259e39740a78c9f093e396a1f6c00701aa4ba40bb92250006002c06983ed24ae35ec037886687db002c00380d501ba05dc12285cd0b8a10e42a5925513bd091673692f9249d05de311800701ba03540058e6d249e0cdc0bb82451d82266a122c075000d05de2e885c5062e2ca205dc3371651001e0058003000e01b499d80bb084205dc272824507da189421784a509c50fb69b4800b00060fb468644e582ee10841d4842b09c60fcc983926a89c736147554177884210942148423242a4e046c28e908177001c0018177017606bc96e86df259238d205dc177000e4cec036800b0106059c00180610176138c36f836306ca0d9c18884eb048a000430582c1017a19443a1866309ca03cc1f980d10112217c0ce85630eda37dc0c38d6e8c17000c72b8ded1b5603cc07d80d125d602240c38d6289d7020c0308335051a0b0405e86510e86198c272843917b91396030869889c702ec0bb8007267601b4005800306ae091427192f90951138e736862501e60fcc73c44a99cae1296079886686af0cd497c8e6d087239a2146c28d1d8610e475443359cae10e4728428d887a111c74b40bb82ee001c99d800b00060a3419a92170002129495284ef01750cd6146800700060d9418881772676002c0418061066a000425292a5017610ec2208e571d560b041ab44a5851a001c0018365062205dc99d800b010601846dd8dab07e60b046db8357817a3a7c747864e866b020c21e84a71cae36ec5eb80fb0956326414792bc851b05dc003933b0016020c001806106ae485c6e080bd0c9e)) (q (ReplayFast.packedGroup 6 0x1f9c19ac41b07ba1f7a149cdab016e394472e8013895613545b44007800e004c1ab8335029a001c009835705260f6494883a9066a03ac03583591cd635a4732862487db13dc6604359a5220ea41ab833707da3854938835924390fb619b9291075203ac03586210ff603421ecc5c50b9a152c19a83ed07b239aa1f6c337246213bc146c33726ea0a3476b4357a72219c2149c013000e0cd40a680070026108405a8a6f06ae4a4421d9281052638dc74882d31d6a0f9e05e86510e861a2c96542938b8a004c2e68a6f000e0cd41ab92910a9610ec26d80b505260f667168e690c4a14a42b184e317ca05b491f894885270cdc149863f25410a4e19b92811c2a10840628e471c12080406f80bd0c9e1d4c336869705260a9490d817301f249321abc3d9075210e41ab8e6b1d5e0cdc90e43578a1a0d5c7388e151dad0d5e26a835725f237bc31284f70ac633021ecc3d91cd60cdc91843d987b239c476b83370ac62f9a1ecc4d525f2138c2b1862487af09fc19ec5a10ab10cd600185cd0b8a349c6968d391a960cdc2b18bd325ca4a442a584ad1a69004e003806b0006004c07783351cea0344948814d1a3a000c97283e71a590cd60098003066a053468e43358892004c001833d066a05346a1433d80064a5219ac013000e053426a800325f234b2009c62300d602d40018617066a19c46eb8d1d1bb2371c07580df002639d4068929101121a642868ddd08360f7427b882a866b001c19a8e750b124a442988ed50c464a4428683a900d6000c19e92e51ad2135407583371d5637dc32180d0867b188c948850d00d6000c5eb83371a5a39b46f780eb09ee216c06843358c46001c05a844900260914169828d1c06037c25342d39d56037c6fb428d866e13545eb42459cda037c6f742438006347c06f8d3c800f000c695814d000d076e2e685c51ca2152c0ed927c800f394c1218e63085e38ac03280031a5603ac6e6806b016a29bc6f68007048a02f406b8d6301120342122c4ef0ca61cb4383864f0ea619b4731842f000634ac0758e2b1cba13541eb817524ae004499a40079bda394c731842f1c56019405a85cd0b8a001c05e80df1cae0cd421d843903b639742a5927c800f000c69580071cba276c21d9286800f193c3a9866d000e3922121c0031a5605343118e57000634ac0758dcd1ca601ac05a8ded01be004c6cc80d10a1a397426a8d7e816b02d415f82bd1c5902d62758e488027111c9408449084229bc05e801306e202d20bbc27f1ce502d62108447250202f432887430d16031406480b51b961d54131824505c902d62108447250202f432887430d16193c3a986970cda11242e885c5062e02d4131921f1c6e01fc72040b58892031417282dd0b320a9405a83371ce502d6149800f040205e471b84d51c8100d634f85808027193c3a9866d1c92394c6e68e5d000f135401a40038006004c05a817706c60d941b38311000e1b7c9578243050f11041f64007850e004c0bb800306ca0c441b1836726761b7c1f68007048611240004287802605dc0018365062202d436f92ae800f02d4003931525aa158c96b42438116000c0c080f52472060c91080b504864bac0da8e02848736940d58dbc82ef02d40098007000617442e286df06ca0c6c9108dc7035637749488dd507861b3427740b7889239d205ac013016e0a1c0bb800306ca0c441b183672676023c36f80b52472060412183ed030603d4221882f0582000205ac003016e0fcc8e4800701690a1e009800301b603742bb4177816e47240098007000617442e2836507e60c6c91080b4816f004c0039315000602dc99d836306ca0d9c1888177094a2044146808b247206040c180f50dbe188c4178563000105de00980b700060d94188933b05a605dc001801306ca01c436f931082ef004c0018363000e4c540bb8dcd051e0a1c36f8623067a161430e82d10f350cf66ec8dc71b4211242238ddd0a1a4e346ea42d3816e0b4c121c08b0006060407a92390306004c1b2831106c60d9c99d806d00c21b7c1f6882f018a10840429245017a090c6d242d3816e4cec0038dd702ee29bc001801306c60d9c00380610dbe188c6e38dd9084602f432687510cf2077427884f7263d02de00985d10b8a02dc14682cba4420c6c97e428d81b6004c00386df1b8d02de00980030ba217141468365016e488418d40b7816e001c6eb8dcb057a0b146e68de126724d1491b86231b92355c1528dd900762dec1fd8db0851b004c003800300c217442e28365063648846eb8dcb010e0a343c180bc851b193432887510e8618dc34583d88487018491d417189562dca069c4e51b8502d69918dd88027001c98a8003002602d46e786250116060401780d30ac639ac8e483f51cd210dc0b840d381a602d600980030c2e02d4121933b07da0b4c0bb844d011e0fc41fa833d2559090e05a800700060a34121808f23920fd46ea802f0301090e14680130af602d400183ed000e4c5400180611baa37846e58dd702ee01bc043842f011a4ce49a2829f10024a446e48d5701a2002c0fe826701aa0b2c121857513f50a3605a800700060a3404783f5005e0df48fe8e30851b004c05a800307860fb42e285cd0752152c00380031bb237846e5817701e614a4046888b01a105de0039392816b001c98a800302ee02d499d860b051a) (q (ReplayFast.packedGroup 6 0x13dc5e7413d96622ca41ee8b228027020c00381a3019e4a0473a926b0af6004c7358e2d0c4a39a454483790a5204f46d680fb02d2158c7248e3f2672384402080150c3e1d4c32786cb017a49dc06b937882d304f42e885c5063e38b40678e750c4a39a429485cd0a962e4209ece2d019e39d43128e690a5217142e6854b026606ec09e8def09aa138c2b18e491c7e4d140c3819d1261004e2e28007019e39d42e6854b0ba2004c75a92a9051a033c73a8eb5255217142e6854b037648c4665833702da394c4a693450339004e0098007019e39d42e285cd0a9617440ed831f02d206fc19a83f3268a067400184e51a4e0f5c72244e589d613941eb92b889d72cbc5bb816d11d913960018d351a2e347c294818711d90cd62e285cd0a96000c6a583d71db905a62e885c503b60c7c0098007019e39d42e6854b02d20f5c2bb41db8026171400380cf1cea17342a585d1039205a41eb831716fe13542758e408027171400380cf1cea17342a585d100263ad495481db051b0c7c5ca41db9d5606ec0e48df70a1a3abc27b8ce08027001c0678e750af617140d185d100260c7c0ed81bf051a4d1419a83f381760cdc9584359800634ac19b8358866b17142e6854b24d6020c6e18ec31d5238249a380fb01be2cbc1d592bc851b17142e6854b24d64a0430b841b033a0a3419a8e3b1ac237a41fd818712390cd630b841b0c3a1392146cec31afa0cd41fd83371645076e2e885c500260c7c00380cf1cea17342a59281018e185c14681db268a0a7c151841b054a07ec1f94013800e033c73a857b24d64a0404185d10b8a06ec0e4828d03b64ce418b8b7f09aa388c75d8e03268a004c6bb41db83b6397219ac0831d8648949328e0900270fec06c80412519001e0018007011a0a8c0098d1d0c86377a009c007011a0a8c00180131a5a05ae3218e728027020c0098007011a0a8c011801d053e0a949a29339050617442e281af02d60ea4948844b0c160cd418f863f0c863acc315c6170b46106c315869989ca2e6c2ba8b9e8c8703ac011801d07b118fe07582938b9a1714149462b9d86489431083fb1699182e00183331a71112e079843901a10cd600393450ba2171418b8149029a067c96c88f28667000c6a5842f1a4e019419a416b802615ec003808d0546008c9a285d10b9a171430b926b0a9605ac18f844b09b612b420d860b1a2236dc75a92a91d5635bc5bb8b91165e2d4c06c8333244611e48cf460b8c2e4d1420d808d053e0a9415185c50b9a152c94081fb05060fce1f993450506139430e92e90c1638ea272c4e516ed18762948e971ada182e1fd8b5689cb2e441ee8b5287e7020c6e18ec3244a499475480fb07e5112e2e885c502d60c7c00985cd0a96112c75a92a91729112e003808d0546008c99c9345053e0a940098083035e139407585c50b9a152c068844b07ae05ac2e8831f0aef17142e6854b1c8a13ac5bb8b69257218ac75444eb89aa3b5c95c8b9489cb49ac94080031a720cd40b484ad81e60fc621d80d082d7001c046816b054505a62e285cd0a96000c6938d4b1a6a4b9492a4013800e023415193450ba2171430b8623083605a42248447002637746ea8dd71bb2355c0b583fb063e36842558b4a8027001c0b484470892185c9a28623083602341518283002639ac7368e3f1ce239a40b583fb09aa36b42558c4282d30234151802310021612009c0830026188c003808d05464d1414180b702d205ac1f88e371b6e3a447558d6f1d5e0b0c07d84a58956036495e43f1816e17142e8831f2502020c9a28623011a0a8c0fd829f054a4ce41f880fb00fe3aec7508e231aee0fce1bc804107f6036404c8015260619121f8c6170836211c6dd8d5507f631420b5c02d004617442e2816a866b000c6938d3d1a46345c161804107f603640b7d3410131001e2e685c5000e004c1ab81af1c6a39ac7168e490c4a4a442b1854b1cd2138c294816f17c9004e19a8dcf0026002a19ace3500274a4405b40078ba21714003831f00260d5c19a83f107e639ac31285630949129e0018d2d075201bc6b4807d009a012c94492d9126512961d48b79252235a21fac26300f90fce2e885c5063e4d8a1f8c335002617442e28007063e17342a583f11cd638b473486250a52158c5c843f18b8a004c2e6854b066a0d5c2e88007063e0cdc1f88eb525522cba1f8c33500260d5c2e885c5000e0c7c14684ef08760cdc1ac8b29018a033430b8b310ac60f74591841b1dba012c1ecc27f00f90d6600192b11a950cd600983570ba21714003831f01760ea49488170852701f413f854282e30f6c5bf40bb8b9a171436e8e50802717442e28007063e000c30b8623002619c46eb8d1d1bb201a407580bb088e034404483350d3102ee6d080b71baa05c46ee4013800e0a4c009806f0752111c94886230ba2171418f8617017603ac068808908360d647358d691cda20a46b24359866e1f6a009c5d10b8a0c7c05a8a6f016e02ec1ac8e6b1cd239c40098dac86b302dc73a8623066e0d645eb884707b23a4475784ab164d0f6642384d51d422c9c25181591d8d0d66210928117ae211c1ac80fb1d223abc169928486b3108426a88471c06129c07d80df24bd02ee2e885c5063e000c69692e501750a4e31185d10b8a0c7c00186171a56394c03480eb0526111c06880890fde) (ReplayFast.packedGroup 6 0xd6613980ef24b50cd601883a4866709cc03685d10b8a4834169c14d06310a7e0018d47052f14cc9a64171840608f20b4c423085e3b0a002c00700da000c2e685c5000a05a46968273052e05a473580072676392400286250ac6000c69680eb04e637bc036923d066505a6002800700da000c2e685c502e234e41398169052f0ecc1ac85a10a82096c00e91a882d305a40b8829f000634e4075800704e6001475a933b1ca606bc6e08a6f0c2e0d6475582d30b4610a405e829706690a7e03180671b6e0a7c748433581d609cc32786530ea61cb434b86bf265a0f6c9af4297a676394c0018d3900da07ec0ff825b1c36013c09e4171800a001c03685cd0b8a0cd413980eb052e0d7425083b306b216840b844a19c2a0fd691a8e0886bb03ac139933b00da37b406b923d1ac50a5e0038005066a09cc0368297076603ac139835d07e716841ac43b381d601f400f91a086bb01b42e685c502e315040b8825a852f001c99d8a6f02d2001419a80eb035e3704036861706ba0cdc1ac85a3052e0fcc22283d90a72007c1d943f3a4d602f403388050ac63aa214bc33701d609cc036864f0ca61d4c39686970d7e0f6c16e82a5052e4cb40fd81ff04b604f402785631c510f6e0d7836726a90d76139933b00da185c72b835d1ca20d642d186430a72096a1aec0eb04e64cec03683bb07e50d66075827306e20b9219ad33b0006352c70a8d2a800b05a422485850b3239cc0b484490b0a1664759800702d211242c28599066a188c2b9933b14de076c13980eb06e20b741fa8337094200149bd862301d609cc036923d07b5001619b82bf054a0d740d780bd0c9e1d4c3368697052e4cb4007800503fe05e41ee816f094e0d649bd44a79c3e0ad46b944a1866a112403180670eca36d40e492ac86b30cdc15f835d035e162c1ac80bd0c9a193c3a887530dd219b434b8297265a003c0bc817307ba074c8d943f5a67639821f9d2051c990f861ed8dfd01b235621edc0df01ae35ca1aec42b08463a5a1acc2bf035e02f4329872d0d7e4d520edc0031a8d05a6003933b14de01b40018e3502d234b47358e491bde39c413980eb085a13540ed86251b82158c42e84a71cd23a7c36d87530c9e02f406b923d1ac9076e7388def0c4624dc7364169800e4cec0b48df71ca60cdc1b88369176505a6003933b02d20dc41ac8e031cba0cdc1b481da86b3135497c8ded06d2306a0b4ce35000e4cec53785bf0b8a188c0b480eb066a0d641ed835d04e60dc416e82e5054a166430183f307c2037c6f68e03066e13545ea8ba5064e266a1f9cdfd1d76395c26a833706d22e921f0c0bd0c9e1d4c34b866d1daa13547308337265a003c0bc435d857e0d7472e8e5709aa24da1edc421085649ca1acc50d00ce39447508e971bea0cdc27b87fc866b111c9c04169800634ac19b8168853f0724948428d8aea332a0edcba5175a13540b5c5631dad04f62a7807c80ff194c05e401381c24a6a003c0030ba2171400380c70186033c0d180131b9e375c68e8dcb010e0194161938706ae378499c9345053e0a8c2178dc91aae0a9400e804100fe05bc06b84e11b8e06ec0ac831f1b42376c2508b7280ff000c68e83f707f637648d482cd08d9004e00380c7000601fc69680131c9205ac151401380fe04f431280071cd6000c69680130752030c06585d10b8a158c0ed831f051a06fc93c833500960f6473943359aca06740c388ee866739b473586171aca106c0ce83fb030e2462146cd6916f1076e0018d2d018606ec0e48177094d05c600e807c827b01fc955800680ff001c06380030ba2171403f8d39027a0c7c9b18e530546190c759413d80fe001c0dd86eb1bee2ccc19b8e53268a35bc0ce81da80ff01fc2bd8013000e031c2e885cd0b8a04f418f8171037e0a3499c934505460674018833307b6020c0018d271a96347c6918d1700ca10bc020818701ae23bc94683dd11d10cce00380c7051a0a8c018829f054a4d1499c85c500fe004c04181a3019e032c2e683330c86150c1d9428d800e05c40df85d10b8a04f418f807f0026033c06180cb0b9a0d64146804b06690a362e885c5063e0674146833707c2158c5cd43e19c1235f40c388de851b358c6f681db830e23ca0b8c5d10b8a04f418f807f00260ea400381a3018e17340b8828326724d1414f82a3054a00c40ed828d07b7190c2a191a2851b000c9728b7e83b70ea404185cd0b8a0ccc32185430c5505c60b88337051904f603f80130752001c06381bb039204f491f83db003a012c15181da87b7033c06180cb0b9a171419ac07d04fe150c1db41db83b60cdc97c84d50c42380c6bb8563030e23fa146cb311652158c31041db9ac637b41f08e5c827b000c9728d431a3e4be46959345033a0f8468b407f800e0d5475980070c4617442e2861700fe0c7c0ed934508362dfc14681bf033a2dfc09e816d11e50a3626a91fe83b717442e2807f063e001c06785890a4e188c00980b5066a06fc0ed83db066e033c31180cb0c2e0a321edc1bf0106068c06180cb000634ac72b8ded1c56012c21180df00ca0fd453641db8c2e106c0ce81db1cae37b46b183fb030e238a19ac5d10b8a01fc18f862300260ea400380cf0196185c5bf83db066e0a3609e931d082d076e19b813c80ff001c375807f039247fa0b4c50d00064b946a18d3d1a3e)))) (q (q (ReplayFast.packedGroup 6 0x5a46bb4035800a1b7c741800701d617142e8831b038e48cc04380d1084200d46f48e031bda356403282bd09aa158c8fd8623088e0f846fe8df5017a0fec1bc865707c61b0c3704035800a1b7c74180070b8a174418d81c706c648cc2e6813d02ee0b5c13f80350303150c000817d851a33420bbc0050b8a174418d81c72466001c07580d10dbe0674043816b0ac647ec311844707c24a040a492d911f20a3c922416b9c56358c0c388a304ca39848d68e0c827b03ac36f8e83010e13547208e5d1aee019415e818701ae4912003c0050b8a174418d81c706c61b7c0018d1d1a3e349c0039339268a48dc691819d1a2e0b2413281871159001e0018d2700ca347400286df1a3e06942e285d10636071c1b19233010e34ac15e816b027a0224072800701a200042108177095a4a4412183e71a6905de00280010006349c36f85cd0b8a4b940bb844b1a6a152c25441778006350c68f8d3d0a1a0fb209ec0050dbe000c68f8d1d0c2e067468b813d030e4b943b884ad1a7a106c1fd891882d7000c6958d1d1a3e069405d8563011203246a5819d1a2e05a62c2818705a21dac3b4413d8006347c338819d1a2e061c49941358006347468f92e51a46345c07d8041030e035c04a817501a719043a8866a8177000c6938d2b057a158c0038d4a816b185c8d4841a801703dc09a4005800a059c00580bb04c60a1413980b48177002c03680052442022c2e885c5017606e40c0802d0c9102ee005933b00da001491085d10b8a185c1b8831902fa2e6c9068259057602d400e80e500f902d6005933b000634e4695829f0ac6352a007c16b1cb9002e00292210116000c2df85d10b8a0c7c00781b9248e48e40c08191005a0a8c05a8169001634b46b28d8b1c9209e497a83051c224c940bb400b811606e40c0802d054603d40179239032203bc9238b9b244216fc2e685c50c2e173c069827904fe4c940058543027a469c0ac91a3092e02ec122841d06ba36dc6b78e1b1d5e0aa49714245805e006c1d1417785fa27fa0b4c005001e48842e885c5063e022c0dc8181003600840779247173601f4069413d852e185c20d835d1ca63ad46db8eab1ade02140d9813508520364930400b8116060407a802102ce2e6c91086170c46034420d84210892111c005835d1ca636dc7558d6f1d5e3a4404284a481a72dfc00186171a7234ac1ee856316ae352c311841a801f001400180d31a5a39ac0bb80031a5a37bc91085d10b8a0c7c04585bf001e4d14151802d23fa05fc0e281a11ce24c2c0ab8e6f0c0a142c8c384f51709003e0438def02ce4bbc0d38e2d24420a5c2e885c5063e2e6c05a8e490ac618943118e6d048a108c05e86510e86198c345800f0269034e00292210ba2171418f8b9b011604f407583550af60e9406992ff268a0a8c166802d03f647f40bf80cf034607140d0816902ae142c2374169852e185c20d83e106ba38dc6fb8d6f1d5e0da49a540d38b7e001491085d10b8a0c7c09e83a504fe180c2e683550a8609e41b882630af605a41ac83f502be3acc9108b9b0b7e173c069835d07b6118c1ef81a10822126c26943f58b8a17342a18069173604048fe80cf076e217c05d43598b9a171409e827f0a8609e41318eb301d60d649108b9b01a60d741ed83df0342029417143df8366488414b808b02fe4b4c017866523461cb405d868d243d0d6630b92f105760b8a0b4c57b000a48842e885c5063e2e6c30b835905764bc40b492d71bee386c6db8d9306d203dc34343a5800a48842e885c5063e04f41d2920a876701a403e43a5809a022c986435d874a2dfa0b4c0d3036639842b18d9f07ea03dc14b808701a605a492f4355800a48842e885c5063e04f4311835504c609e413f8035059a4bfc1acc371000a48842e885c5063e2e6c05a835d1bee0d64729435d96fe488414b8b9b0c2e021c1ef83dd1cc20d740d98b5708364bc41ed921f0d1e1c241d943db836637a46c38e0b267a0da434343b38caa199c05e813501ee360c06f8d9686bb36941acc36916420a2c50c43558c46001491085d10b8a0c7c5cd808b0c2e0d649a282a3083600b48fe835516fe0e947594359800a48842e885c5063e04f407580690c2e0d741b8835905b90e961ee8b5686bb001491085d10b8a0c7c09e82d3809e46ba14bc06300ca36a2007c06501ea003c8fe824f019e4bca09ecb9b0116000c6938d391a3e019416180870352001c6a5842f0ac634ac97f9339268a0a946918d1701ae01040b783dd16fd001e04380650006188c69e8243084602f432887430d16001c12781fb04020a8c69540078006149c2c085991a8d0016002800726760d5c14b8dde800b001c00282d302790cce5048a710646290209ec0031a5a0ccc139806d01d2185c99d813d06b348f415d42d3800e01b40028359267606bc1ae83a504e60ccc30b813d0576012c077807c827b09cc077806d0ba2171417082dd027a00741698258874b000c69c8e151a950d7600280072676000c2df85d10b8a34ac1998e0d029a36ac0a9806301f64cbc18183191b12197c02282fd0ea22a3c54c865902da044a09ec27301de01b42e885c5029a0c640f2825904be00a409e932725590d660038005053e0d74025835886bb09cc14b80ef267601b42e885c50c2e0ccc15d82e106b2007400c825904b60c6499381bb01a1) (q (ReplayFast.packedGroup 6 0xb82375c10902f51b7607580510db9064608081b9032205ea374c23b047a0bb418246e581b2010c1ff8098870f0e1c1c285d8817702ec3d682468dc709a424b46e1837a0d8a36ec27f07651b6e0fe8b7b0cb6091a36cc44700f91b5e17591c68dab03cc95a46cd80d6071c06846c780320eca362c4e30d091b0e2cc82e08d83167c30d46bf8b4211ba0b9c337035e05ca35ec56d05751ad6075804b07651ace0e584ac8d63072c8db46ab8ad6186a351c0ff02891a7e02e839e83af075c04b869da54e19ea089c04f0765011602282fd02251a6e1bf83a28c6b00dc0c3813c867318d419c424d892a1eb41264699a586075a34bc44506ad19d633a84968d1f138c346468b87fe025a00ac13723820052343c37b06ad1a0e01883a08cff179430d467780e648a2311c623094d19d6346867389c60ca2336c4970f5a125224ec60b093919ae1bd83a08ccb039c20880aa87030dec1d1437f87020dfc2ec466380ee1e7c24a431d81e211aa18ac3150b960c7232fc435244d02de00f80b682df02040b7465d80ca29b232cc0852659195e21692768017069c00543d980de0f62225c06f0895195604088a88ca70af494c465180064b92327c3cd238913a600184e880ef018403b45698c1a15a22b3c60d0acd135e30784d68a47177c2914173810605ca123c065048d02660408098852b021414a4175810605d20bcc08302f10256040809487cb021c1f243ad80ce0eb2125c0650495093e032824e84930194124424d80ca093209bc063026d04e603181388277018c09d43e3810e0f8a04bc081012d0bfe2f182fe89171784245448f8bc2123a246c5e1091912262f084888673184419c44d98c1e136219dc6110675121e2f084868a4b177c292451f8bbe147a290c5df0a4119363a586fc8c931d2c36a463f8e961c6a315c7590ce5189e3a186b08c4b1d0c32e40738ea201ca311c6c70d89188636386aa8c3f1b1c351461d8d8e19da30ac7150e25182e38a86fe8c0f1c5437a46058e2a1b92301c7150db116fe38a86748b771ce4393457b8e721b8a2bbc7390dad141639c871c89371d8c24d44f58ec61c8a275c7090e5d139638486b489c71cb435944e18e5a19fa24cc753093112a63a98682894f1d8430a44a58ebe1852250c75d0c2912763a085ba89371cf42dd40158c4e005224cc61f002904f606d80610279125e0328e18892b03ec031924a87eb183c99543ef8bca46d21f6c06f23410f9e0788504815f022405740ab811202aa183c5e9060d0966036825887c3023c1f7426180da098212ec06d04b9096e036825a84bf01b412f42a3811a0a8a14dc08d05350a8604682a087bf179c24b414580d60512054c0890151029e04480a6815b022405643db8bce12721dcc5e709310ede2f38494876b179c24d43058bd20c12184c5e906110ec62f28602874b1794303417b811605ea0bfc08b02fd0d7603783b486b301bc1db435780de0ec2003c3d5000d0d5600192c0863f03b48d643038006352a165c0031a850a7e0018d40852f000c69e4293800634e2147c0031a690a360018d30850b000c69541818006349a0bec0031a3d05de0018d1a82d7000c68c41698006347209ed33700ed04d609a8187030a3eb209acfdd0312408a05ec56f082d02ee0d78065265d02de0188240816b141c237407d80de0ee201ac0f108d9004e38486c0801f0b0c03281af26aa487c34587430d79001e00285d10b8a0b2c00286df001e4d140ce800724d219c2003c005000e48449098365019e0d84007923705a2161406382a3003a021c36f81a3038e072c99c9345054a00d41498001002605f201ac003026a346a009c005000e0d940678361001e48dc16885850002031c151801d05924d140e592132422000c97280b505261a62007c00f199a003c3388005000e0d940e382970396068c36f80030b7e1714972884709aa390472e82bd265e2cc4332816d0e5a23bc346819b0242487c0ab8aa10c0a0c945cc400f800a001c1b281cb0346033c06383612426484436f80bb0026012c01a800f06ae161416b807c806b001436f800706ca031c0d180bb019e0d842e685c5016e001436f800706ca031c0d180bb0026012c909921100f9003e26a91ff001d004e002800706ca004c9c383568027001436f819d000e0d9406381a30176033c1b085cd0b8a004c01a80b785ae09fc2c28180806b001c00286df033a004c1b280c7034602ec0678361242202dc2b191fb0b0a0b4401a40b782d637b201acbd7051629ca009c00506ca072c0e383530c2e0f7426a869b001e35dc31181870836238a003c0050dbe16fc2e885c50636071c1b180070026023499c9345246e0a8c0ce82c9003a052405a92d902a218144a885d10b7e0c0c01a83dd1196246c192889e806b234445183251269004e00380050b8a174418d86df002600d40ce81492635004e00285c50ba20c6c9198013000a071c075804b24a20d8a01ac0050b8a174418d81c724661b7c2e68617033a00d494880b70a9600041ab85631c5637b46b18e51030e14a43b78931095a0f7420d8916806b001436f819d000e17142e8831b0c2e00d46e38ddd06ae355c311841b1bb2143427b83fb027a245201ac0050dbe067400385c50ba20c6c0e38363006a02f40b48e02817b067405e816989aa1db409ec14925b102f60648e5d001e) (ReplayFast.packedGroup 6 0x133c19c47a58f4a1afa19cc6bf06721e9669e8d588673358c08686bf0e160ce44378025002e0e8c25a85e500d220e42a6878f107a21ec4278451072a11d44168489051a1bcc2828bcf232e1e9241cc70b1ac6043419c886f096a20e443c884b1ade20da41ccd63021a1afc19c8025002e0e8c03780690046220c41c8831107a0eac2a982d10efe08f43ce821d21ca0f2479c48838e1612d41ca848f0de61bb428286f911063596289851e9107213438584b508ea4794685888290df1c2c25a883310d221bc1ca854d108a21ac23a91e523a2122a19cc6bf0e16358c08684b508ae20cc4348395108a11d424586f30dda141437c851f06720f0c6b44d639aca1afc01280170746358a6b9c86f110a213c6b7c47523ca47443b84d6586ce1afc6b28d6f0d7e01bc03683c30792357c8864d6f807203742fd826900ee18f4271832e9adb09a48864d659aca35a606680cb00d2009400b84ed07463dca6b2c6bf019a032c0378069077613b47be4d6380de358c1e183c9205d358e03780691df20eec77b478f8aa215343c74d6188ae1fc26afc025002e0e8a6acc06f00d245a41e18f948e171c2c35f806f00d234f47c783c322c51e3e22b878e9aaf11d4243470b8d7e34f48ec85f50fc60f343854d558bea35023dcc7b9043e207a385c06f00d601a47c78f0f09463df235fc70b00de01ac0348d3d0d7e3e3c7878f7d094647843f146bf8e1647643858d3d0be617d430486bf0efa154c6ab87ec8d7f0334060806d04d21afc88d4d3d819a032c276470b9aaa1c2c06680cb00da13b46ab8d3d0b42446a69ec70b1aaa032c06684ed1aae154c2d0806f00d23e248af82691a79355e29380cd018201bc036846f0b0e446c8af852922f135563858601019a032c060806f00d2009400b84cf09da35542378f8922be0e8c1df914e9aab009400b80230aa615343c487ed107221e41d18d41072a08fc3e4821f21d51c2e26784b51a962e4438587ec9a9717d41d84d47a3a2121a6a1c2d104793506036806b05d60c6a385c7e90fc61c2c3f04d3d87561e0224ec5f1093a4792385c47523ca13ec37c870a9a73007412c4d358ba6175c10a40d381b206c40c484d50d16034c0ba4d3183fa34b616282489a5714e44774d2784160acc150417581f206240ba4d23841e09620bcc4d502f1347e03181b525f5347606080bf06fa016c019424f857a093a68dc5e9232d346698b819c9a2f0c8c57a415d80d601a40fb815c9a2301b412d802901a1343e3a387190a3d343623d83a09a170e54665c5150a3d331e1c9851e998316040004c998986306e1ca8758890b16d4242852297cf1ccc2c9457b86a215ea5f2c19d0336014c05546058c0a1c7a2bdc093094215ec2014bdd8e321ccc2c74bd78c7e1cd25eac5d7238d2de60478089005600645bc4bd38f9e04443bc4bcf843a14925d2c5130bbe46721fec3fd1f7a0fe47dc43fd87f60ff48344635834a18d25c8c5f307612de61d1841896ef13448ec4b6983ee057a5a9c1f706e12d361cb851e9667085c8de4b318c0e121a4dac089011626d2597c7470bfd2ca60fb8aa186ca0dc2544c56b151129c6044808b14e12a3e80c81871f412a26047808908c6106a4efc08d13be2a240c3818920392a264ef8089011a3e940c28fd494e307c40ce4a6f87ba135a536c47709111bde31086f6948300dc03b47378e6e128251cc4a11413141428f49df811202340458fc72116062c80742138c220d0c109491d8a2a148248cc91d1232407c0c48fd6923b247484649db85a60c224e2c46f083526d60f5819c933f07ac1b8499b8112022c0f6819c92930224045819c926f18cc244473d8e7a1d6a49ac75d090d24ce2ee85ff0e8e24c638c862f0b5e148248ed01103163f2248cc185030e3e9a48bc26f02e12456101826f04b5240e02b80aa91f327141c989b4867316a42da84ae84270a2c19c42118422084c2ec48ef840609c412d48ed885e0de429483ac91d3021c2168072844b099c0fe822491a3049418448a9888e0d62451c5a1087211b244fd17f223e14a48b248678a2a148a42fc3fb07f23ea242ec6310e990f8e26a83e287cb158c1f2485ba6620252423c0f701f63e72417c10923f920ae02e8032905314642fb85d88f470afc10087a3049d20460628584900b0314400c25b0ffb00741d941038382040c0a247ef888a0d623f3c0a503411f7e55c834d14711f6e1a78902874f07dc1d347ad8d6614423cfc8f706962e8a3c1c5130a411dc623a84b709111dbe09083048edb172c3b5c12906091da62e58304820304040bd43a78a22142c3598370873b0e7400f83a68ecb115c3b1c4a10ec318c42c9475f81ce02aa1cfc40b06fa0e7a3aec60709491d6637787190a3e16d424347558dde121a3a9c2eb060d1d462f4861a8e9707c41b847438e1a13ea3a0c38d076d1cf637884888c3b1874253473984621b5a397c12d07691cb62628489090e04341c681a1083e073c22684fe8e4f16f430d472382460f7a382c57b0e091c768e680d10112067234ec1d50d3a025238dc647256e49b238ac71b035a1c5238dc71b209606d4850471b836606bc0db904c8e2b06c40d790628e2700fc03180d70e26002c320c6810c811c4e0c580948b07166c21e85828e130704081817a8e0f15bc20e46ff84f64daa37ec2dd05c6166414046f58d56))) (q (ReplayFast.packedGroup 6 0xd347314e79864e260273bc4c5170139d62de85c10a813936726871e92d3087c4b44e738e9a16ec2954e718bee0c6a49ac5e1126939be2fa8e649cdb118c2844e6b85b2034272ec5f71cb939a62828cca80ab01540574e658aa60ec2731c2211c6d398628a860d147139762a683b09cb70d4450a4e5786a20d2c5004e538a2a331a2dcc71f0e42188430385b905fd26ae19289aa93cf0c8c4f345b98b72123261acc351ca30c8c58c4e4d8c0e123a724c5ef183126c619189b09c8f0c844de4bf786462fda4d2c325134925be193896e87c310dc1f04e459c8a130c6524e45896e33923aec75d091d390623a873c9c7f0e5c6ab49e78642279a71dce3b15d5325e23b8475192d38ee6058323192538de3068515253d38d626085fe9c6317fc619c5ef16e527d64fa8c3288e313f423885fe8e5f0e6c397472b8e5618fc6654e2d8bba177c5864e2b899213046524e2986822eba711c1f11a31387e0e183628e871c0c3a14971864e25c270dc323064a26ca70cc01f047d38561918b3e9c230c944e64e0d864227ba705c48f090e0bf42424e09864630a2701c10d0fcd38060f080d09b6f16a42ff472d8e8e1d3c37786150e591f6e1a087da902f36dc40b4dff891a37f6303871e91af235c1a58ac69bef0c8c61a4df5864a27da6f8c323180537be078846e9bdb0d3c1a389129bd3236c1a58acc9bcb0d3c4ab461d888616120c7c61d031d37862898a389bbf115c3ab4ddd81e60b926edc5f30a81376619089949baf0e543ac87469bab01741d14dcf83a6477a4fac321064627d26becd7d02c5188e16780d086db0d1c311836c9b9b0eac2954dcb8bfe17bc57c4dc9872a472a6e3c3570a9521ee25b811103a621ec3b84dc38bc6044439e4c0f8646303a6e0cdc11851304e1918c129b830c8c67b4ce383ee1432610cce30646308260ec323183936f61a0834f11f536ee0e987569b6f0d041a788fe9567169c31749b1864a26c2554cab315520d144644db59b6a0d3c1a389069b6b23341a58abc9b63115c2c948d9897a319a27cc4bd18d113ce46c84f309f238026d6c341069e0d1c47a4ab386960cfc46348d99bfe13dc762481795660d1446c48138c1a2c6234cc0db0d311fc60e481448f4706cc3d140bb858602ea0c6c44d0fe104561a2818c81f303e408a466f80ca19ba0d8c813102d05e60d88178844b00ec112468b81b21a2a451c0f311451bfe07986fe9b5706cc9164659857e196232bc0670cad358e02e8d628c4b00fc3124da9838e4b32005c06300150f6607583d88cab035432a4da782fe00bc91c80cf24da070c002410b838a042a6d2d12b224e0efc7ae4da180aa09026cfc45509f502b607280ac9b3313342844d978bc618441a084a09b2707dc2854d8d83e21432265c4cb23b1362e2a88b909b1300b400d823e9b0f080c12e4d858baa151a6c1c5d7063535fe137920e9afb1a8c0b24d7b83fa0994123424f8402093a3cfc79f067e0d144834bcd925a0d145e64d778be217bc6804d7381e603bc2874d6f81ca0ad417147f1878620b23dcc0eb05c9193e3dc8f8b0c9e3e423dcc7f10f71321e643839718b935b67fc8f7510b700dc42d4bdd97ba1492085c10b23f935a60fe82c3048d358e13d82af1ac3081411e4d5981b210a40b74d558a3600ca34ec37b07d902e605c80b3030e0aa4020869c8db314c436c485b81aa216c03b48a781b601da44bc897114e22bc10f88bc914f086c10e88d4912f22544538221112d0b7616e856d05c9351e107825a9a7b015c0534845803e0d5a419c845106612fc4184845898a12ec4224d2d8a5234b2442c3bb1f11220e23b848690f71bbc38684fe90f311dc3aa486f8e8e21ae37791ca8eaf1d5c27f486981ae1a7241ed1c3075904de0da84ab026d20e61ca84b9228520b68a383c922c118960c586248cdf021410084988c4b035c04b4115807e062408a40d38c4a19ba023c04701a5208e2b780a690433cac79783bb1e59207e037806910373dfc7ba83bb1f151a6634c80768c6718cc2ff47a58f4a0f3a40bd14707964592409c3bf078a45523ffce93079239da3f8c3c5078645d23f6c5291a611fae15e92928db7099c36d47e99efe0ef47ba47cb834e07723e4c0cd00da01a4012926d0f8f001c14947c3a18e0f0c86447bf8d322dea3dcd161079a45923dac3d30f4b180c3a745498b3a157a2a2c5490b8e15123c7c1a721111e162b780a5083d0a660d682988e1704c40ad46bf8442149219cc7a50d7e0ce42a9870b0f091e2628991e50a3e1c6437d47859ac21fa2385c70b099e1e9419c85510c0212d4036806b06361e2417385e30f0a20cc422886910d61ffc23a85130c2212723c2c70b099e1afc3d283390aa6154425a8457107a21ec442884f105a35cc1ca85130e3e0bf429143398e161e9419c86bf00de009400b8023099e1e143c7881b0fba204c40b84571aaa208c2a683a3103e08fc3dc8821072a0eac872478f8e16133c3d286bf00de01b40348025002e0c843c487e90fc21f8c22b87f10a9a1fb43f583a307560e546b68f6a8f131c2c26787a50c0212d435f806d00d6355418d87c30f761efc17384570bc211d43da87cb0c2215343e387c90a2612723c2c7a50e1612d435f87850efe1e3c3c387810f120e5423a8d4723c920b603580690c0e18543b884fd021a073c0ad43398e16) (q (ReplayFast.packedGroup 6 0x9026a0c475126f24dc2ff48738bee3502419c5f70a9512de419883f096e21ca6d6d1e3047d2aa66d68aa89bd337b46f44707814a1c1a464cea1119138b62f18e2c8f7f17d45bb465f858e197a103c0db0f7d013e0278206a593177c31749318bbe24c2962c231238d4b060a282ef06094afe26683dea57b18441a2862e9b2713346c952bb83a613f295cc05700b6066295bc0cf0b094ac6044808f08394abe0d88f90a55704fc18d519985164662954c5f704aa3f72070c0e101554a960ac81a0a01f403c54d52a382820d8a950c1f103414a6e2fb8546970b453c5c2529988fa47f294ac12320954a4e17991fc9aef06f40cc4b459aee2d12723c2a305752aee7238ada934b269455d529185160aaa925c4c724954a2e047928a8d17010c345528da5b60dc2945c37d00654a261a18341142949969328c60852b158c14a5287806200b48fe87af019e4a169368004a503175c182514f8992453a918c0c3246149fe231875e853312ac14c5229864e2652752d2291d4a31ca5d9c34306922eca93ec5f724d6176293dc7f102b549e64eb8321182d43ae75c8abf157b0c944d44971a1d625c455e527781860d8a08ec11d006549d617682ef006549ae178926aa4a301b4928466580ae1992939c1c902c525a64b491e4a4e329ec53984dd14d549ae1798032a4d344cc89f8337216d3ae61918eb8a4ab114427f49ab9356495264ac4751929496643a886509ba215a70dc4c3108537666ec8e1b13fa0c8461d5169a2d20c8c92c52678342067c0f091fca30f131c8c352658722324a930c0a50835497e0908308a4b7175c18b4b85970a2d9292cd1791812130c6125179898e45e292bc1bf09d938060f48e009cf306740aa819e9bb339e458f49e7930237644d949ab93ce26ac6125255960a25dc1938ac2a4a7114c3b1518f88a2463a928c06b01960d8c18a4b458bda32d24c2c9851689463e1c884c322992d165a28aa4930b26148c7524f89822bd28ddc4c11831304e6098b1896772cec6054e638bbe398c58f43eb88361c6c1f591ba94bf131c2608a5ea49b131c2608c68a49713045ff4c63898e13046315247880e186a783d0691e0e0f0c8324e498bfe0c8c7244ed18bde32f22b4c10303350a0e1418568962f17241db4a119da228422b4c3d50ad127d64fa8b16a48b088410f8966a47f07b4288523d8b96476264dc37b06b90fa622183e888ef11dc23a8c9aa47717dc2a15215a42a29aa91ad023238d37362ba8dcca46715c430d472b85061caa382c7051105469e8d391e8a46303142774bcf87262f3a914c47708f231b2153c575054d1196232845f01a1489e1918b0e9c13382458752258bde32c270ace151539488e0919312a43f174c23d8fdc9aab14646aa42538a36094c2a3521d89822bba90dc3990769486602e83a1242f00c411e520d821a483290ac5ef23e148361c683daa04708b411a8032983b2a9c1918b46959f408c5674b3b86462baa54ccc1d15fd1cde59d83231531159e6fe8882854f177c39b858f0e661c64394891d054e159a395c72b0acd466e2ff919b123925a637c874490cf08844b447059bfa219a200c7050801481605081a087d3023c1f44961843e25828ffc6030e3d47ee540834d161d25a64b48a14958b2b141a48a0ca3db09c41d851dd80b205c28e8c4550ead473666883f5197939862ef8e60a38b048c26783de8acf14542b351c3868e0d34522447f806211fa8dbc4c31cd138de2ef8e36a36b37f429251a3a34613ea42ec85d0b2546ce8d184fea35f110432351ad886e191a8d3c70109b1468e30a873a8e630e4449a44f589ea1cc28d0c60d1a0d467e2f78633239546761c891ca81c7066c0cf80e301550cd600e83349f7b16ac49a4acd8c1a3ef2526ca4d159a0d24509518f92d60c9c5484b618bda2d828c3c4c918f92e162618b84a2f313246005169a2be2c142618ae8a2bf13242638ae0a29f131c5ae498586460c944c250eb86460c944d349c58112023c05f80c91389319663284c3099243aa653c4570e85319663284c7194d319663284c118f544ae1ab8544a24f01ac0348160994f12e465350eb897a31b2863c5ed17293b5e09184cf1dae0f7a850c12323ba240c0cf474387ea13743a1508d94060d2455d508b8b0a1502831cafd09ba2be2567cacf06922852508ca1106922b224acc96d06922562826c1bd033539e673c8acea097022c044819e968b264c1908b44a05f17bc5b55023868e0d34527501f80c6499a80ec12325d91ade2fb86b6a02310f4237500f970a0c8c59e4fdd8a8e150c7ebc44706ad3b1e2678ec69f9315441d84fbd8c1e33321f7c55107dd3ee6110834d23793cb637887349e1f2f5c2c94d5d8126357277bc15506e13b5e2e491f69dab453c8af83bf1f113b461a3834d14913b1e09183da9d8b15ac33f4ec3869a291a4b1c221043e258a354c6a90b6f16dc17f4a4d868e0d345264ec180a63aee07280a69d730c9c4b94a0f958e0d245074eb5869e0d3445e4eb3864a263a757c12307693ab68cd85fe92c308844b043a7899a0e9a510c22114413aae23a8e69872a39a2598cb310e3d3aa623b8ea588ea327272bc221043e2572464ce57115e0d244644ea1868e0d3c1a688b29d3f0d342524e9789860e542434e91872a384a742c1ed0a193a0e1cb87589cd339a437984869cc7) (ReplayFast.packedGroup 6 0x3d524b6ca9b143a08845c0481d8442293a3dec96d1cae26b2005d25d00151ede1e183bb1ee91e6e26884e683a7007401883a2822b074c08a47758eea1ef23ccc79b0f6e0d0c3cc47dd8242412a35ec7dd0d792056191881c8eeb0c8c40a428b88ea12ec24441998112022c0cc87750516277a3fdc60f0c221fea3cdc341069a1e6a35ec089011a1af23eec01900521f7411f4d6f8b9617542a04a8f951e402a64ecfd1210e062480c44d988f2136260bc1891fa522362e58d848ed31da41d846c7817e1b1a3d3cf470ac63d5a145c7a7111a0a2c4044abd8462497a420c5ef0d733ab466542fb83d6048c3f340a981ca02a209cd32b157a0bec17e813917ae32c219dd2c303bd04e62f285e718da210455e8139265604342f29323182e066c1b8816706a62f2c19d86b90de21794657839511063272420c139021a2af4991819b10820bf46f183691c1e070c1b38362908304e40868abd064238f499181a101ca0d9c42085e50bce1864169885313ae05940ad827b09a6050428691b91add38f62f28b709b1317042de85e50abe155413a854a86db35141b68ebc9a57072c1b24d1385921ad255ec5e915f1270627b81ab03b9195699886549143152c2aa46db88ae2bd22edc5e50bce07dc269436d87863a8a09cc6db265616f42e185e50bd20db457b81391d722afc7648a9706de053c18c413984c61b6c2ed814f02b23af46df8d4501ee00e406e80770c6e1a0409c45dba6563b221b6c1cf265617942ed82fd11422af49918d2b03da305c5b889c106a63624689836c9b1317942f384d2957b0c8c45082fd2656179c9a089c106de30624e0c5bd0b860c6418b814f04de3882450c5e513822af40888d2b064a07ac4504d2b83d64c8a36dc5e51a560dbc36d8d891c7a2af693c8323157938f62de85c30bca179c13a831b268536262de85c30bca17a457b8abf1d7209d418d8a968db734ac1b780ef265617942f4814f029a3adc69f80dd0072362457b8abf1d720c9c13d827500ee388471e86390db612a416282251d9e0a9437e4d89a65617942f482fd1c4209ec98c89c1047626146ba8111054a0c4442d82691c7934ae99585bd0b8617a49a2814f029a06ec75b8d3f268e0bf4710827b1b12051418b8d2b266d4d1e2de85c30bd22a5c18b827512e609ac7108d2b040608fc74d805d077e3a029a2c5bd0b8617a418c8a970b8616f418c85e50bce4d0e5b8934186462d6459c811103d6239a99ec5990abd4cde1e18e9a95bf13244e14a0b92ee2bfc10e8a0a92c7258c53a821b13c1181620186050a4927062f285e70bd22704636832515bd4cd62d0855ea65f07c428547b18f62147a996c3cb079a39f2991c5e50bd24c8a995c5e50bce32fc993c4c718dd1f0619187c0a64b079c0e5850aa6472bdc2f285e718da04444955321927a044463d531f8bce0e025e9c1eb02c9210608685e50bce17a48258bd31081483e07281a08bb31ad40b2430b8a96348c18585d8841b483c12c820d238d4c762ef8208a5230d0c948531b8eb22cba98bcf3d078a43c2341c01d0d0502be02980aea62b114c2c94f0f84d63c3c292531380c2018c0338f08a62306b40d28f00a1eb4c4487a842921e14c46212843322011c3e2f784dd0e1d038602580e0a61b4a141be8004a617342c2638eaca607016c1db51d39aae11d48e94a6f88f229ba980c4490b094be62318416a5eb062c0c28fc4a4b7172492d501b866e2f0a806c43906b13f662a986089f973f2c0c481851fb13f2e7e5818b211d297e8068fa28f57297c3d5500da01a061c80d52f39f520ef47d5496793da25fc1108966961b086c10e8b0c93ff27fc54e821b143d27fe10f821d13fd4bc6068802904b14bbe01583a0a5d700dc0208f42a5874b0c03b52e98c36103c36092e781e611b2972c22117ad4b8e06180cf08d94b7e2668164820f041c0a252d980364b627e3c08501063f1a96ec56b10214b6601783a09b03069c6c0922ca5af082c12c52d3847605c4968c2eb00b20c12967c273076542d664184cd19b52cd659a8323152542be02e82409c3749d4019811906092f5e2ef89330b52169c94f468f8b1a2f5c28f432b9ad21a3c19549e782520c22432c395098e209e7568524901f279c5538321168d19060dc817a84bb15ac2b782de841f083c12e43f181da01a40e583f08c4b1894320800a8fbb0b3412047d380d601a496b477b868a47c2276c6ef0da5008641380210fa60c8c276806d00d601a43f9831509fb0dbc0ad402190ae209c27e87d306460084276d2510fb900862f78875096a033406584ed00de01a4407863325a6048c010877b24b221940b690af1e420f0c3a149698e9e17fa413d25925a113f6035806902c213f442b896910ea209c25f91f71121209e27e87d3019a032c2769259067222441918827024600843bd880f216a05b443244fd90ae043443a806b00d2386c42187710dde1c340b181cf24b213f24b4d2d924b24b3c42b88650fe611e42fb888b12d247ca96cc87509924b3a010c0cb00d601a4010817b25af07ac091815aa5ab01b4035831487eb05b41fa433b85d20d0419d52d390ea01ac03488430ee20434088815b03d61dea416c475095d207e40f882d031a0efc8a852d186722242967c8910bea1fca966c111091d4b2e036806b0baa171c18d4ea185ce126a6f6c2810592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc0d481b31f3e3e6c0a783cd1f610046223800d266e006400840bb81e609fc00680690d8e4b847db83b3003e1b747d4831f1f4202ec7d181fd06ea0fb47d5437580fe3ecc7aa83bd1a5a3ec434881510da23e6c2558ece8177003403480f304fe1b1c9708fb700fe3ecc21a83b3003e0c7c7d085a10a6e421c9a1855f07e63eac8ec80bb1f350a561b3801306de3e7c0d5924307e108467d281fb037b0b0414a407f887603b403f8fb10a0211bc2d08fb480ff3ed403f813b9f561b748dc407f8d2e007c008c3d91f6900360d1800d1f4600447d7801309d63b7c0748f9f00fe3ecc0e481cb038a3e6c7d38f9d108e0b0c041926f089e0dd203fc0111f5e13ac76f80e91f3e13dc2138013001a3e8c03281a302763e6c0e381c11f4e3e74161808300fe1384108413b80223ebc21384eb1dbe06f47d580cf0afa070c7d38533027515f60068fa309d63b7c1698fa103fa3e740de8fab019e125413286670c5a092c299c52706b113ae0088faf037a3eac06783c90d0e3ea21bac3691b0108461b481dc827700347d180111f5e004c10881a3058606f47d5865d04c604ea108c1bd1f56033c0438fad07060d5a009c0dd01be004a0dec0111f5e04de1e1931f1dbd00467da80111dbe354c6a780c304fe1684170919725c500460088fa7038e070c7cd8f9d026e470424a41379f6a00447d381cb1f66070c0de8f9f01b604dc7d583751f3a020c0068fa300ca068c31e8b7b1f42084403f4375886a10b47db83751f5908460068fa3057a084209bc0111f4e070c7ce8083037a3e7c06d81cb1f66071c7cd88471f6a00347d18431026e0a648e082bd0c7a3e945bd81b91f4100467da800d1f46068c06780c3058600447cd81c1039206ec7ce8fb31f3e020c06d85a106d213ac33c81dd09e211ba275c00d1f4601940d188e900e63eb421a84311f6e3eac1bac3830db100460068fa30586068c1ba80111f3e036c73f4375801a3e8c333862d04d200347d18fb51ad2125c7d082119f4a06e615786fe831f166c237414384220a8a03ac0cf018611ba009cf9f01d23b7a006c375001900460dd81b920323e6a006c013001a3b7c0a08010801b01d400981bb1f3e036c03081c91f6607047ce81c71f4e00340d180c300ee18dc31d86950286096496b81fb1f4a0afc32c8435084e0a941708fb70b363eba0a1c141002501d600980cb018e354c6a7803b007a3e847d4820304b609642fb830f028620aa009c0131f6a063c7db8f9b00ea091e3fe820b8a72096a0c7d22d018600741d980139f36004c32f8f9a80273e7c0de8fa7037e3ecc0dc8f9d031e096c91685271f6e12540098666831f3e7c0de8fa703723e7400680cf0196031c6a68d5104163e9419b8e0103ca226c4cb834b031d04ee06780c3108a0eca008c0c31a710036061826300223e6c006813b04be05447d88fb51b0a14e4979413b802205047cd401184c6003400882631f6a14cc29c8fb700eb3eac21980c31b0a3ea41dd8faf048e43847d3401184c6030c400400d9dbe3ed400688ef107900367da8edf00c2068c06185270a6614e429b8fb71f5610cc0068f9b038e07040dd8fa71f3a3e7c163808301b60efc99f92fb1f524a5c275857d0b16004412c92d703f63e9432c82a505c1004606580c71aa6353c12b826b061e050c4158fa0801b3ed42998fb70a723eac2198edf001a3ecc0df9200801b3eac2558fb70a4e068c09d86690da20eb403a800d002249bc160933b1f4948b69a2825aa403197c7cf4dd1855e0b8232fc1cf0266056a321c1c70289004e00984eb0cbd0fce18880e90c860fcc7d746438dba3ea4321853913830eec7d5464384e6190c12d483d84d63e821f8c0dd13810dd613a8fb4817710ac05d8fa701d23e7c0d383751f460fc434691c1027648b42558dd1108d0fc60fe8d2d04963edc21e934086eb09cc123c0ed01d23e7c0d386c724020ecc1f88fa9003a3ecc1ba825b0956149c123442b81763e9c0748f9f034e098c13286c71f6a3e8c36e80eb07663ea4215801d06ea096c29393191f5e0fc47d984ab048f20f409d40bb81764c7c7d740098d1a4b1c8e09283001248b205dc0e91f3e069c8708fa303fa0994161824701761a347ce91c1027612ac6e8cfb3038a3742870c0e906a60fcc7da40e99f6a438413f80e902b236141d98fb11f52007c1e383ed1f5d43868708faaa69b3e6c1888fa683ff07fc15e826704914d2e0758edf01e64d261e18faea68f04ec7cd53458a663ed27aac26301da044c7aa53438a72201403e53418a4e161c2cc8fb4a66f01a407580d0a6630f0c1e28faf0a023ec2995c0f326463eba15fc085057e4a0a991c3c91f5120ae1bf882aa63f3ed498cc3bb0dba3ea2961c49f1f3649e60a78fb08ffb03ac3fe442b886210ac7d951b9877a3ea2870c6dd1f5205641de8fb0a10f09cc69ccd390765406624a8f9c885710ac2128fad1f5e023c1f84f719aa6353c30d4f5785a63d561328fa09d9f14a41ba84330759026e04d81a09d733ae47b883c322993ae61dd83bf1f0d37066e08b0e9ab7387470983ff1ab53ab62ad85a2990f321c6764d5987fe356232dcb7b0cb634c21cfc0570bce0e7a71ec2cd05a217942f48dd89c1f016c0984de383fa02ea6ddc5bd0b860c6a6c2c0510765293e02b931e943b0df41d149df869636ea4d6d0e104d6) (ReplayFast.packedGroup 6 0x5923c6c4cd0e451e2e0b691a68ebb472405e4731877614aa37fc35d22c91b8e23a87308db737f428f46d98be64762368c3510eb514ae289852a849309248ae46cf9ae611b428446cb873a0e8c02b841a8d93115c8c146c799a205b44aa46bb93ea26c44bd832715911a9e5518b4306462e7234ccc1d17411a566808d090aea341a0c7c43d031d05ce6d5934f02e51a4608486408d1f0ba41a082fe8d0f48f48e3467981c2056a334d1e30dae04940b845b784421c6435385b70a41199e1ca857c8cbf12fc8cd40df81be49ba32ec38d1081189681590bf1fde416c87c90ff07f6189232cc395072630fa32bc4750bde24da329c1a7027916562ca861a8c7712f426e91e68c5b18b4459833f116118b61a4834311e9165e1a88345146d0afe22082be8afb17843ae400d885e0032299c3fd20cd13f627e8533137515a601b804100863cda29cc38706ad14de0d386988a670e4447c44fd872a23e2275c5511a9512b6139825a893f42ec7e982a9218110b67e2909b055242521f1c42d07c5113e0ce8053033510ce3ad85af0a3d10ae8ba915507923e42202c4c1075639cc8f9430782520f7c2eb847b08fa408c1834401a19a42c40c38ffc87e30e1c1ae43e5899e33aa1f0c6db15dd0f664d6826904ca3d0a1d6c03105410dde016801b04790dd623d92a886b70e6c1da433da5a21b5a19bc5ab0b4e1cf215fc37d24d90a5626e8cbc849f17242eb831884933ae41e48f7a842315b42b7846c80034c04000420b8a261a3a100c3dd080229ba0e6c5750b1906e625d8e3e836f15a40ad41a98b961dba074c3492591021e0199191243502162b7926080ff17542e383168027070c6bb401188121d7c00f83e0801b0ddc1f2400980123eac9a5800c8013003406280091dbe1a1c995400f94ca1b8a006cfb5010e00347d18539041500360048edf04d2021c037807f001a00447d080e91f4a1fac3449297001e004c0e68fac802700447d080e91f4a01fc3f58689252e003c009808700de3ed400680d10f1614c47db85630f19003e10082bd010a004c0078faf010e002476f80610842111421f844703523ecc7d68fb71f4e06f414a935e81d3003c7d78fb500123b7c6b193228023003c7d7808700de01fc0048edf001a0042009c00f1f5e021c037807f1f6a002476f800d04c609ec13a8fa11f460046008863714ca07fc6988fa51f6e111c5db401180123b7c0098b7a801f021c037807f1f6a002476f800d1aa6353c24f85a108723edc5db846f1f4a0b040088fa30402003c131827b04923e84532803b0c6e229c7cf85071f620f2c275400f801a3ed4043843900223e8c00792b4802309d429c8d10801f3ed42d080870872353c6a981b9093e3edc006806f176e3e94160807f05c208041b380091dbe0034131827b04923e842258a650076022c31b8f9d114e003c008408780fe3ed40048edf1aa6353c7d580e906ea127c2d08fb7010e3e8c16281b90dfe0b847d08263007607f412481b714ca3e7c31b88a68373465c2364087810e0dd424f8fb701d23ed4004800d00da09d497892ad176e022c0478fa51f3a3eb42b18807066e3e9c18884fc810f3ed41ba85a1010e36447d140879f6a0dd42d080e91f56002476f80871f5a06e41df8fa88373101423640879f560dd47da85a101d2002476f808701b63e7c0dbc0091dbe0f1423785071f61021e0438375093e3edc1628fab08663ed42d080e900fe002476f83f1078a11bc7d893310a0e3ecc7cf81ab0cb904ee963824e826f4b4c6bf40e980fe3eac0748fb500123b7c6a9813702760b842ce875104d608ec7d0413b80123b7c7b882b7107904de7d580091dbe4d2403f80e9084203340648fb500123b7c0068d53093e168425684371f6e0b847d98fad026e00ec7d082b70cfe157a09bc2a50b4204ec7d181371f4206e47d285630ca504ee09d86370d2a1aec36482110cae0afc7cd413b86f204ec1d686cb0d9e4a5c8e09371042206dc15f93468423096496b8210857f06dc1ad8311058e3e9a09dc0091dbe12ac7cd844f114e3e7a09bc2a51aa634c40fe8689252e157c0de867f05663e92074c0cd01923ed40048edf001a098c13d82751f423e8c01d80e91f6e34c43488a650da218dc4538f9f07863ebc25684371f663eb432b92c311d903a600481371dbd01fe0048edf00fe3e8c0748fab0a523edc09bc49f269103a629380e9201a3eba074c0091dbe149c1e48c9b1f5100460088fa681771664172407f8a4e3ed413a807f067a3eba03fc527041604da008c36f1f3d00267da827f01d23e7c03f8faf002604ec7cd81a700c603ac0088fb708520b4c1d98fa1003e02ec7d593431f460b140048d7a817701fc1ec401180fe3ebc00882be80ff04ec074815f02763e6c03f8fb301763eac255827f063e3e8421589d8857f1b744e08fa882770afc0a8813b1f610afe0a88fb1057e3ebc05dc0bb20190afe36e83c71f5106de0da81b72699082e7da8275057e082a05ac0f10b2e10f405a449f9f6a10f46a98d4f093e02ec2988edf1f560efc275d2e91f51127e7da843d0b2e161a1adc5a104ea0c446ee835b1f4d113e24f927888630dbc8ea4427835623a21f9c0f325c10a66218829887e309a47ab8ede87b34c647d743759f5e04de09b8faa857f00c41ae41b388520b1c94141a980ca004c1348497258e)) (q (ReplayFast.packedGroup 6 0x47dc2eb921b176a06145178be108a223f42ee857b0c1e2f420bdc129061201741c6817923c61fdc3b585cb23ee085c17785d700c605ec51b880b0066486c0c28bb91202062e22880930c0905ee094830923c61fdc3b582ef0bae018c0bd41858252478c07181eb0342040c33c417b80ba0e3410b87d90066486c591845102f61814048926682f713242ef8525104e14142d384a1142e0d4446f41798252478c59541358ed6175c1da406385da1daa023c34f08b900fe289826680170d5c1f68445001614240ac850c80170d5c062853d007e091c1f682730766013435a8063007e0fb41ab80c5019e1114123817b0a7a09cc1d9804d2392339435a899723ae0b4c36b85a31a4e0b742b6800b026a05bc021815907b63194023416f92c6282a021c043151d04d61f28e2d112e23ec49788bb233224ea005c273132e472467286b505a61b5c123800b02b20f6c632804720860bf429f917c808f43dc7f690e921f640a4023909680171b5c1b883110016225c312400b826a0c640bc816f0016404c0c5909082f310d47e6416f8552427a09ac419026a05bc0b6817907f229546268c4b188626dc627821d0cbd05e60bc8189030e40920bcc009030a3f7a0b7c135083210fc0b783f9092a03ec330924902f23ffc04983fc887f10fc5dc43f987f23f2c42f443f93320c9455543fd9ffe41ec86787132079002e21a800b211e13dc853400b8dca19141fe90930016405a21acfc109ee3f3a18cc043201505ee29e824704e60ecc026801b0d6a05ec031c5a325da0b7201fc273007d011e023917c808732740c581851f8500fe29e82d319ca091c35a899704ae03ac3dc82e107660d9c36b82a50032006c026803f02a2056418c80cf087210fc2228625086a06d40d0817b07fa018c7238d270a1a14fc17e8009204e405c81680b9008514fe8318b0686330564034862306be0dc201fc2a506ae091c29f853d19ca10e421f8445007e057c1888370807f352c0a6836f03ee07ac18c824f0d220ee438a83fd18ca018c01f4d398bce3194764403f807e45d2688c61f2521343e1a08a2a886b420c86990050e264112217c429086a10bc8b64ce580a203ac9674cc5a2aa45941dd917488bb4b3408885608133026422e4c578106407a006ce8f001931462e883188c97177c2f08c808133192c04c403fa00645fc89f904322e20364163803e989346441da429981060a625fdc98b16e20c9c59c4b8d8bee0bac18c465f8bde197a299cb8d131e0c9c59f43fda0de41f47df904f2012420c023907882df0ff42998fbb07fe41da01fc03f02dd2aee55d8bfa987f12ec26289ce987b09ac4534b9d81de0dbc17141bf8a2206fc284400180020012133c5050aee16ec29183d104ce14b25c1c5f523ed236e1a2834111b51e3e3c781a5035a41423c7c78f20912df69888f13034e3bfa13bc2310611091e13b824696f7070c3754b55987a0e5462b4b4597060eac5b54b438a26087c2914b35a2b244a42b1914a836b06ac0da905491630d044584ac990ce2ac64c08aaf843a087c50a4043a07e40d482380431ab12a8e25c8cbe94df2be425d8aea94830d4451549f5838e06ec1b8933293bf03cc2374287838a0a1a4e0c5cb0baa150a4ddc41b1a7a105a4d8c4b9239613b41e749a58a26331a24ec4bd08f2137424e496f896a057a4b4c5df2579115622a859291a70064977484588ae277a3d8c02f003e04c23d2c05d0701108e115823300650fee06a8a4082df0fec211816e8e7f035c04c46f7934a0c8c4b74565966a2d522b0c6f705fd050e2e585c30285124e1a78345155d04160828642828717442eb814287cb36f44698dbd068a2ac2084c10902fd0806266820105e2124c5c384b507522dcc1f28b7e895f0d04317449384020bc42678ba08403124c26684cf00de0d5c0648823040215942f784b5095e17742228fd705ce0ea42b08493099a133c03783570192208c100856508f217bc25a84af0bba183c17385d709020ed41c690b50c1714543d8456599520d5c06484b50bae0ea40378b7324d60ed41ad838d189232c422887a4895f32e41d48ce507cb11e42f784dd095e182c4b442019a0e0f940378357019232fc2eb8ba124d60ed41ad838d040231822b0c2a308f2183c26e84af0df61c0c39f918d0ac2159489b47a5879e1b4c2bb87190e9a2112100c4dd08a20802249c06f06ae032441191c9018a0fb426784cd0752124c66985d70f4a31442288cc28f4b26c425a83b50bfe0e343d249b18bde327a411c11b024e00ca249c4cf096a175c24983b5071a333464f8cc51082334a249c493024e048c20c8823082d26b60fb92de831f03cc0c7499781d6421a3dcc2730f7125ee2b592f891f309946b448f58bf62d12040c0811f8d013e034804e91df17cc6e342a78c1a0a9a433c2f510cd1cde1bd8385076905d68e4869d083503e639b8b7c81a705d406980f891db17246c1424984923ae41e283c1077a3dba124c24911da0f2c1e38f7891db45041e68f6a849309248a148e98a2612ec40348b3872e131498d48478bba1d6c8f8863f0b52331a422cdb7198d135e38c85dd198e16bc31743d589f6135c22683d5082d1cb623a872c907b11342c948078db6355a400d1f10bfe16bc68747fd84ae085239ec5e10e791a8e36d8dc8820f041c35183de8f5b1eb43a547eb8246) (q (ReplayFast.packedGroup 6 0x1834679456188ea04442b084888f23309c1918b08860f1334183478788c614423c2c12102bd1e06052819c8eef0e3459947678ece02943bb46df83e229c436f932e8eff177c51c477da442056a123c2d501a1013e094804f048d1d4e09487528ef704a48f1477787be11f4933476787be0f6c23e847b0ecd1dce41e87848e5f1cbc043476b8e6e22323b3c3a100ae499a390c16502c207840a243758ba60dd238ec1c32099042e3c68123099a07b4285810b0335005e00b8c488847005c2114713802e208a36fc0170f591ace00b8e6a860f005c18346b1802e3552351c01724c519e600b882a87e7005c1f94087802e021a333c01724f9188e00b86228caf005c70d4625802e3802302c017251516de00b927488cb005c232458d802e49aa2b6c017176d0e9e00b83a68aaf005c38e4549802e1ac229ec0170d65145e00b91ce81a3005c0684033802e00ca25bc017232111fe8e4854a88e30e5c4744239872e08e4100445d8ade19fa201c5e905d614e219cc397116608e62d485ab1662147a100ce83165d077e086875282bb134491f40cd819a247208ec56f014a0aea066cd110e41032e016847e8183455c8a584d5215101be00b923480db0e641db406b802e04ac08e406984ae48ea031c3bf221d005e00b8625002e496419c40258a2e3732011c03b0ca5005e44884b7002e100c065802304f6009436b8b28804b22442c684b5004a1d1c2018023059208e4086860500c61eec3ce834d0b6e20da031c7470dde123c1ca887e804b17fc2f788568047077c4488239021a163425a86050f02195c3bf40218b4e16c449b40178042100c0ef8791059201b40348281002e008c43e8241004a12d420181df0f220b243d4853d0eee0d442ef806b00d2202c308806302b604340948667107d018e20181df0f220b243d4877706a20b5c44781cf03ee0802012c40303be00843c8806905ae0334037858d13be193a010c06f00d2009400b8063004205742c6887509920e8c95740638042100c03180c116a510fe23a8435868a184439e406383be134c0948062818312d4010921323c61b5c439810d02521172010c0c1004218146af806f103d0306201806d00d2005c0118ded03be1f2406680c10efa155c30d86c104220b82049c38d2379018e034806b02c212d420187d300420c248f18063042e10d40498767068a24cc3c340938126100a11cc40300d601a40fb815a83bf100c0ef82630f92009400b802304720b443d4887d047a19e410e854923ea186c41f83a31d2108e6131806d00d2005c011855f07b21b7c11f41df90ae11c425b840303ee01a4035815b021a10fc2f781df1a821f820efc32503be098c36f86d683bf1f243d985570c3608e42b681de896f11c435184b709a617bc43a9127021a210c31987708d4711c4201806b00d2134c351816288e311c430280210252478c3f144718c0a21d425f85ef00d601a4010812902b6478c0e7847109ba1f9236fc7c9002e008c36f87508dcf09ac13490de8dcb09947a046df856e08f2351c7e306de4b5211cc263018201b4034801700460b8411c859d07b11a462b587508aaf01b40358dba83bf4b2c13180cd00de01b403482b70b0a0f64419855683b3077c05881d88a7b100c035806903d614f233cc40300da01a400b80231a860f62330c3950a261a8a312c4d10b191816266858d880601ac03481f702c515ee2ba858e8a7b04840ad4135825e04d2240c5e11c81117644591f30e8e1c6437782170f06212c1458836887f131c2608830880749443f943f98db21562100cddf10e9063625d8d56830b177c6f040d39d6a28341a888d48127013c03489ad0041013e2f384810ed60c24031815d031a08d48f182770bae17442e585d505de085c30884b5099a133c0499023009e080403580c101961f4c43a815b014e1bac0e7818507fa21f442985df0eae477c8de83bb0792137c26e8f1b1df2034c7764185830a0b5c1fc4185886a17fc036858b030a4c1420144358bde1f8a201c74d0c62115c2c643f98c220fe20c2c611030a0fe642787730bde1dea0c2c18523e617fc2f7884c830b1d343188db0812709dc18482350ed6175c90d818502ba133c266821700c60fe41fe843519b2316453f894501260e341da40938126114420186e70c3e0ab221ac06304ee05742678309046a1dac2eb921b030a0ff43088217251e31820c5c39303150ff61a1834511850fe6184823504ee1dac2eb921b030a057426680630c22478c2ee83f90bde40bc5b68b4b1436239c22883930af50fe6184823504ee1dac2eb921b030a057425a80630c22085c8f883f906860d1445a839311790fe630891f106860d1441388bc848f091c3b585d702520c241da831980ba1ba216ec2d30dbe056a133d10904d23d82123c12906121dac2e882b723e9063609491e30fed0576094876b0bae0f7a031c12923c61fdc03183a7099a0572031c76b0bae04a403183b482f70e4c413417982f206343db8f7e82f33e2c8a883bf22c1018e0bc812923c61fdc3b585cb23ee0c2410b82ef0bae018c1c6805d02f6091c90d826717c22ee422885250e321ccc168859317d9099e0bc81290612478c1c6821709922cb441385ef164d091e3ec803282f704a4184805d02f2478c3fb876b05de018c0bd8247100600ca123c129061201741c6876b0b96) (ReplayFast.packedGroup 6 0x1e361b8862b90ea0d922fec391075626c22dfc1230f1914ce41486b10ccd120e2f685ef18210cde19b91f0860f17bc25f91f0822b2e6c60e88e1060e183408a8b3f121e47c41a48983143d045660e88e1060e04543068a1711be07b4090925f0336085c081896f23350c1e08a895d1c2a045418388c50c1a1774317874711860c5e2f78e34860f133409188c3062e0f6a08acc1d0c1a17741838115126e18bc3ad87470c7e28646858c1d060e183408a89370bba18bc3a385fb166e0c9c4868b850bfd04561838c1d0c1a177451585bf022a2cf45c083270a2a3984472898d23d2120c2fe8ea12589045660e8307145616fc2fd84c511ca2cfc2998a1904ee2af43a3810d11d62cb4315811516e923963068e3723e2085c2d58309021a1cf22dfc60d0bba2cdc5ae83271312129413b8abd0b7e04344728b25022a2d6a515ca3513062cf42628a2a93070cfc19388df157a260a515ca2b167d28d659b834b064e239455e8988860f307430685dd11c246242ff83070e8e24dc317490d931224345b048e18bde17ec5fd890d218d23164628a91069e238250cc5fb0a6628d448691f31711237e46f8a18946b39dc5af4a338e8e1d24518c719086528be28f85b509191bae25d8200811b023404482ba82031bac08041e9871a1dca04dc1e9013528a62608bbc923f130448f4a01817e0b8a305c60d0c150c1e09485fb04ee279c18385328f1b07b40d0809f0fce1e342668d0d07b524ee5fa8e8317fd244626e83d48f7b395c3de821d140123161a583471189073622b81cc91ff0d2c1a488b691bf0d2c19f88de870b0d741c283b68e6315d439881cc9177133436f47b7899a1eda19cc4c5067104de16881368e1f12fc3874841868622ea034c51b00d1192e01d8c3c861b17743254105861a04123c5c47b243518ee308878a8867177c21945a58c1e18ea148c06105210cde2d283368677036c19d417381f605ca09bc27b026d1c86260884086570994195428392762e4a012c5f10049047608e82830e0d084e109890d009e1c8439c86d723c647ac10b810d11ee230445e891d0e3e181c1458bcc8e431c84486804f0b591c8648688c70fee01bc017804f0bf623fc090925f1222134c13c8720922304845a9871d06c923fe4868213009e23fc46088f7145622f247fc2c9121923de47b8345148123de47b8343116d23064608351068623fa460ca33068a2302486c213121a12d4488862d0ede175c39184c7145124461188abd13ce131c3cf490d8426243431691eb126d24361098231157a279c488879f121a28ae98585ab1cd128a65148a3d06862e8a514c349067e28aa50ccb21068a2382485c90b068a2e9a483c90714920d0c5d6490786920cfc5194905947a0d4448348b5916a24141a88a3a916b0d241a588b4922328645d68345122128661a5833f11fd084e109873918662b3411889e7142f47c4507c4c709822d62151c2a3023919762ea85cb0bae0e2c30e854a86a7028402f431789821972183c2172335084e18385f705d6095418b8353141a1b5c02782170b5a084a506c2eb141717dc12a89c1862e26de18d81c706c516b62609326860f30cc2d684c1098e462442c830718dd16b656691f0842717745eb879d23e216b42f78bc914ce084c655409d813a06824aec12925024afa2dbd1330cea447a037c5b700dd25664ac834d068e25724d6c9ad140a0d0c55649ad869a343a419c8331d86283a4cccaf5068e30524bad1c3158923f65738347180d22f645e88fd06a228ba45ec343068a22f2486c90d11fa0d2c5d4496392c638a45654963867e0d1c55a490d867e0d1448641b783d606da037c657005a01ba4b0c1f716a623466be81c702c5231e11a88d0915f396c4578343118d243e5af84bb16d9235e46b834f068e243a07fc16501fe058a4a2c43d0b0923ee2eb85cb1a46270246aca6d0516327a0e0c1c1032a056a418c83106920cfc518489d94be4bd460b9088907f20fc47d890c912b235444e8349112924ee5a08323153d1f7e5bd81c302030404182412ba5121f7a035c12b046a08b4035412ba38e0c2409585b680d716dc0358304926f24dc1a4833f142d24de5908343143124ce9148b46925f15bc8fa46c78d8e2fba47dc351148923a6474833f069228d2474ca4b06862eba473c5b1090d23561a8834b12b9230e59c8323152d15861a7856091770d441a688c691670ba402348978982131c63348918d62150a447c0e10341222e25b885290ff07dc29ec3710a1614f4288487d829223b243ac0c305c121ce30689f690bf30fc56f485790224042429c713257d213e2248d98909b079c0ad484b8c222f123ecc35f0fb11fce1af87f29087137467041f9818a033c0fc483f86920d2c45e483d9ca230aa41bcd35002d20ce1a38a0e9063291c1a18baa90570d3c6e147d386462bca316c62d0fa60d141a88a28849f093c6a3482382be058c02691a8903f1334987480b82b636141da480385d61b5c96983168fe7078c1b847eb92c225d202bc05703411f964f787e3864a2c3a3f0c14f06351f660a0831487331f641ef83b707321c4a3ecc47b096e1c4c1cd83da8ba7146c2e985190e260f7a3e9c34b0c591f260f381628f774c0c1ef47b98696373a397c1230e5d1ede0f687ea8f670d8c94247ad9a2e3052179c2f325551ea66078af08f3b)))) (q (q (ReplayFast.packedGroup 6 0x155438287f7118e01bc184810d238e0b5413a82c9016607940fb80d118ca0ebc32e838d0e2e320447b8e6081670b2446382d5014e09d413f855504c60d9c17a833109c618f4313867d0dae471c2ea85cb0fda13c45a987df020a139439f854b01660fec1c081868fdb134c3cac8d106e11cee13d87048e2f18344f588bd0af91c1604b855e8a6b14d4201c387237e14e2133c2eb0bd2100c1c391be82e7058c4fa8d7c812f0d9c04b810902e60ec42e591c7060a01646a58b911b0e160430489c902aa3bdc94e86e504ce1c1450e933907c51c160bc91c906b203146e883e284cf01642c082f50e0a0a74133471584d244541e1911c8e0b0bd4157826786fe326c1d1837d1482099c01b87ec86ff05e48e4826706fe1002133c26904ce448c2b191168dcb01d41b2410985a604220b9c09702e61562362c00f0af20df43d386c303fa099419886af0d5a12a434082270082260a361cf3b1e8a158c79a457994be08942b4829103fa099411386c506610a4679c8f3d07763cda007c42506fa0a443f68331006e00ec3568fe5001e3f8a212c0630fda00dc0c3c03b030d089638a8f4e82e705cc18486870dae3bdc27282248173295478b8f471dd202e4794430ba1b20f0c86e422582e60c243438155238e175c04b86d70b9617a42e88ef70286052c09289c90baa0c2c1c082250f190a46135826921c6435c2b190da844b471c2e585e90baa175c2e8830b23920ea436b8d230d0e12d41b382f5054a4acc4ef88ef0056188c69581a3044a0a5449b86e70dca1e9a112c2251492115c4b742258522109401d826b06621abc27184a90c7a089445390c4884b43bc1e49100852310bc2bc896f08ae164c39a873b0c9218541e784ff007a036c212826b0f2a0a42212d0571cfe43720b9c1730be6476410b80970bd2272421283711dee03bc18291e30bae17442ea82ef05da35fc05a87a50a621b0c11b81cf0be6476425a85850ae646fc32e838d0e0a28ec22b886a8e0b24843828717171528ee2c891b310d51e9694e85f30a9647243d284190c360adc2b8442586de0624092811902e6025c21280bf018a0b3c3588171047a00c440888ee8e2b3d241dd8f4a89cb4acc2c24425812e0b8415b836706de06240b985f323b2052c17a832d0fbe1ab4340875102d20a6624a817683130c14082815a82e7025c2ac40739dea3c447928f8d1f023e5c06c8298801301cc0048a3b00c709a401cc03907920f0c886403980c6444a004c039006e0022039c7152626020452f817301b20cb435684e500e610942148f8082e736947858f1d1ece3bec0c4817294bf3bac77783bb1dd929567748f4f01b23c1478b8f4b05323d4a3d3c7a71e99292e7ac82a91e6d025e4e4809683bb036c0ee40b386621ab42718a650c7a229c03b83fb01663f446bd8fd29037206c7834a3b8662138c31e807707f603747fd83bf1fed206e1e483bf20e51fb619884e30c7a229c22dc3fb08b51cfe5be83310d5a1a0451d898301ae07721bfc63d09c60cc202ec05b00ba0c2204bc37f1b16098c1b382f5118e0b5419886af0d5a138c953868114ca18f404b8d4b0c120ec416487f70b0217242e585c7014e01bc8e3830502ae0a7439f8075201a1a8c1c5473f88020f8c8e4881a88030fec80083c91ff1025e04b827d02131a1c0ab8308812f10046c582c90212025c2b8827b238e174433f410980ea09ec36b830906ca3bda04bc3f7118e0b5416480a704c6106404791c900de00c42c0827b04ea471c18482a1021205540a5809707f6116c453864b030f00f47f34097930628ec2b480d70e7e025c0c3842d1e4a3c6c3f68f14884b0eec2128f071a3e3dca4c1cee1092a3b8a1bfcd8b19360e74131836705ea231c16a82c90662029c1d186af0d5a189c271803106fa3a3c340867d0c7a260c1bf84b5080129267c68f830ac63d724c1c2c91b16098c30483b10b0217142e5830502ae0a844c183e3148b0fec520ca35078640021f1cf851ec2158c7cc437f84fe231c1d1837d06e60b541ce83f706fe103c8d8867f0596369c0b483e305250dfe1bf840184f61a1a1bfc8c707460df416a839d0592029c20d861706e6362c64d82630bd218041bf810904f60c240aa814b08020fec22d864b1fd60f0c7f4445b9fbe0f0c7ed4401873a0fdc1b38b7d14761004490829509ce3c840c38ef28803116c0ee81d508ae24a420083e31e39116e22d80d71ddd28ee78084951e2524a622b89288fd306c43f44a39a30244d42b19172946b45ac8ad8563225928ae14b828d07760a3a50cc57519690a5614a8ce8942f17541c549eb872a393468549d5a602251428749c98f7e134434382d312c126c66498cbf19ee11d48db4983881e19fa435c58f17ba1ccc63a886b19411c1663c870519ad25be6548cdb1d5631f214ac29519a125462f4854b061635fc5ea4929a346164a382ce690e0a325238bcccb0e2e1c044948477236d24a66358bc107ea31c2490c94312523aac4904937939227ac75589d489f3391427c8c76921f362c268810d04f61b5c5cb890d91ca329463b8cdd0cc2335218fc395236a372205ac075063e05140ad80b51bde10e4691854a91cb115c2c987330dde23943b88c8c91cb31a464c8caa91c333545ec86111189237e5f5834512a123162f084a10a0a0e54414c51f0b6a24d22fec4530bf9) (ReplayFast.packedGroup 6 0x32320f9c05d016a157c0d8816302ca07cc468930883e7157c0d88716816b0fe4304405d80ba0c2405a805d238e0bb436b806f04b20f644c840b58abe01bc268810d096a34144728c7711be238202ec0b500ba07cc117d217074507ce0f980b5073a076c68d41f3816a017403785e90ab2157c1ce83a3006200bc11e817f03e6174422e41f387460df42f9869b0ce21e6c2748ccc816b01bc2f480b503e617ec2698b5303ee0624180822f05c2031407981db02f20d6429c85f7173508be05a870483e7085c03781f3196e322c18f8cf083e702d403784d103bb2e441d885cb060a04344868d04816b040405a855f0ab217cc07f878d03e60b8207fd1e305d64b4c0a5831a816b157c07f8d7f09a202d430b85d1060a3bdc37292b3253a1f1c082c41f0c8d02d62af855901fe35fc26885f3046e08bc2f481050a5e14c40ee83050bae0bbc05a85e90f4908a632182dc83bb17a418081190a6904162f98105060a1754177854b0b0a19748df410582323bdc1b284e512a2031c35840ff85ea01bc1b391e3065a052c77b86ad0fbe1a0415b867f053219c207ed1551f224abc1e4900d22e902a61e483ed22e9025e7af8f511e1a1e8c7b4406f80de02a40ee82d30612049436b80eb0766098c0ab85fb06ce0bd413982c9246e16dc04b8c64815301bc07f91c70dae0bb40ee80a90426098414040a980de17ec07f86d70612471c17681dd015202c60fb81550322051c63290b721023e44882826b06de096489f8de3223d02a61848125238e0bb436b85fb06ce096405883d9044e0e7405484fd16a6432c7fc8f7516f618d485440b1861204948e382ed05de0b9c2e886d70bf617741b385e905ea09641ec822709e22d4c3a88d1b020a050c5bd87f70dea195c06280e501e60dcc96e88fb218e0d640bc838d1a3a0f8c51a8a45016229041e186390c164bac898911d216603f4337422798ca134c7c890d1220a447c468864b227e18dc53288f883bb040403740b981723cca058c22904ce00ec0fe82270952077431c80b100ed099e194867509c63f9431e83fa84531e3c185803b03ba089c1148289093e10b431a8ff083bb1a1425484e10c72077422d422d865219d43568f631eb6299469641b5853a0c44157406380c60ca440d86270cfa1ab434087cb092a1f0c1e4909081ff01bc2fd836705ea040407f81f303ee319426981b104c608d411880a70e7619cc31e41b183e61c1417040ff80de040417a80ff036216b4131836704de21aa0d8c0ff046208b411a806f0426098c08081db0bf60d9c17a84d316a64a740c4829d060206c41ce8a1d19361d44207850d26020f8c19484e30c7a29120d8c5fb09a62d4c0c4811905aa084c13181010bd206c40ed85f90b02100c0bc861b0ae2101c1f18b35077e28d20d8c5fb09a62d4c0c4814b02020d9c17a835f0b0206c40bc83292392138c1f1863d080106c619484e30c7a189c33e84f10a021a8c51c81b506fd03fe037810103b617a414d816302ca03fc180805903622d4c4b083130d36099c195c2e101e64c3a133c9610202076c11782670b5a4aba0d8c29b02ca016403781010bf60d9c17a8c651f2206c46b08171055f44cc88f82690ce906c607f816502c601bc08085fb18ca016418081db0bd20abc89981b107461a6c50e837b22e20cac2b1864f0b0645fa195c5f70c864c2214dc06f020217ec2698b530312016445e8705020317ec2aa82130abd01be08083090dae01bc0ab88ef012f2d4c992836480df040436b80970612049408691c705da01bc14d81e503e607dc0aa8c6506560a043fb92ad0cae09841d788c71add0cae8828f9104d61cfa14dc36702021b5c04b8309024a471c176806f05ea0cac131828106620b54164829b0c4e138c13080a70cfa18f43f682630baa172c1b384f116a60d9495984e52116068c8e4837f91ee0f8a195c6d7061204348e382ed06ce0bd41bf896111a2319489f8259220a0cac88f437f896a09641ec873e820301bc04b83670bd204041318235045a08c447782d516a607dc05382d304de062414e830102320dfc4b0816306262754384838b0d2a43548038f990c6a42e21c5c38b24061464453437f86ce07dc5a9818909e20bd413183310c4e19f4037809702960dfc34a858121aa42147cc80db0f950dfe0fb8b530312046416a80a700de0e2c037837e871746fc1ab85850a890dfe0ed84f104c60d9c2f482f50a32229c1bf839d06f61d442a2840f260214321bfc5c900560cc4271863d0c4e19f41bf838b128a472422583e3034623de1fd81dd1fc123be04b89b119d5231e0c7864e871714642a2861d0715229e20185468e773e441fd9002820301bc04b873b03ca07cc0fb8c6509a60dbc6e8913f2266040485b926920362f2c7558be08e770b4c39d88a716a6062402c806f0e0a22f611e82e10062031407983a306ae05e2453c367012e01bc1698c6509a63e4417a8915223e09a4435d3390b6d1cfe4e589eb13d91cee03780970e2e35fc3f68b5303120164382823d05c200c4062881122551c160ed85e90e090dfe0bc91c90a760dfc1f1471783b617a48f1833d05d617dc08c869b03622d4c38b816313aa36a403482670a891c5e0ed82eb0bd20cf42fb91e302960c6c0b88705856e186a0d8cc6509a645547c883c922ea06c40c3c43913bd01be39d86d7012e)) (q (ReplayFast.packedGroup 6 0x7d40b14213998a084c8a883c1228d084e1e383bd22c1079607982e2831300240c4823113ce09dc0f282251b160434109422589a21a1a109c8f3171e2d9c5ca85df072a359438f863f0c0e123c24684c30b621d6c1a5890a83cb062413b810d0462279c0f2420f8eb21cca0f2cb8f17422d9c0f28395091e1bcc30385050e9e17fc2d4851e83e738dc68341e5941e2e820d3c1a723790776732856b0b8a19fa0c4cb8f031200240d281dd07de07943168acd0bbe1d6c378863f061204345b38395145d07760ee8b8e83cb085c3168acd0bbe1d6c31f87831912342c67d41dd801218b45668189096a23145b341b58bd248ca0b8cb8f172a4c740b841b19b1606920d3c393072a31020d2c1791741062609483050b9605e48fb8ba082f3002408a4177907e22d411c817391fe24120b8c5130a3e26941ca8b48826f44f47b483c3227504962ef929e821324743c18cf8820b3aa439e4101872e323a07fd18101fb33ac66984dd197d037e30b8005261a041206dc55f03b503561fe8597120102d605a826b04d2437205cd18518be114467340b59e7a09947a740b3877e43c2058c1a5034e05a4910817681530314170409789aa3e12040c7e9255d01ce215807307960f1c7c540739eea0f348a8405988a626e2004c00913b60162004c1210011016600481eb02420162037d155255e02a47c84009809e002202ec2651ea5016e7b988851ef900e679f90fb078643ca007c05b0745002602e806f001201742f4800f0072049436b91c705da01cc16b91c705da003c36b85cb076202c2039c5d106ce0b4416b837105b609645bd80a707b21aac1ce84fd00c7432c8548ff90c6a3dd201cc05d0012003c16b8038801f0c142e583b100b207940fb84d3001d01660c483708073002402e805900e607940fb8155028e182463282d11172020448b9339007208bc07e4039862a1fdc28b836705ea149c2bf854508960ebc2d18657012e15ac19a803900c502061b780738602046402c800900ba0d9c2f482d106e20a7416d80730c12058c0b989f5010202cc63280b50b061624224850e816b1824632930f201a099c3518a35078a0f8a059c2f50369020618983110102166c05940818a86173404040b381aa193a040c54500d2100a039c5e900ba01cc00482d123ba02d405980590a1a1fbc04040b588c6167c30d91ad0f8d02ce02e800905a201cc8ee830100b217a405980b5017203568e48fd70a761f1c1c340b980ba0b44004805923ba17a40598080816b15142868445047a00c41ab40b38b3e166c30d854523921f1a039c4d300ba00245c883b10b8a352c1b882d100b202cc0398081845e05e2039c5e90d81002602e800900df0b4c184804d05ae482a004c05d05ae00248e385d100ba16743a8400fa3c6089a004c009001e478c18282ef04522d4c1b884d303ca089a007c05d026e167400791c900dd018e7a891110792446201cc2690cea0ca4271863d07f63fcc1e48ff4801f01741688059045e04dc94e85a10b32167400482f50492134c77b814b00c6003c01c40639b4e1d4201cc03909e24c4c1b782d1053a0d9c04087f700c62df452f80b5104202e4210851703960354039400f80b20174004800f0ab5035638d842e8173035c92040b5857a0b147b14063807209a4031867501aa036c7ea400f8b420b442fb822f01fe0922004c05d06ce17a417a85fb1392153400486d7238e0c2434385d70ba2172c17782ed0fee043409284b502aa3bdc0a5820f00660b440a18b7b05b616642d080a70166003c0408367016a0e3405c8b63091e1bb437c810104ca09a478a8f351e063cf479390f516fa03ec15e80de8203274c4f289f113ba11d426e91e481730d9c69589f7017209ac18540b580722d8c2128a5f0af20a441ca826514962592007c0b3021a17ec00740b3a5660d62007c0b306fa02d400786c50d8627ac1328988816b003c3d340b38072003c148826503fa08b2004c05d0a9a0d9c17a82d10b32168494e891506ee0a74059830523c61ba411485cb0632007c1b891d906ba0022059c05d05a2153402c823d045e00c41ae82d100b208f4018854d122a16842ce82490c023bdc07f806f256649b2037c7c70ea100260a786410bf600e4037879b001101be15e82c50586449202ec05d00de0d9c17a810904ce0b4c07586d7238e0c240a18997009a055c1d9826304fe16da02ec06f01662724133805d16a607dc0c482c9159a23040868c8d066e231467840b38166017403784f9016a040436b91c706120a04176810d04c2084c4a78cb7191610fc5f4410180de13e405a84d300ba02cc131836705ea0ca4271863d253a1cea05ac0b300de077201cc039044902ce02e80b502e227240fb8101016505c602e80b5061201bc0b8868709f20404678894f196e322c5f4839508ea18441a2893482e301bc48784d2816b09ec02ec05d03e602d419581710dae471c184817305da157c058417180ba07cc0b88173051206c20b8c06f016a01748f1810d046e01bc144805d09f207cc2fb82eb067a0d9c17a817110060c6c0dac1b51f210a2605a855e844f4b040b040b580ba02d20f9c05d016a07cc36b91c706122584176855f0162096411341f383e6017405a806f0abe076c68d839d01fa099e9268d06846f16042af84f922fe1a5447a85ff0e8e1bbc07e838d091e) (q (ReplayFast.packedGroup 6 0xe5c14e4339872628cc2ff85a7108d0c765838aeb06722b72027c04f0617207c6c9843b09de031c1d341b99b96237455c89690e8d034e4338bd6809f034c02786d703720c2c19283fd0bf6157c1ce84fd1d1216b418e430b961e0c26200830b0bde177453785ff0e8e306c18441b981a6013c11781b9064a27bc02780d3045e06e419282d109fa22b44d188670b5a22cc4e6422f83ee207c266882302820c4a0dcc04f0dae2c3c02786d701a60b444c08af9142a2b7457581b91bfa2f3a069c2c905ae013c36b832b08b6034c62d83af1905034e02782d708b6034c16486d7065616b411785a90b4e17bc092822114d5116e0fb881f1b26133421d846b02c6050427740d38592013c36b832b01a6100653785dd0802372a117d1f117ae16bc17e822e87f70e541fd42ed88f20702069cae3075e2b52027c0d305da013c22142ed8012034c176845b064a0d3c44c445b81a60c0454a8a93098e08e2180ceb315390bb606982ed064a261c1d7898885db2a541d78a9281a7116c06981f7099a207c6c9843b08d604ba069c06b0592120c06982ef060208e417688e28907120c5af83af16a1120e5b382c909062d5c4798a27072e044411085b90d7d120e0358aeb075e2b720d8c5b1036110063a38a3306120e5c20044718e62394c56b446b81da11b222dc17908970b5c221c443132911263cb83250fad110e1928aa68633146c18c406d88f601b221fc60f093907061a2863a8327064c0e041ad835a315a217c5e51a7110b637b8aba880b17bc2024425876a017c41b44078572100e0ce92db0341100646592bd15550ff61a7834111350fee263919e87f348c46b943e3898e28a21d7c4c707220a721c5cdf115c90e2600c86252571015e08f8056870f26bc1928ac6870747c41bfc60d1bee204a1bbd18b06460b9a14ec5dd053a1d1c2ff85a71f790a76377829c86e717bc2f687d309050dbe2fd9168867f45e4193885e867b17ec6ec40e38d8e038a19ac27302c50c36264830c825b006c096926686632c741a08bee865b17bc42c432b915e21041a788b0863b177425291f10c0e16ac2438e1115d50c6617887fc8627364c703881e8453055c114430d898232a2185c493119d0c2646692bd15590c0626382ef85de0d3c1a688b685df28141a888cc85db0d441a78a0285cf132490e409981b2026216ec65507f50b66925832314dd0abe5b983ab17290a8e0b281610376051214ec8e70c5d0a6e0358289939a12ec4ec4271898e220a11ac9f3139a26fc23889d884630c6c0a591e2845b13dc3b142279f22216c80141df88f22e92082c60f0c2228b2035c1050012283403541718512244c1a28bb0820b041403582311a9609c414e81048213119420d410585460a6c084800900d61ce431681df234208b4118810d044e08d4186817118ca1d6c8f486f10e020abc08282dc82e315ac0b84105820a0b62084c227042e077c34a8581001201ac39c862d0aaa3b648d0875b0c7e042467b42dd924624ac3b8893c85b331b463983f518f50abe5e18bcb0ee22f6a116c2a304590a9e70f86e103390a8e8f5806a845b01ac11685f504620a8c113422d83be01ac39c829b234200243168227042e08b2151d1ed053b17d4175831b02964782116c30d094208b42828c870f0633da14dc129046104060808c5e85332a1c7308a7e85130d2c19f890083bf077c39c806a84ef006413b427184e21b5a0b8cebb05b205c213cc31b02920a0213bc02b07464ac20efc06b0ef616b40ef4231a3c601aa117c6110b622eec0d88bc483bf01ac3bd81de844f1b5c03541df80d647ac0ef42098b5204920efc06b05d6002450580090c5a01ac47a85ff0e8e177438c862f0b5e1844306879d0a422efc10b81df004106d61db87bb0cd506c61cb8dff169906a61cb8de0834b10e4973418987be172490f417188c6107c50e89ba826b22a480685a2820f06ec083412fa4e635f2035c06b0312048492f81ed0336040c13c815a81c74734674406b831201ac0c480e3001204540d48ba081c700c40048189025e06c40da80e3071a0692071c189026a038c0978031036a089c0d88009171e177c5b38b95159a0e548ac8d6502e20822113c18904f6497a0dac231054506965c785df172a2b345138d650a0a06942ef84a1054e241a0d2cacd11d21282097c189157a06240978227001215c41b080050ea105c647489070aea20c2097c18900120d840b88005034a17a409741a582e206240d2876e825f0e740978277246506962eb8a1682e3062455e81a501c60e240da818906fa04d40048acd144e2ecc0b841b58aa2376a071c00906c206240da8227000a038c3488009022a16046c58ba081c70624071806b8fba01aa071c1b501c6111c6c5835881c70624090801f157a06d4071837b026a00ac22384d3020618943c24227811e0e0c03541b580120d840da8227000a1a441174237894215f449a8505090908be0048361044e00140da8d1b10220b8a113c1b50c3a07740d241a9835239920dac009044e06d41b080050bd21652116d1a1237a33da0dac00903122af41b08227000a06d2114c0e12549089e0c4822702421da411381890ede172c73284430aa2161a113c18924be0484047806b06fa110c113821308d60c7403d8164844f0624047806b06fa04d42694213849209f4109422580f6) (ReplayFast.packedGroup 6 0x1334036835d1116094411582810b0206a41c6821309821c8444f883c8427304c66587190e661eb450c858e83530edc43e83da80fb0474027822b046606a42668401005602fc06488d300fa11b41094401809e085c08e84cd0a5d0d162e885c3232d047608e833c863b0be458841e98802013a08ec2cd08e204741b783730bfe1d1c3a68631063a15bc0528539068a07a43ac43458e9a18c43a38719091e0c8c29a431d868a0c72238c11d06de09c42fd85df06ae1d1c2698ecb155218ba08ec1b9059a048c1b983770bfe1d1c3a687450e321ca42dd8631186a183428a891d1996085c1c6811d0bbe0e341c9851d076a11cc24d82f7163211c456c447f8bfe1d1c38c878302f60aca212c37f2591017e03c805e8803085c20042b397ee2b5a138c4250012109436b821723c604a408691eb05662b34138847f0de618cc28285ef123a32e2138c5fb2496318c1338515123a049438f834b0c0e09c448f4595980a0c9c4e3429ba4960c9c14d431ba4120c6a19fc33f0b1317bc60c832713b10cfe19f85ff0e8e1bbc23fc8d518160c9c4e643fb87f625c2212c2b3084a0b4419e4425856617ec2af43898052006411f42f19bea2c62159c2c9059a17ec15982f10ade10941c4806b05b2161c0f687e7022e132405285550bee095435882a7010a11fc0844587884a09fc05283f704c60a94269829f232e35d416e8d3e854f05041538314884b15bc2f381230fce078416685550af2186a159c2c905e201ac15985bf05b210922c2c06b0b7e0b641ab874d0c620dfc2c2859308a612322c2ced112c647c2159c2b30a7701ac1bb842586ae1d1c2468e8316750f961c9848c856717ec29d854f00d60ddc12a82f10bbe048c94a83e5092615e42bf835723ea1d1c15982b90e32068421281cf071a149428f8ccb0b5e2c641918c2105f22fe48e88c308aff095424981230ece05440ac8e712526476a2bcc5d106c61ada249c12302821c7418a43e580d6085c1158233002e0e3429285050e9a0d5a04dc1230135050e0a0814306350bc616482f085cf013c10b82e717ae0f9440b865f092624b2173c04f042e38ac1738e3685e301ac178838385b20d5c3a385df0af22acc1c14579983636d22b8c37f0c5d0d5e7248dca847301ac16c804f042e123411c83568aa3215c30e8418847308e46da454d828221321abc2d917ad0bc6035853b0bee153c12a8479037213340368163018e03242c2836306ae01fc2a54163899a01b417883630dc2050412a8e7102c601e42c642f184aa1adc92d82f110a506e61bb8aa906fe06e42ef91ef1c9111e612a806b0a9a13342a880c711a60d8c23c4551809e08cc115821700d614be25b83b7071a2aa4297454d95521516027821706ee2f5a29dc5fb059a155202fc0a3024e0e6c02f45398a720c8c5818af50e5a2b9a29ccc23180e1cb460a448f8e9a18c43a387191806123c603453595ce2b94247c1e91ac90d16035837306de17fc3a383231276302c1a28bfc890b0bf424744018f06235c5eb41a980d62aa42428401064606a210ac5c90b8e0edc10a838d0e5514be1bf91bc8713022c01580c907124ac20ebc0d703ad0e261c483a28a43055c0ac87e689f3193c03786650e75110e004815f82be0b24221444b8eb61aa4092415f889606c409181eb0336040c0af84b5186614841c684f90e3a0dc2290c5ff0e8e1c6435c852514422c62225c44b0a4206c436f84b50e9607c455081cb1b1a11345cf885d1c6114868a78acd170e04ac96487470bfe16ac5cd91b716cd13e60cd9299076913a601e8652810b4adc1f9861d010913862e287268993047c90244c790be0c948af44af806238621a7c611095d06c608a8009036246242218aa711e60d3c16484c68363110c3fb81b1074e21fc5b384b50939131e55392e5144d12ee2ef82210d41129616b8eac893f177c3178931102608840824271872a09c20d8c2c9065505e634190ae809f013c0d8806b02f20c9c4f741b182f2489c027c04f185205e60bc86d703610d162f786ea8363013c5548345036112761ca829c891b121c1918bf307f62fd2243cad107f62b4a0d8c04f036212165fe832315b90ebe5618307157d0d462e9854f0a8e0dd40da41b182f20d441d783230ea606c457c4479a4b60eda1d7c04f036230621a8c35102f2013c36b83af12e110065758a6f08010d46027806b05b20ce20d4c06b035206c45ff41a98bba100425d8abf121206a460843458dae05e60278179126506c6260833882f3013c2fd806b0d31013e0bc86d7009e1f8c0d889ef009f05e402783510dae0c9423c8345157111e60bc86d706a20c9446e435182f2013c0d883fd0dae2602027c1790dae11e41928add0906013c0bc86d708f20c941a8881316061774929435185a20d4223cc1b1137e11e4241c4c9067111e602781b113d10d460d8804f02f20d4436b8b070992116e5588bd682f306c40bc844286a30c9406984c913d106c602781b1128e01ac587834f19b62f8c3088307196106c60d8804f08f2116c1a8447980d60b9e173834f099224fa22dc2c9009e06c403582e7099229ec22d82210b5e4a3a235c2211ab9116e49f834f14f60884092860f19850d462648c54836306c43ed81b100d623741a882c9142906c616481b106724b9452e41b180d60ce456e41a98a2606a408881b08803))))) (q (q (q (ReplayFast.packedGroup 6 0x2f407492e506fe0eba074c5fb147e290c199860f060d02f61bb80171192177c1bf84a123e218c42f781088147013400b85fb0146042c1bb80bd21d617bc07487bd23361aea074c10b06ee43ac193895917ae17bc2ff874f0c2a1d1c381810b0bf626ac2b580e9071a3abc23989110fd503a64ac8800817b0134051810b06ee005c131816506e617fc3a3871901d202f41bb83730bfe1d342dd85fb02ee2b1c55f83290a260eac20286ad0a5a0b145328d7a82ef0884523851302ed03a6085837706e617fc3a786150e8a1be43a381890646042c1bb838d1d5e11cc381856b03d2063430783d501d21374503418d95de063458041e995da2bec0c6c53f23c906262ff87470e323594419880082cb048c3c585f704aa153c1ba92a905e6146c39740a381460cf2089c323064e36c44be40a382160ddc00b816506e617fc3a38719014602f65eb87831065028e0b28017021617ec05180bd0a3a05dc5618abf1582044c56541778bbe088417b8a47147e290c21f8332814705941b985ff0e8a1be43a6863102160c8c05e838d1d5e11cc0514165802e01f4026411388ae1c3a051c1090a7e479405141098f5a0c8c1f08592817b013400b807d06e617fc3a3874d0e3218c46b280a3148e088456340a386462c046d88b1080fb048c3c585f700ae09541cd858d136e1ada026c017009a01f48f5829b009e085c0bb8bd680fb013400b82d9091a2b3c19c404d802e0134266807d00d61d4c094921907b501f6026801700fa013c2668179076e0f6c23d87130406023692d92a311d901f60f68123111e1eda026c77b009a01f41b98377002e17fc046874710661c643c189a505f2423203ec377002e01f410b8acf17ad01f600b85fb009e026c875842d00fa0e4c3908a108137048c2a78255050208a40c4408d8bfe127c3a3407d8bf626ac241842c80af09542fb808c809b005c2fd804d06ee01f402b89ab21d617bc08440578bee095417984930af2026c04680a3092202f402b814f173a0c5205ed0a10bce20bc29940a382461c8c0b28b9d24b5026e09180e104520684391814d232902360918eaf07b6175c3f0920f05c501f64648544809b005c1b983770bfe1d1c38c81e902460b8c8d5920e802f005c00480170dae0214035804d042e01f2042c06b0b1101f614d919b10ca1652026c04d12ba005a026c0170012005c8f18129021a01ac19f401780fa09c400b82c903ee0dc41af804d0bee021404d82cf03ee0dc42b7808d074e188c232850d088a152422083eb1ade150473a80bd0146173434d408580fa005c16481f706e20d7c10b84af07120adc15a83a700d2388c184832507fa38dc178404d80fa005c164827103ee0dc41af804d010a026e02785bf080e0e7471186b503b6186c7438e251a8a09ac27e4085809a01f400b82c903ee0dc41af856f011a14f43118465096a23d428685ff08821d1c05e8719071a332c178404d80fa005c0fb837106be0b242578389056e0ad41d380691c460132034c4651baa107a026c2350611005e034820104e201f4168804d044e17ec00b84c709a6026c2b78084813717ec26984c7073a11a48aa917509fa19641928453090d02167668ec90c35005e0f589490bce0bec80e81230136027c1588319096e005c35a880b25b20e840ed85330e6e0c3c446406980fa0804113804d031a0e24257827103d60b4426382cf0226132411f808500d1044e0c6827105a217ec34f84690226134c215418d856a4072037c6b50766014420f404d840209c42fd804d098e01bc0c6804e81b709ac16e406f8402013426382710bf612bc2698dd505a601ba026c20100fa0b442fd8213009e15bc2f3861b0b9e036c026920a823b01b408e42138bce09c4173856f042504762fb811c846b0c9411a4227840201f4168822713f60c9458e422791ea0c342ff874d0c62163c113857505e1089e58a832513e5084e16981db0c350806164807c809b01341ad41b98c0e3a5a0bdc5f7099a01b408ec5d31fba095c1cc407d80fa0cf2084c5ff0e9e18543a686310e8e17ec21684d724aa05ec17c836b08aa2b2a03fc3a9096501f6166807d0bee09541798271021201fc0f6899b0b7e047426486b1253647241c08706823b04242c2807f821201f41c1811d04aa09c4266806d02c64aa4063836300fd047623c8238821301f42fb825505e609c42fd81b906ee04242b780a5138a04740c6c4d3085e3b348cb411d8bee0dd4757872f02ea094a084c1b900fa09c429d85f704aa0bcc1ba92950246124c75785790d0604242bf82808213179c211876b0cf101f619e82cd023a01f408490eb0b7e0fea084c11d00fa07b40c18271054a098c2df82d9031a15bc05287e7022e100410b848f021214846b681d31c8d04260f684c904c6266c0c19155044e074c1398605054e04220c6c11d00fa16fc16c837307ca0d5c3a387191aca0acc100838a80fb0dcc08e827100fa43ac26085ff0e8e1bbc109827707560e1c4b8839503190e1e266806d0dfd09de1c38323064e25e2109c04f042e11fa03ec373023a09c4152826300fa0fdc2b782130112023c13b92b1083613341c6844d08e2130480185ff05ba1ed2238c7c11031084e03e837304260b641ab87470e3211c4247c395167511c66b288d7100110061b988651675084e10982338466017a109c271023a) (ReplayFast.packedGroup 6 0x24e4ab8b1f151a11ac630402980d623242a791a101fa01ec10b8179005101ee07e84e700d623242fb825505e6098c140807900f61ac4448929b088e03440bf8a8d163e050411084bb20b2437c336909880ab008400b8055021a01ac46491a10126085c0c48b1e80ab11a4010801700d623242ef80a1042e05e402a84e701fa46842508505019a15542929177200a1e0c1ff8c5c819b01ac46480fd042e00a62ef91a10eb619341da83db08e612d41048028818f12d48d080e312ae33ac4228c3a80af177c02b8de11505028600b80210125026e110851d198e2b6a049c06b1192177c8d091e90e0203f42738469151a2c7c11090fd230a254c6738cbb17da0fd466740878442177c3ad864d0942141435f811d024a0e3425a85a90b6a00a41da404582461f9c0f080a5033e15bc270834506c64bda010ced70042005c27380fd008a0b342aa86950b024602022c0fd09ce048c2f385f704aa15fc17982cb0c360ae4933402180d6008480e8093008a36840168086808b048c049878b00424074050858d002e098c1b3832f0d5e18a416b8ed70306139c07e808701ea04fc0748555220e011482240938042048c0f5819b203a03840c982d512064a64757407d9992317465984510b490086010807d002e026c546407d802e008403e809308fa175c2e4806b159e048c06683db018e094492d87e10f5e066a082c5d7232a4a8c35b40cd959a1dda063cda1025a12da049cacd00d62b3c10b812301260ed203ec0c700fa023425b40c7824601e41cd8352811b0944046407d80fa059404d91a100d6293409183b5071a015a03ec09b00d601f4042409b899e47141cc825109260d8c92d408589ce03f42aa910704422c7a02bc5df1f723784589404da3420132010c06b002e015c0108a8d099e3b1c1f7838d159e04142ef8de11509015e091806b042e015c52680fd234224c409291bd0df616a42da8513071a3abc1ed84b50052020202bc06b02f23b1a014d195026612c465f4021824601ac00b85df005212d41ed838d004239bc52691a100ad008600b8ed709ce01ac52680fd23424b24010873316362c1422a8ada805301ac00b80291cde468458f85df00d639bc52684a10a0a3ee41108783013602061c98c5c80af37847dc809b162500a676b806b09ce293407e91a125921c340108b1b160a367c56d40219f7208841c6910700ae155200bc0170042020400c8029047a1b5c2244081810a005c010806b010217ec08480c704ce1eac53783e304420332084c019005201ac1208a71009e2a240fb8027018e04c45bc8199089a164c39a8749065a17fa063c0c70625021601080170ff601ac3cc8877060e2162040c017004201ac0408019005209044cd804f15122802040c06b004206340848775098a01ac084801702e602040424173804201ac084877508e217bc2ff87470dde0a2c086904a821300840c6929502121d1c0b984bf08e1063640a87c482e717fc2f78470823b08847dc920d031103a612a8e70809b3ee458c4021809a0024074804d004208bc0b98021002e0134074822f023905ce53783250511008602680e9004212d4069c1f70a1605cc987402181d2005c02680d302ee098c1b3802082ef207c6c984cd02e710ec0fb84ef0fb2050419a410f84420622010c32b17ae008457587d50fa2285419488dd15720a7411182190d5e18441c78499021e0cda010c02117ad03a618680d3002e0cac0bb832b01d229ec5358105060d034e026801702e6034c1d386df096a047608e8aeb15f226041ca85ef155e209a08ec32510ce27344ec8395023906262ef844a81a7013406984b502e6461c0f581230bb24072069c173002e04ac069845a82f707ac091819b203a1ad43be4173809a005c0b9817b0dbe12d4566812b031203a490a417b82e6461c0bd4189918a2baa0bdc01702e604ac5eb8177004303a417e8a6b14c600842404177960e2be455c8611060d05ce00b804d05ae0e9c0f581230336059c186817302ee03a45358a7b24e22a2c2f791f882ef2c1c57c8ca7163905ce53980e915f904762f78826810f048c0f584c90336021c12887d923f903a61a692e4817b01ac3344085802e0dbc042408186de0c8c464808081471c643778e0a810b2b3c5eb881d01031274575404d809a020404291eb0146492c03580170bfe1d1c05e89b281470134035808101460c9c14440a3802e013403591eb064e225404280a2817b02f410e8bd7183605ca05ecc1b1479028e43991f081031dec026c04d05b20d5c6eb8b3a809b013487584c1009a43ac2f780e8809b0204051804d002e02f4089c56b0bce1334231806d0f0e39b40df81f5137611043d986aa817b02f41b9837701d102f604080170146232402685df0a9e047425a83570ae21d1a040c08121d617bc051804d002e17ec2af84c1017a05ec1c383ab04ed02f62ff874d0c6223242fd89ab02261ef45eb408184c6005c02685fb017a13341cc825102c615540bb8217040a02048dd806d06ba17ec2aa8373002e17fc88f91330e8e125c38c8a650a4a18dc1c681a909f1020602684cd042e01b41ae85fb0aaa005c05188c917ae02041c68188810306a404041898a4a1c6439983231632493c260857b15e505de140807b05c503a62ff8747002e028c0744109802e03a64648424817b0ddc00b80a31192)) (q (ReplayFast.packedGroup 6 0x184422b808c805320ec436802901a9044e5c18080821f177c3e68871110e2144404851305d210fc43040818042005c03e888900d61f3c40688550c220ba443185f103bd01f62758892804301ac00b807d0f7e008404082c90211020600b806b00fa1efc040802081d30e542ef8aa301d22a32085c5df237a1d6c17e863f0de228ba050c5130141024e23a84b91cd1008600b802100fa1efc64991a11546231203ec07d01260b24035812a821304245098343156d04261a68341146d03fe1ca80fe81c707ac26440c788ea20aa049c07d059200840358093018e038c082c39501a9031e0358aeb1912298c043c2210f06141404340938042005c03585df1b16319464991a10eb61bc46e4839515ee4684049404d88d20e74269804c80fb005c03580c700fa39bc1668a4c81d3088406640c781d20e5406340ff8a26201a07ac0a50b0e034c8b240e9804201f40638e6f00d6005c63291a101262c7a063c02100fa39bc0634081963e0d1c61d407d804201f4040839500d6017a050c2210249020603e802101020e5463e845710960232040c07d072a00846484025804a073203cc42300f101f60508021010201ac07484eb00f903a603589628143020405084eb01aa03a40c286110cc22f1a074cca30972472c46286f30b5e2822071c0e30cc232a2071cb01194629dc110831e81ab177c057875b0de21284282851f0b6a3a5a069d1c902ea107203cc28100f21ac44488fdd0a8e063c1bd875c8143008405080d318fa115c6448c6f1aca12f48ff918281a73214289806b15ce147c2828d97178102862758080810f365c5e24081804201ac00b80a10102021c0368b05068e3092066c2370b5e16c45988522818f005c64940a18042005c0508ceb0042177c05784a10a0a319441440af8b5e16c436d8e9681433984645409b8986024c6b285b103721c7a049c5df0afa0bf411b408d8bbe1d8a043cc09068e2ba2040cc37068e2c6a012c4f50049015e02b84eb00d601f602f807d0cc201b4654407d80d601b460f8347160101b622b8c9917cd017e605834715d5015e275806b11fa266425c8d570de6141418f8d65063901563ac8be6809b499463280b9229900ce87290e707860a42014c39316a9008601084cd01a60084014810b00660b34089403380520b340108029099a179c00b803304a2095402b80550b92173c2eb847b096e0fc438980790a9a017c0264055802e00840148057006613340da827300aa1acc02fc4610c9d015e13a803280ab05043e4404d89de35cc0684033809a042c03587bf1bd200ca026c4cd0bee0d42014c021002e00a40268233099a01b42c6839904a208ac3df81630b021a542aa835d22d645fc140808d257e015c0a48215210a128c65b404d802e0084014804d0f7e133403585bf0aaa37a402a812700be00c41158683162e015a02fc5df096e0edc1c691a11bc231749298cfc80ab133403592bf07b611ec8d0838d19360e8402f903900f2410c1e28efc809b1efc03585bf1bd213342e982550bee177c8d0810509420edc0da85050c620e342a585731996163c681402980520082019d1a1010100a626683f905c5008601482d700520b2403e8017004200cc026810d17060152026c11b024e2e0c35880d504aa17dc0268ec1010d0136035838d0099021e2a8854b2392061c20c405580d60cac02a407d80520b5c01482c9002e2e0c01080870aaa160434a807c810f2e0c06a80fd234201ac5468087163d00ce0148017170602e423480330125021646d8bf08067098c1b3832f0d5a2994293825501fa139c88d8497049644bc0fd82a0805300a4166803280af049c389858d04a209e2019c02900ae00cc04d8127002e021426785f500da0e642c682511381026e01482cd002e00cc5c180938b0211a42aa8695017245ea019c029059a01ec00b8021012600a48d0806b1bd2177c8f487010066031c0364093804201ec00b85df00d637a48d084a10a0a341c7298c4718a6246c5dc8c4f09ba0bb202bc029059a00a400b80570f1600cc04d80858b02155434a8edd125d01f627380fe80bf177c8de8de105fa2c4a019c5e70bee0954179842300be041435880330cce0c640a1857880af008402b806b002e2e0c23485df1bd2155427391a101fa01f48bb90450a26461409282fd1635015e00b807b004201ac6f485df00ae04148d091e90e02031c1dc405784aa17dc010801700f601ac6f485df2342128428280fd09ce0bcc234838d02fe2c7c29282fd207a40548c286c68053005c0148e6f00d6341c7318a8c8053005c010809300d62324014810d170601568d08055042e02145464029802e0084014809300d6015c04dc4cf07be02341cc405789ce23242ef91a101fa155402b84a1208a0e3428283db096a026c3c1894b19be1ee4616409b842e0bf40428a12812701ec03588c9012604348d08a8d021e2c7a049c07b00d623242ef91a1094214140828a8d163e0ed4110838d0a4901ee26783ee809b3984026829880532e0c01440558bbe1284282878303122c4a014c021002e01ac02a8029015e01ec04d809312ae33ac5468c61042e062a04dc8c90103015c04d808080f7046c093806b0a9e1ac495491a10062090403d402980aa005c010806b005223242ef91a100fa026e2ef84a10a0a015c3c1809b0726296a03ec07d19bd) (q (ReplayFast.packedGroup 6 0x1ea4657409b95323362015c01700d22e0c04d8cd7195a31fc5858943005611d4088843517bd026e00b8cdb128e32c45878c291906115c43d40698592008600b80691c12008403480170fc9008600b8069004205dc44b91fb0f3a48948f8408b81d63612034c0210f7e00a202fccb119ea320c62d85fd19dd0086010801719b500a600b8cf68043005c5878021002e32c4540834d19ee1e741834021802e00a40108057985238345874021802e00a45c18cdb1cde005c67a801712ea00843ce87648057130c46c4029802e00a48f085f523f647dc0108d8b23ae149c25a879d00ae060c0158c751942335c0b789e114ea11d431784a7126a187c04d402b804200aa02bd1e10bea005c014879d23ae47ec8fb8021096a00ac63a8aff127202f4650402b8eca33d2014c029047609ec6a54029a3c2352c2fa85e5002e01a4737802b23ee07ac16d85a10f36015c02f802901131ad4042c157034100a601489ee80bf096c02f801d250e02ac73c405783d63b1407183b3052e05f404282ca805701a400b85f523ee47847378d4b00ae0dc41af85a10a2e251c00b89ef0f3648e4015894102ae20140218265113900ae00b89ef0052096c188801d005a1c2a014c029016a00ac042c4f719b5015e0348e6f23c2053c2188e6f0bea314402b4029805209941358f2880d3478425a85f5002e47dc01091fb0f3a01a467a8cdb125208b467a406999b6377c67a405d88a6335a015c02b0dce017202fc05f04b500fe4a3803f161d017e0658d46807f044464140218bc2178c57140198c0a106a00bc03f0032005c00491eb23c604a48d086d7042e05c471b8c8b04ce231200cc03f0042005c034808b0032009c04487930f9e0e2410f8321104a203402f8a7103ee1de4021810d02621a3c6c986a510c6136c380816d09b22152034c03f002e2c7c010803f1bb2017c01f8021002e07dc8d080a305a20e9c1b8835f00d2157c042809f056a388a042c2d1043e02e44fc406980be07dc051837106be00fc00b91a1004202141d382d10abe033404f84af253a0adc03481a6813f38947139197013d033610f82fd134222ac4eb89cb08ea12e421a40a38042005c01f805f021208bc0748c92813f49941ce90ec80bf008401f8dd9007e005c58f805f007e008400b82d1248a04240f9405f807e005c58f80cd00be028c04f8017007e46840f5802101aa27e45f6821f068246f40c48e030201035600b803f01aa0d045f840d5802e008401f81eb234202e410f91bd031204343f392648173177c4e589a106820d3c0858733071a0e5c3b989bc813f07ac80e91db05f6027c06a8123007e008400b83b50abe1a0c05c84691b5a40fc17e90fe81ab464c94c40cd807e00846ec40bd82221202051c017007e468401f8017014637942ef81250b6a255c07e8bf10382334a051c03f0042005c10f89fc81371ccc34982ab0b260ab434583c90c8a04ec136408d8222272a02fc017007e2c7c00b803f004208ec922855f09ce03f4883403f8f7e17d4010803f23c61b5c036808d23b21b5c004821723d612d4051810f0bbe026c309805e81471dec63e409b918a0c7c1a5892480db17d48eb91d9029601b2046c5f523b200fc8f1810d0ef647ac25a808d0136324423b84890dde1c344aa82952575026e36b82170ef6035400491eb08ae177c3cf884b0ec5023636b8009042e1dec61c80211816026c093407d80da052c2ac83a480db0bac18d403f80fa17d40108b8300da475c8ec84b5007e0b4404680a3072a02f45778b01011f37241d585f1011d02f61ca8321183e30345a18dfd1b91028e4f18661139d023606689c2807f02f4051808d00da17d48ec84b523ae047457c83951b921bcc58a83ab0be200fa08ed1d7064230641ca83211b921bcc2828b43185d02f6051808d170602f2051c06d05a201f2046cb8300da475c2fa91d9096a02340108981072a028c36986fb0e4a27644f98475075617c4416851323060f44259852b0a5a137c22c82c50f41044e261809a817b2bac1908c0a815f02bc05e408d80422732036cb830042478425a806d011a31f45838ca90193087c18f408d933a270c4bb8611023901b68f084b500da02340898b1d0662087c064411d86822312089d1e1096a026a046caeb043e02341a08bc480db00844fd802100da2732082c0af126903365708321180102f649a85b50efd026e1ca8c9908ae1b4c78783d28103177c066407d80fa17d404091d8811f00fc379408185d617d405e823080fb020403e8b83023a475c2fa91d9096a00840958113011e0c842ef81050692017c575408f811e302c1ca831f157e30441a6809a825725642ef805f1399049e4d3831f1351047601082de8227044c1908aef063e2b82089cc01021f0c7c6064105940e0c7c502408f947a0c7c51f40818bea478425a91f70102023a06ac395063e14942b38c9e811f0024047812b0193177c02f408f801226b4046ce3719190206004807d80422b2202fc3950199015e8eb85f50bca093c18a402b8dce3d02014d0bb04d23c9a010c06b004200a43cc82c9005201ac01087990d7a005c554899b252a017c015839500ad00ae41283470f9d00a601487bf0042005c4494029804202fc06480811cde11bc00b807d011e0224015801900d6043c08983a3083200a404688350cc22122046c1050ff2) (ReplayFast.packedGroup 6 0x9fc0cc41b5877a0efc15285e50bce499402781b5055238841148d20836b39641148d288367385c1548e4e835f384c1548e4a835302d471e82e4834f179c63e8d571941067e2f480fc8333179499a4193802e1fda04fc0fd013e3872037c61900dd06362f28a24831707b40c4c7b1001d02d62f285e9016905ee2f285810d2a3b6a0a0c0fd013d044e1e48e8681f7349469985291a9103b60a0907e81930af416090c4811f130c46240838b82228200ac0fb002901e607d867680db00944fe40458c86056a012c02504c6005c022800900be2e845bb84d103162dcc2e58b670972020c182404584c6005c55380fd02f5009600b80450bf605ec5538017008a2e1c0c58b67098600945cf91d7172a2e3c1ca808f16e5011613180ed00da098c022406d801203f2012c263002e009400480fd02f62a940bb8078804b098c0128045808a01b40764025802e03240c4818d004a044c5c08c7d169e306c399931482270634089407980f22c1a0c6c0c9002e2a9c0c5c76d23ed062600b8b87097a05fe00b8b72804b00942f991f7002e2e1c089c01702fe2d9a03cc01702250096131801704be00940048aa6804b162c13185590b16098c00b82df004a119c6ee825d06b21c540c486b505a603ac03c41899efe3e2c22b8b4482272a540898a9c82f703b4064c17b002e05dc5c78b6701922dca0bfc113171d05ee1908179802e2d1a0bbc4cf007105d688182fd20810206110808082e7005c5bf408d811a25fa06fc01701be262a0b8cdc1072a38ea0b7c0a5254104a6204875e81f7005c3fa40b389a200e2019c03305220f24059409394d2110c5334039801200e48f08aa6807300e48f08b8e807347848ec85c900722e6c5b9809302e100e609491e1173e0b448f086090aa61b7436c8c9b05ea08ec07d85a10071009e01392d8825347845b98173071a05bc5c785130a3e1c7c3018129170e12f4364417382de47642e491e116e62e3c3308171876e2d9a0b7c6d923c22e520b2c1eb0f2904a60b291e103ee04bc304827f025105960fb86d90c12478428783d70f29058e4a681111911057e0e38364829f3c347c784ab1ef505262d6830d0616017a0a1c2c914f9050682f852920e504fe68080170886016a016ca1f08862892013c02d004e0e6412240df802e037c5b8413b8bde4c2a09bc0170d3104ce00b880e81fb03f419e4131a50e4ca411f412d802e2e2a095c43d109d04a626887bf0a22142c09791a91046006c3f84127802e403a092c125002e2632092c017167a0c8454d41218bc63a7a08ccf2d0b1d043e6a2810b9d460efc74340f9822a03e42b283dd173103a60748aa481f727fc4b5895b0442263a077cac913de2a0410d8b0e81cf067422780e7021502ee00b86a6810726545a3920706c2043c09283690232049c0a3812106d2049c320808301761b5488f40bb84d21b547c8408386d2049c077808304ca09a479f8f1f1f224a7405d80fb1de1020e1b4812701de44647a8909d20c203740308083035e125488f925d017606cc89040fb835e020c16182691f263c347c3842901f603649374127a18609a47984125a21609a47b4411d973e2e542ba8b9a821f043c1068984821f1b6412f410b882608443af41019b3a366c30d40fd802e057c18040f589720352058c0b102f903b600b8ba08187005c5504021826e030c01040e991e204445b240df864a2a5a06ac01711862dc205ec1eb017a0dc4066c017256502f64cf81cb0179032e00b8d2a81870f341e29138817b26d412340b983de034205ac23b1c4a027e4b3809f161a4914509409f93da2c3453f4007803e00c404f800704b21f1c00f802f006247243028a2b0b42076a003c03104b2007c04f85cd0b8a00bc01880b50f8e001c8e4860506aa152c1468a2b077a03cc21b846f03b60a7c268855c816b139495b881107d20012051d22f0ca1027e35a83b3018a03b490880de813713445bb86090be6156203ec4d10dbd00e601c9317079a0f0479c40798ada0aea036c01700d3110c08a405f802e045202dc0170505015e8e4900d1936105a015c221043a2a940358992805314c4454402581860b92010cf6507823d9a00bc021002e2202010c02100d6009401580571cba00a202bc02100d60094014802b0042015c01285f723b201ac0a58b8d24ee0b92022c9ef008a33da02bd1e3004100ae010802b004a01ac014c01713de00a4022c327185100ae010802b00d6478c03686d6805700842fa806b23c601f436b402580120086012801700ae00ac0128021002e016c022801723c212d43f981eb00be32c43ce8b0f17c6320c62d83410dc5017e0528d1880b700ac012817a809b3b5402d83c307924512022c7e519ed00ae01280170fca00a42fa91e123ee12d400b879d1906325c587882b128d009600b80251cde0112012c021002e00ac02f8069004a005c2348c65009a134c03c85ef0bfe1d1c3778c83233a316a03cc39d1942319c8c78c4480bf01a401284eb002e017a034c017170601160348dc0804b0084012801700570b243df8dc0804b005c67a8017004200ac164856f014a034c012809b013e12f42c3804509a6028c2fb82550a8e0bcc28c80788147005c04f809b097a15bc07a83ab0f2233b2022c0450041009600b8cb1002e336c00b84eb19de0094679402b802e01a40158dc0813f)))) (q (q (ReplayFast.packedGroup 6 0x12600b8996801700542e085bd0a8639d4024800b1a8900a600a85e50bce00a2005c0eb0766007c0054049802a00ae1398d4480530e749328d2e802b00542f4804b0592179409b4015802a18648e4802901a6293c20b83ed0122012c2f480b7009100a60258263002a47242f285e70c3217a41ce802b04f609d401488a3009e39ec00b80510a4e155425280f8809f179c1ce80150056228c996804b04f617941e492651d6e013c00b80f50229014673e8e131c5e3a3406e865a8057179c1ce801500560694028402b8bce0e74032804b001a17942f48e3d05ae00ac02f8a4d14c229a48d086e2809700542e085bd009603cc0cc83ed201a10e4018806908da166c2a1801704b101a62f385e5002a012c34e819900ca3b2426980f3239225ec170801500960fb40cc85e52392179c34e80651d92134c4bd85c1006210e480680f3032616f40cf81a9002e188c12c92b70a85012e00a91c90c32012c09c80d28097012c2f3839d00a3044c75e404b802a17942f386190bd2157c71e823b013e034c1ce8033805605046ad402b801a17942f38a5114b6295c52c813b14a5005600685e50bce17a4015801500663a4c3ff83cd073a3a8c74d83f70abe134c2c58e3d0b3213c411d8ea71c2e0524214803b013100ce00a802b001a17942f385e907860efc75e8e7d0abe0e7471e83f70476052406d8e1c802b00ac0cc8025002900ae00681930bca098c00a827b04ea00ac70b8e33009616842aa8d890a4e0fcc0c792e303ce0fdc6f982dd0c9600cc6b58637056229940ff8e4e8097098c00a827b0056385c13a8e3303fa17a400b803b001a179c30c8e930ffe03741ce824500ee0fdc31b863905ba1a0453284a91ad623e4915839f1cce363c36586430f6206546d984951ba500ae131801504ea09ec00685e50bce18642f483c3078a0efc0158e1d1cfa38e475b803b073a091400b84d307ee0b742788051073e1b2c03481450096176c0aa81ed1b8236540d880e8809736e403885e70bd237e40ad804b0a6d01a627885e9002e01c42f381a303ce37e4286820702ca012e0c187b080570efc1e283c304c6005413d800d032617942f385e90b4236242b983f325c60fdc16e80330592370405d8e3b041e164200ac071001a179c085839d07ee0db420882dd1af100362e085bd0bce17a4152800d016e08ec1698dd504f609bc7ee835d021d00361528069016a098c015801500660fb48e4869d201a007c29380491a2a34846978d370ebe0fdc6a28275005234946a483ad1a6234a40068688809300cc1f6801f0d3a03cc13185e50bce012c02480651d92134c28085071af23b4c70280a724fe06ac0c181e506ce04f2032c3cb1d0d0126806852707da007c21c80f30c3209d42d080291146061c1d680d3014e060c27880f304c6064c03281e50e9607c412386cd03860122032c0f306760d9c171404b807a00ec70940499bd6379c0648da3049a3712019c015006616844a28d88806735e4332810e802b09fc1398033002a35e40258128802b17942f386191c4a35e47218ea31d62199403281fd06f23a1c1de8049002900ce139827f0b8216f421c900d260e150a015c0b5006600ac13f8ebc805700cc03480b500a20a940398d3b1d260f1475e8eb704ea00aa019c069016a0144152810100e60db405a82a500d20144080807304ea02b4015c5e70bca134c25a80b5054a01a4028807301ca17a400b81271d82029c69e801b006605946718dc1036200aa0b2c50324f5049e05a82a500d2014403980e50b8216f42f285e70bd23a1426d80bd0dfa38ec6e080d50a9611d41ca8789027d02b607285e50bce17a412482451a7a005c1518165032e144409784f3024d01ce07286192392293c20b80ab015a007c029835d0d2e17942f38e8509a601cc5e9854f05c5040630c894101c204048e48139949e105a080c27304fe17042de85471d4609fc2f285e70c3217a41e08ec909a6055c7428101017a04e4096c3ab00b501462f386191ae204b46b3839d01a6106c6b5837d07860e8c0288d14825b0f246bc827f1a2902d603482a50bca179c05a812d034e03ac36e86b500de359c6b89265078e013c1148d74834f0a9403480b5029217942f48151828234820a4c5e70c32027c6b883c3079235ac6b380d30739027e2f285e9013e17942f483c307920f340a481411c2d052607285e50bce18648e48a4f082e3a0405580ad09a6007c34b8e84825b3af46bc86b506da35145278112816b0a940cc80b480d301a41529236816b17a407e80b481ef0eb41f640f589a602f474240159d92134c0ab85010a0e05440808ed31c0a36fc0d580f70956005200cc5e70c323af46a283bb1d0e0e7412281d300a20062034c6190122179c0d7839d01a606cc034808b01ea0f0c09682a91c4a066470e412d9cbe066472a40f59a520aa469040698122179c0d781930bca17a403484b518ca21fc07a8e3a80d301a42f28cf700d217942f38ea5071a17948d0812d1cd2341a096c5e50bce17a47dc8ae880d3005c2f38c33073a0e3430c8149022a01a416b812d0bfe1d1c3a686ef0c62164c22684570836069c15f8ce2835f024430c81af0372034c0da81b283730a942f285e70bd249940a4801700d230cc3ce91fb23e106d60d780910c320efc0da841f037e0aa472f81b91a5106fe7128d210373) (q (ReplayFast.packedGroup 6 0x5c6c58059002609d41308031002b074c93680568027000401c837101861c740ab81c3033a00446c580cf06b202cc0038075017a004c205840d009a00ac0458cc1030214a41474013800200e41b880c30e3a055c0e1819d0022362c0678359000e4adc0e380b300ea02f41318033246e060c1b387c70cfe1054026808b002603b402d804909d2017a009c013009603741e190e520ca428c01d866280270f241dd8f7709aa3c6a008c033000e02a417088750aae004408b91fc800f000400981dd1d8a005c4cf81eb01c6001a009c0170002004c2a98014802700046a587f7133e0b6c95986cd0002352c4cf81eb05a20b6c16b91d704be007411d801307b2016427e839d06ce056c08f80ab0052018a009c00103d6267c6a582d700721ad40ab80131541001e30b80072416057c032815a80cf019c00e8b0e80d302cc000406780ce0b5c00e80251301019e000801d01662c1c0338055003a016457540558002115c01c84b5072a0152033c01d16390196000867f256634ac014817324da194202fd14909aa429202bc09701820f2402b405b9eba3d3c78580b51e3901660bb8000809f115c02c402983860644550401f96e62d9c15784b923a5007600b806b002900268ec80018002013a002c6d30c9228c2000c001061601b4037800102e60014034807308ae007c0b3816d24460192002c2d7013d0006027800900de013c1a0861100ce000417a80050592016a002c6110bc60d0417484a70c42019c00082ff014a01f4002805e800300a402780010039019e04c83410c22023c0334029810600a202dc02501be001402d402985ea025401480930132178c25085050a4a0e54033402980520264110807d01260bd404a808f00f100ce0208032813b355c27691828023031405f80110139023601280171329022e4218cb48107013c01282c90105015e859917709aa45ba028c0511dda0f347fd405187820f14777402d805a42ac1e68f1a805b0f040164049a19e433426a9090805b0f1478e40098012014200fc4bd0e8500460f180b8800b12e4240400181660044000800500d6014408880648023007c0334005803e000400480b3004a02340454001821a4a840f880010a1a066c008922f000a005c97e4011802e043495081f10002143400c802b082603840db4001817a043400881f103364a8401680190d6a02ec97f828700020a14149856300ad00b636f850102b90046086801103e2066c0e28a710a2e110401680cd000900b60f8819b038a0b6c00c92a1009202ac00d91fc802304340f8819b00324a84286927f0022006c01687af0009007e6c9810d103e007c70340bb8056039415c82e0812f3e5404b8f22816b00943364091804a0242058c2b9005502b600b8b86814b088404c40a1996a257c4e880a112e5028e5b982af16ce20e45c7404f809e04da04fc0250105007600e93208133007467b404f803a013a046c01d0119025600e8108812700748d04091803a0cba045c01d1155020e00e89fc80fb00745304079803a29e2039c01d1a1101be00e8bf080db007465f4069803a33aa033c01d1925019600e895680bf0074534405b803a272a02bc01d1a0d014658f801d802e0072020c2d100a205cc0c181eb00ae0294158805b00be05f40588285008205a4165865109aa191c917861d06aa108414b82430606019c27b82c100f1017e0f580511a26015a02dc1eb002e4bf41b840578c2e391c943819c80a317440f582c90ede0ad4098819c808346bc0658004803322ec16480190082009427e4041917600641ce82c900fa07c427882a503060d9c168855f21963a2c0ec802b0cf64a9c15c8ff901ae0254020803721da0b4c7ba4029802e00a417a8136805307b4550874b0dbe033c0e581c30052039c6c6404f80d601b2025cf1909aa3db2005c00b248d012600586aa8067002c8cb402d80161b02015c00b0c3500a6005861b0e9607c42018aa11a564bf40b9871d0a1a055c051401d803a017a00fcd93039213345b4401d88862e3a00cc1f102de4a343c04015804a2652006c02513f5002e00585e5001a005413a933c802b003400a80491a890036005800d0bca17a400c801d1152007c751801700520b2404983ab027e29f2014c5e50bd204b406a401f801617942cc8554803b006400a800d0bca007413d827f0a9e348400b804f002e002c2b985e50bce17a405d8dc11c76035423a8395097221bc18b8aa505fa0464245401d803217042de85e50bce17a42a38fdd06f63a1c00e801f059205c200fc017002a3514075800d0bca00b4171401d802e003471e82d7022a063200cc0150b8216f400c80331fba351400f920a8033002c00a85e51152156c7518d450d6a160c00c400b802a17942f4800b0052156c6a28edb01d60ecc00e801f095a0d747218ea30a5203f46804029802a00a413a802a8053002c30c802904fe012c09a805102f5012e014827f001600342f285e91d463b6c721852900b604fc0a1402980a2002c00a85e50c323404014805701f5002e00a800d0b7a179430c85270016012c131827b04ea09fc2a780831a92348469291c903fa34c469b8689252e06f469480510052034c52782b101ee105a028c017001a179408a804f859200b2025c00b006700542f285e90332157c71e823b02a217a411d85e501d6022c35a806f0065) (ReplayFast.packedGroup 6 0x12ac1e7400786b205340a381bb028a009c1248def03da001c8198b7322860eac0b18b14800f001c0028395007e0eac019403f807e40da003cb6d072a001a01ac017006a2dcc25c80050032079c2778d98806b005c01d803d089a37bc00085c9006a32d45b78b6d008e0edc00383950089011e65a844d071a01161058575197100d601e8def000217142e480350972001401583b6807312e4002402b881e00aa017c039003a0d7401787b10545010e26e80ac80832d9c1ca8b8e80032ddc0004003800607e201ecfd9000100ee1f7800080734784000403789a20002018c609000100960018b468037133c00040158002023400a801b002e00740028aa7099e01ec1a38b7300222e541d58e9522ba12f40568b8f16ee06142e48740802b005c00e8aa702fe12e401884750072162c00d8025002e007401b8014806300046c5817f0972005c5ca8031171d00e601280170072262c0008017007200ec2a982cd16da286c1ca8ebf1f7100ee00b8b6f0073005c0468b9f059a12e400d8347002e2e3c5138395010100de4c7896b072a0d1c0824033802e2e22018c395013900a600080030be600747e481328037000c0bc4019897a02b200ac0010006007404d81248027000c617401199360e12006cad708a62c42005c4cb0001001e00b8b58800b005c5b34003800201640348003039e001c63e8039096a001422b84ff0ec21c42003c0010072000c0aa815900b201a400384b5003a0014006801300220e441ca8cdb007e316c005816b08b9004e0348ca900aa32c2008cd5700221bca006c069001a338402a8cee802315dc2828d652306115c66d4005806600a2001c003000a0e5400c808d0592002e02c800700ce007401f8cb10ee2181c540879d0241001604682c900b2298c641800d00b232240438066800700cc02c8003192201640018c6f0002006422b800300b20234164801d000e0bbc0068039096a32248c180051905000e00c8033000e000c4aa800708ae24b4000800d000e00e425a809d1299000e0008003011a0b2400b80670bc600e425a92cd008e1bc42d986d1144d000e0008019011a0b24019800d000e019c01c84b5003a000c45f84850de614142bb800b07560f3c22b89548017359449340038002019c01c84b5259a1bcc2bb8111003202341648033002e00c400d85eb0762000c22b801119e9000e0008217003200cc0468069007212d41e9807100c2000c00a801320a641a40e8864b00ea11a431b91a504ea063c005906d20ba41c483382c5084d004e00080390296004c8184015811a0b2400b8007003a01641b382451c1e056c16a82750206190c69e8014806300c40008067007212d496686f30aee141400c800d079e00ec00086ef0e1a00e425a84ab09f500c60338019011a0b2401984571516088467a401b8062006c0008067007212d496686f30aee1414303808d059201640068007003a0f4c1e78071006e056c65a87b11aca003c5338daf024100c60008067007212d496686f30aee141404682c9001a052c01883cf006e00ee65a8d65196100de006806707562a141108cee806300040338039096a4b3437686f902220064019800d08ae32f4018847500fd0066000806900b231f40068039096a0062019c2d70119006e04682d7003500c601883ab19fd00c68e984f72041006e00d8029802e2e7a00dc00100b201a40068039096a115c63e801999c2336c07f8ca8801b00046c591d7001a00046c58059004a006400d80551399006e00080251b1602cc4f440198002362c01289ee8027006c00080130072141c00c8007039e113403385e3096a0074164832b159a00a40888757127d00a6000805900ce178c01c84b50eae31f200dc0170002006c00c8d8b055d008e1d58b728037000400980f10072141c00c82d708de10f421c81551b1640ec00b811c8033000401c8013000e019c01283fd10e6016428381cf089a178c25a875718fa273c06388a480270094000801305ae0b448eb8873003a001c19580a1000e019c45689a305d200040338039096a007402c80ef0ac22732009c0010166004a00ac0431232227447c801b0d19004e03a80c280230884511400783d6001c008806908d2004c008806905a6001c012801513f6013c00e823b00020a5c15b867e802b004400b837105aa0b2497e8be48027001c00982c9008202ec00080390026008c0d0814b000e004400c82c90306009402c839d08d20d9c00a40238002004c16480890071004e00080110072004c07080848027005c0038371002618aa00ac9fb09fa013c00a4013800e0044034846906e2004c02c839d000202f403482630306019c2f1803906ce005c0db814b004600c4014803d006637ec7ef90bd10b60be4110876319e900ce09e8653035641ea014cf891dde3cbc0d580d703aa00a433e4031802e01a400e8367079200c43458ee51dce3bcc27b896c80631914014c6270121008e0338367002a008c7758f371ee63cac2b481ab09ee21a40eb822100b9008e011803b006e3f9a011c0dd00ee18f400dc4e3012100567b790c920d2008c873401381ca02ac00d8053002e0112008c00100660dc4003801d00b200e405980e3002202f406180cf00ea070c38e815702e6004c13d8241016e0052009c001002202f41b880c3038605cc01c871d02ae02cc0038075019e))) (q (ReplayFast.packedGroup 4 0x7b409585c90b8a0f7c1db87bb004e054c32080211e123e0401682c7035a036402880b1014d003600b803d173e05cc307801d002e2e3c0128aa70bbe0032000c03b002200f400e8e991d3a005c0008025173e2a9c006c3470ec50006018803b0022005c00381070002048c001c27f02c1000600b810720ea4acc89d84210006000409585c922ce4afc163815302363dec32080dd035a42b2003c03d000e00340f380010b9217141db84ef1b3200ac367400d806200ec0038011006a005c01e801d1bde495c00a800d22c605cc0218cbd08ae2daa006c10700220f0c0118b73001e053c0a9827d02e6010c0ba4007806a005c01d803d003a0d640068007089a37bc0f68b73000a0eac0098395079e1b4c019c87902e5004e74e8475153a20ac4754007803a00f401d8031002e003400a8035000e0d6400981ed04fe00fa009cb9f08ae31f45b580ff1701003601a803b007a007465a8033000a0e540068def002a355c37986f10a0a004c00783470865003e58384571621003601d8cb5003a00f40188017000a00cc1ca8035000e0d640f681e7044a003c00a803f02a609f40068b7901a100361ce800d20660bf4874403f803a05840c48248801f07b400e803d0076001423a8033072a00d422683e70eaa1b4c1e9807102c21ec4007906b22a6) (q (ReplayFast.packedGroup 3 0x425a8b8f01fe2d9a004c005000212d400e8b0f00362bac07f8af8800f0e54057400580522e52001c0370003023400b800104fe00c2000c003002a000401e800500ea35f2002c001025e142a001c03d089a00042888017000d000600b800300020102001c003007a0014003c0ad08ae2e7a002c007000600040e78005015a13fc019870c800f000401c8b72800700242f58007000200ec001838d073a117c28484db003d000e0f6800d007600c40008003029a002a006c01d0002062c0a9803b03da002e01780a28003005c000803b055d000601d8011000e10840628001001a11341e6801716e64acc08380190016) (ReplayFast.packedGroup 1 0x2e00940048347000600040028cb1015a12d400d800718dd0016000801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37382 : (runProg 6 (evenMask 217) (s37382,get4 s37382 0) p37382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h107 h109 h110 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4396 u93 93),(R Z7029 u52 52),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z5195,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5610,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3105,Z6338,Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R Z7288 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1020 u92 92),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2136,(R Z5777 u114 114),Z2136,Z2136⟩,⟨Z3488,Z6614,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z418 65),(R Z4977 u93 93),Z7560,(R u65 Z418 65)⟩,⟨Z1322,Z5398,Z1322,Z1322⟩,⟨Z2485,(R (R Z5868 u63 63) u127 127),Z2485,Z2485⟩,⟨Z3733,Z6749,Z3733,Z3733⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5087 u63 63) u127 127),(R Z7852 u52 52),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5488 u27 27) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6108,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R Z4154 u107 107),Z6868,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4450,Z7075,(R u65 Z25 65)⟩,⟨Z882,(R (R Z5218 u27 27) u117 117),Z882,Z882⟩,⟨Z1977,(R Z5634 u117 117),Z1977,Z1977⟩,⟨Z3320,Z6386,Z3320,Z3320⟩⟩,⟨⟨Z291,(R Z4912 u107 107),Z7367,Z291⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5323 u27 27) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2196,(R (R Z5796 u107 107) u114 114),Z2196,Z2196⟩,⟨Z3531,Z6644,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z478 76),Z5018,Z7629,(R u76 Z478 76)⟩,⟨(R u28 Z1405 28),(R (R Z5418 u27 27) u93 93),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5974,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3783,Z6776,Z3783,Z3783⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5113 u93 93),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5508 u27 27) u63 63) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u88 Z2923 88),Z6172,(R u88 Z2923 88),(R u88 Z2923 88)⟩,⟨(R Z4222 u109 109),Z6887,(R Z4222 u109 109),(R Z4222 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4584,Z7167,(R u1 Z41 1)⟩,⟨(R Z915 u114 114),(R Z5239 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2018 71),Z5715,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3372,Z6440,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R Z4933 u117 117),Z7411,(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5344 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2250 36),(R (R Z5819 u109 109) u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3611,(R Z6684 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z525 76),(R Z5042 u114 114),Z7798,(R u76 Z525 76)⟩,⟨(R u62 Z1507 62),(R Z5438 u27 27),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2660,Z6016,Z2660,Z2660⟩,⟨Z3840,Z6803,Z3840,Z3840⟩⟩,⟨⟨(R u71 Z742 71),(R Z5148 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1823 36),(R Z5548 u93 93),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2951 121),(R Z6228 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4280 u107 107),Z6917,(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4640 u109 109),Z7223,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u87 87),Z5275,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2064,(R (R Z5752 u63 63) u127 127),Z2064,Z2064⟩,⟨Z3424,(R Z6488 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z361 71),(R Z4953 u27 27),(R Z7499 u52 52),(R u71 Z361 71)⟩,⟨(R u88 (R Z1231 u87 87) 88),Z5375,(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2412,(R (R Z5846 u63 63) u127 127),Z2412,Z2412⟩,⟨Z3670,Z6714,Z3670,Z3670⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5065 u109 109),(R Z7825 u52 52),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5468 u27 27),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2731,Z6052,Z2731,Z2731⟩,⟨Z3879,(R Z6827 u52 52),Z3879,Z3879⟩⟩,⟨⟨(R u76 Z785 76),(R Z5172 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1888,(R (R Z5575 u93 93) u114 114),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6292,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4330 u27 27),(R Z6944 u52 52),(R Z4330 u27 27),(R Z4330 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4412 u93 93),(R Z7051 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5200 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z5615,Z1954,Z1954⟩,⟨(R (R Z3123 u92 92) u128 128),Z6348,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4704,Z7294,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1030,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1030,Z1030⟩,⟨(R Z2159 u46 46),(R (R Z5782 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3500,(R Z6623 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z430 65),(R Z4982 u107 107),(R Z7576 u52 52),(R u65 Z430 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5403 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5872 u63 63) u127 127),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3756,Z6757,Z3756,Z3756⟩⟩,⟨⟨Z657,(R Z5092 u27 27),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5494 u27 27) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6124,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z4170,Z6875,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4524 u109 109),Z7091,(R u65 Z29 65)⟩,⟨Z890,(R Z5222 u93 93),Z890,Z890⟩,⟨(R u7 Z1987 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3324,Z6400,Z3324,Z3324⟩⟩,⟨⟨Z295,Z4918,(R Z7375 u52 52),Z295⟩,⟨Z1082,(R Z5327 u93 93),Z1082,Z1082⟩,⟨Z2206,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2206,Z2206⟩,⟨Z3566,Z6652,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z482 76),(R Z5026 u107 107),(R Z7665 u52 52),(R u76 Z482 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R (R Z5423 u27 27) u93 93) u109 109),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2632,Z5982,Z2632,Z2632⟩,⟨Z3803,Z6780,Z3803,Z3803⟩⟩,⟨⟨(R u7 Z713 7),(R Z5118 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R (R Z5515 u93 93) u114 114),Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z6184,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4246,Z6893,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4596 u107 107),Z7175,(R u1 Z45 1)⟩,⟨Z940,(R Z5243 u117 117),Z940,Z940⟩,⟨(R u71 Z2023 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3378,Z6460,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),Z4939,Z7463,(R u71 Z326 71)⟩,⟨(R u88 Z1219 88),(R Z5348 u117 117),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R u36 Z2259 36),(R Z5830 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3642,(R Z6694 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z574 76),(R Z5047 u117 117),Z7803,(R u76 Z574 76)⟩,⟨(R u62 Z1515 62),(R Z5454 u27 27),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2664,Z6026,Z2664,Z2664⟩,⟨Z3860,Z6810,Z3860,Z3860⟩⟩,⟨⟨(R u71 Z749 71),Z5154,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1831 36),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2956 121),Z6240,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4294,Z6923,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4650 u114 114),Z7267,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z978 28),(R Z5283 u107 107),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2077 u100 100),(R (R Z5757 u107 107) u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3430,Z6576,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4958 u27 27) u109 109),Z7542,(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5851 u63 63) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3689,Z6718,Z3689,Z3689⟩⟩,⟨⟨Z605,(R (R Z5072 u63 63) u127 127),(R Z7830 u52 52),Z605⟩,⟨(R u28 Z1612 28),(R (R (R Z5473 u27 27) u107 107) u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2744 u54 54),Z6072,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z4056,Z6852,Z4056,Z4056⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5177 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1897,(R (R Z5582 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6300,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4342 u27 27),Z6952,(R Z4342 u27 27),(R Z4342 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7059,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5204 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,(R Z5620 u107 107),Z1963,Z1963⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6368,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4730 u63 63) u127 127),Z7302,Z247⟩,⟨Z1041,(R Z5314 u27 27),Z1041,Z1041⟩,⟨Z2164,(R (R Z5787 u63 63) u127 127),Z2164,Z2164⟩,⟨Z3506,Z6632,Z3506,Z3506⟩⟩,⟨⟨Z459,(R Z4987 u117 117),Z7608,Z459⟩,⟨Z1384,Z5409,Z1384,Z1384⟩,⟨(R (R Z2506 u110 110) u128 128),Z5930,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3761,Z6763,Z3761,Z3761⟩⟩,⟨⟨Z679,(R (R Z5098 u27 27) u117 117),Z679,Z679⟩,⟨(R u36 Z1723 36),(R (R Z5499 u27 27) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z6144,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,⟨Z4182,(R Z6879 u52 52),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4554 u107 107),Z7147,(R u65 Z33 65)⟩,⟨Z901,(R Z5230 u93 93),Z901,Z901⟩,⟨(R u7 Z1995 7),(R Z5647 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3335,Z6420,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z304 7),(R Z4923 u93 93),Z7383,(R u7 Z304 7)⟩,⟨(R u88 Z1105 88),(R Z5333 u93 93),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2212,(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),Z2212,Z2212⟩,⟨Z3583,(R Z6666 u52 52),Z3583,Z3583⟩⟩,⟨⟨Z491,(R Z5031 u109 109),(R Z7680 u52 52),Z491⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R (R Z5427 u27 27) u93 93) u117 117),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2645,Z6000,Z2645,Z2645⟩,⟨Z3826,Z6789,Z3826,Z3826⟩⟩,⟨⟨(R u7 Z720 7),(R Z5123 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5519 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2943 57),Z6204,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4252 u63 63) u127 127),Z6897,(R (R Z4252 u63 63) u127 127),(R (R Z4252 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4612 u107 107),Z7189,(R u65 Z65 65)⟩,⟨Z945,Z5258,Z945,Z945⟩,⟨(R u36 Z2041 36),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3385,Z6468,Z3385,Z3385⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4944 u109 109),(R Z7484 u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨(R u88 Z1223 88),Z5363,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u76 Z2287 76),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3651,Z6700,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z7810 u52 52),(R u76 Z581 76)⟩,⟨(R u62 Z1520 62),(R (R Z5458 u27 27) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2701,Z6031,Z2701,Z2701⟩,⟨Z3866,Z6814,Z3866,Z3866⟩⟩,⟨⟨Z773,(R (R Z5159 u107 107) u114 114),Z773,Z773⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R (R Z5560 u93 93) u109 109) u114 114),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2960 121),Z6264,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4309 u63 63) u127 127),Z6932,(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z4664,Z7271,Z141⟩,⟨Z1000,(R Z5290 u109 109),Z1000,Z1000⟩,⟨(R Z2082 u100 100),(R Z5765 u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3446,Z6592,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z369 71),(R Z4964 u27 27),Z7547,(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R (R Z5384 u107 107) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2454,(R (R Z5858 u114 114) u117 117),Z2454,Z2454⟩,⟨Z3710,Z6727,Z3710,Z3710⟩⟩,⟨⟨Z618,Z5078,(R Z7838 u52 52),Z618⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5479 u27 27) u107 107),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6082,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R Z4108 u117 117),Z6859,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨Z800,(R Z5183 u117 117),Z800,Z800⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3032 57),Z6320,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4358 u27 27),Z6959,(R Z4358 u27 27),(R Z4358 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4436 u107 107),Z7068,(R u65 Z20 65)⟩,⟨Z871,(R Z5209 u27 27),Z871,Z871⟩,⟨(R Z1972 u110 110),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3204 126),Z6376,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z270,(R Z4906 u27 27),Z7317,Z270⟩,⟨Z1049,(R (R Z5319 u27 27) u109 109),Z1049,Z1049⟩,⟨Z2186,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2186,Z2186⟩,⟨Z3521,Z6637,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z469 76),(R Z5008 u117 117),Z7623,(R u76 Z469 76)⟩,⟨(R Z1390 u92 92),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2547 121),Z5960,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z6771,Z3776,Z3776⟩⟩,⟨⟨(R Z699 u94 94),(R Z5104 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,(R (R Z5504 u27 27) u117 117),Z1743,Z1743⟩,⟨(R u88 Z2911 88),Z6160,(R u88 Z2911 88),(R u88 Z2911 88)⟩,⟨Z4192,(R Z6883 u52 52),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4570,(R Z7156 u52 52),(R u1 Z37 1)⟩,⟨Z911,(R (R (R Z5234 u63 63) u93 93) u127 127),Z911,Z911⟩,⟨(R u71 Z2010 71),(R (R Z5651 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3352,Z6430,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),(R Z4929 u109 109),(R Z7397 u52 52),(R u7 Z314 7)⟩,⟨(R u88 Z1118 88),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u36 Z2244 36),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3593,Z6676,Z3593,Z3593⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5036 u114 114),Z7777,(R (R Z517 u12 12) u27 27)⟩,⟨Z1469,(R (R Z5434 u27 27) u107 107),Z1469,Z1469⟩,⟨Z2649,Z6008,Z2649,Z2649⟩,⟨Z3830,Z6799,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z733 71),Z5141,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),(R Z5540 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),Z6214,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4262,Z6909,Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4620 u63 63) u107 107) u127 127),Z7212,(R u65 Z69 65)⟩,⟨(R Z964 u87 87),(R Z5264 u117 117),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u36 Z2048 36),(R Z5741 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3412,Z6478,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z338 7),(R Z4948 u117 117),Z7494,(R u7 Z338 7)⟩,⟨(R u88 Z1227 88),Z5370,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨(R Z2318 u46 46),(R Z5841 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3658,(R Z6709 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z590 76),Z5057,(R Z7817 u52 52),(R u76 Z590 76)⟩,⟨(R Z1577 u63 63),(R (R Z5464 u27 27) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6044,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3875,Z6821,Z3875,Z3875⟩⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5164 u63 63) u107 107) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1876,(R (R Z5568 u93 93) u117 117),Z1876,Z1876⟩,⟨(R u121 Z2964 121),Z6276,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4314 u27 27) u93 93),Z6938,(R (R Z4314 u27 27) u93 93),(R (R Z4314 u27 27) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4674 u114 114),(R Z7281 u52 52),(R u76 Z181 76)⟩,⟨(R u88 Z1008 88),Z5296,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u57 Z2095 57),Z5771,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3469,Z6604,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4971 u93 93) u109 109),(R Z7555 u52 52),(R u1 Z392 1)⟩,⟨(R u28 Z1299 28),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2472,(R Z5864 u117 117),Z2472,Z2472⟩,⟨Z3716,Z6741,Z3716,Z3716⟩⟩,⟨⟨Z625,Z5083,Z7847,Z625⟩,⟨(R u1 Z1672 1),(R (R (R Z5484 u27 27) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2829,(R Z6094 u52 52),Z2829,Z2829⟩,⟨Z4116,Z6864,Z4116,Z4116⟩⟩,⟨⟨Z808,Z5190,Z808,Z808⟩,⟨Z1925,(R Z5604 u117 117),Z1925,Z1925⟩,⟨(R (R Z3069 u107 107) u127 127),Z6330,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨(R Z4384 u93 93),(R Z7014 u52 52),(R Z4384 u93 93),(R Z4384 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4398 u93 93) u114 114),(R Z7032 u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z5197,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5612,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6340,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4694 u117 117),(R Z7290 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨Z2138,(R (R (R Z5778 u63 63) u114 114) u127 127),Z2138,Z2138⟩,⟨Z3489,Z6616,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4978 u63 63) u93 93) u127 127),Z7561,(R u65 Z424 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5400,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2487,(R Z5869 u117 117),Z2487,Z2487⟩,⟨Z3735,Z6750,Z3735,Z3735⟩⟩,⟨⟨Z652,(R (R Z5088 u27 27) u93 93),Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5489 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6112,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R Z4160 u109 109),Z6869,(R Z4160 u109 109),(R Z4160 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4458,Z7076,(R u65 Z26 65)⟩,⟨Z883,(R Z5219 u27 27),Z883,Z883⟩,⟨(R u7 Z1981 7),Z5635,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3321,Z6392,Z3321,Z3321⟩⟩,⟨⟨Z292,(R Z4913 u109 109),Z7370,Z292⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5324 u27 27),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2198,(R Z5797 u107 107),Z2198,Z2198⟩,⟨Z3534,(R Z6646 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z479 76),Z5019,(R Z7632 u52 52),(R u76 Z479 76)⟩,⟨(R u28 Z1407 28),(R (R Z5420 u27 27) u93 93),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2585 u54 54),Z5976,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3784,(R Z6777 u52 52),Z3784,Z3784⟩⟩,⟨⟨Z705,(R (R (R Z5114 u63 63) u93 93) u127 127),Z705,Z705⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5511 u93 93),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2925 u128 128),Z6174,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4224 u109 109),Z6888,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4586 u63 63) u127 127),(R Z7168 u52 52),(R u1 Z42 1)⟩,⟨(R Z916 u114 114),Z5240,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u71 Z2019 71),(R (R Z5717 u107 107) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3373,(R Z6442 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),Z4935,Z7419,(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5345,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2253 36),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3613,Z6688,Z3613,Z3613⟩⟩,⟨⟨Z531,(R Z5044 u114 114),Z7799,Z531⟩,⟨(R u62 Z1509 62),(R Z5440 u27 27),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2661,Z6020,Z2661,Z2661⟩,⟨Z3854,(R Z6804 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u71 Z745 71),Z5150,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1825 36),(R Z5549 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2953 121),Z6232,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4286,Z6918,Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4644 u109 109),Z7262,(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R (R Z5276 u63 63) u127 127),Z970,Z970⟩,⟨Z2070,(R (R Z5753 u107 107) u109 109),Z2070,Z2070⟩,⟨Z3425,Z6492,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z362 71),(R Z4955 u27 27),Z7500,(R u71 Z362 71)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R Z5376 u114 114),(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨(R Z2425 u63 63),(R Z5848 u117 117),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3675,Z6715,Z3675,Z3675⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5066,Z7827,(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5469 u27 27) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2735,Z6056,Z2735,Z2735⟩,⟨Z3881,Z6828,Z3881,Z3881⟩⟩,⟨⟨Z787,Z5173,Z787,Z787⟩,⟨Z1893,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6294,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4334 u27 27) u107 107),Z6946,(R (R Z4334 u27 27) u107 107),(R (R Z4334 u27 27) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4414 u93 93),Z7054,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5201,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R (R Z5616 u63 63) u127 127),Z1957,Z1957⟩,⟨Z3124,Z6352,Z3124,Z3124⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4706 u63 63) u127 127),Z7295,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R (R Z5311 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2160,(R Z5784 u117 117),Z2160,Z2160⟩,⟨Z3501,(R Z6624 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z431 65),Z4984,Z7601,(R u65 Z431 65)⟩,⟨Z1378,(R Z5405 u114 114),Z1378,Z1378⟩,⟨(R (R Z2503 u110 110) u128 128),Z5890,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3758,Z6759,Z3758,Z3758⟩⟩,⟨⟨Z663,(R (R Z5093 u27 27) u107 107),Z663,Z663⟩,⟨Z1706,(R (R Z5496 u27 27) u114 114),Z1706,Z1706⟩,⟨Z2878,Z6136,Z2878,Z2878⟩,⟨Z4172,(R Z6876 u52 52),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4528,(R Z7093 u52 52),(R u65 Z30 65)⟩,⟨Z891,(R Z5225 u93 93),Z891,Z891⟩,⟨(R u7 Z1990 7),(R Z5643 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z6404,Z3325,Z3325⟩⟩,⟨⟨Z296,Z4919,Z7378,Z296⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5329 u93 93),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2207,(R (R (R Z5803 u107 107) u114 114) u117 117),Z2207,Z2207⟩,⟨Z3570,Z6656,Z3570,Z3570⟩⟩,⟨⟨Z483,(R Z5027 u107 107),Z7668,Z483⟩,⟨(R u28 (R Z1416 u27 27) 28),(R (R Z5424 u27 27) u93 93),(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R Z2634 u52 52),Z5984,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3805,Z6785,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z714 7),Z5120,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1773 36),(R Z5516 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2940 57),Z6188,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4248,Z6894,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4598 u107 107) u114 114),Z7179,(R u65 Z62 65)⟩,⟨(R Z941 u27 27),Z5244,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2024,(R (R Z5726 u109 109) u114 114),Z2024,Z2024⟩,⟨Z3380,Z6462,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z327 71),Z4941,(R Z7466 u52 52),(R u71 Z327 71)⟩,⟨(R u88 Z1220 88),Z5349,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨Z2280,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2280,Z2280⟩,⟨Z3644,(R Z6695 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z576 76),Z5049,(R Z7806 u52 52),(R u76 Z576 76)⟩,⟨(R u62 Z1516 62),(R (R Z5455 u27 27) u107 107),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2665,Z6028,Z2665,Z2665⟩,⟨Z3861,Z6811,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z751 71),Z5155,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1833 36),(R (R Z5557 u93 93) u107 107),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2957 121),Z6244,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4302,Z6924,Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4654,Z7268,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2078 u100 100),(R Z5758 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3441,Z6580,Z3441,Z3441⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4960 u27 27) u114 114),Z7543,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u121 Z1265 121),(R (R Z5381 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5852 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3696,Z6723,Z3696,Z3696⟩⟩,⟨⟨Z606,(R Z5073 u27 27),(R Z7832 u52 52),Z606⟩,⟨(R u28 Z1618 28),(R (R Z5474 u27 27) u107 107),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u126 Z2812 126),Z6074,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4068 u93 93),Z6856,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u76 Z796 76),(R Z5180 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1898,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1898,Z1898⟩,⟨Z3018,Z6302,Z3018,Z3018⟩,⟨(R (R Z4346 u27 27) u114 114),Z6954,(R (R Z4346 u27 27) u114 114),(R (R Z4346 u27 27) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4430,Z7063,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5206,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1966,(R (R Z5621 u107 107) u117 117),Z1966,Z1966⟩,⟨(R u62 Z3183 62),Z6370,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z267,(R (R Z4732 u63 63) u127 127),(R Z7305 u52 52),Z267⟩,⟨Z1044,(R Z5316 u27 27),Z1044,Z1044⟩,⟨Z2177,(R (R Z5788 u63 63) u127 127),Z2177,Z2177⟩,⟨Z3509,Z6634,Z3509,Z3509⟩⟩,⟨⟨(R Z461 u12 12),Z4989,Z7613,(R Z461 u12 12)⟩,⟨Z1386,Z5410,Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z5939,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3762,Z6764,Z3762,Z3762⟩⟩,⟨⟨Z680,(R Z5100 u27 27),Z680,Z680⟩,⟨(R u36 Z1724 36),(R Z5501 u27 27),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6148,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨Z4184,Z6880,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,Z7148,(R u65 Z34 65)⟩,⟨Z902,(R (R Z5231 u93 93) u117 117),Z902,Z902⟩,⟨(R u7 Z1996 7),(R Z5648 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z6422,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z305 7),Z4924,(R Z7390 u52 52),(R u7 Z305 7)⟩,⟨(R u88 Z1106 88),(R (R Z5336 u93 93) u117 117),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2213,(R Z5809 u107 107),Z2213,Z2213⟩,⟨Z3585,(R Z6668 u52 52),Z3585,Z3585⟩⟩,⟨⟨Z493,(R (R Z5032 u109 109) u117 117),(R Z7683 u52 52),Z493⟩,⟨Z1450,(R (R (R (R Z5430 u27 27) u63 63) u93 93) u127 127),Z1450,Z1450⟩,⟨Z2646,Z6002,Z2646,Z2646⟩,⟨Z3827,Z6793,Z3827,Z3827⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5126 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2944 57),Z6206,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4254 u27 27),Z6898,(R Z4254 u27 27),(R Z4254 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4614 u107 107),Z7194,(R u65 Z66 65)⟩,⟨Z947,(R Z5259 u107 107),Z947,Z947⟩,⟨(R u36 Z2042 36),Z5736,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3386,Z6472,Z3386,Z3386⟩⟩,⟨⟨Z334,Z4945,(R Z7486 u52 52),Z334⟩,⟨(R u88 Z1224 88),(R Z5364 u107 107),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3653,(R Z6702 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u76 Z583 76),Z5054,Z7812,(R u76 Z583 76)⟩,⟨Z1553,(R Z5459 u27 27),Z1553,Z1553⟩,⟨Z2710,Z6032,Z2710,Z2710⟩,⟨Z3868,Z6815,Z3868,Z3868⟩⟩,⟨⟨Z774,(R (R Z5161 u107 107) u117 117),Z774,Z774⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2961 121),Z6266,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4310 u63 63) u127 127),Z6933,(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4666,Z7273,(R u36 Z157 36)⟩,⟨(R u88 Z1002 88),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z2083,(R Z5766 u109 109),Z2083,Z2083⟩,⟨Z3452,(R Z6596 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R (R Z4965 u27 27) u63 63) u127 127),Z7548,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u121 Z1277 121),(R Z5385 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2459,(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),Z2459,Z2459⟩,⟨Z3712,Z6728,Z3712,Z3712⟩⟩,⟨⟨Z620,(R Z5079 u107 107),(R Z7840 u52 52),Z620⟩,⟨Z1659,(R (R (R (R Z5480 u27 27) u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨Z2825,Z6084,Z2825,Z2825⟩,⟨Z4110,Z6860,Z4110,Z4110⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5186 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5598,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z6322,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4366 u27 27) u63 63) u127 127),Z6974,(R (R (R Z4366 u27 27) u63 63) u127 127),(R (R (R Z4366 u27 27) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4442,Z7069,(R u65 Z21 65)⟩,⟨Z875,(R (R Z5213 u27 27) u107 107),Z875,Z875⟩,⟨(R Z1974 u110 110),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6380,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z287,(R Z4907 u93 93),Z7320,Z287⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5320 u27 27),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2187 u110 110),(R (R Z5793 u107 107) u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3522,Z6638,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z470 76),Z5010,Z7624,(R u76 Z470 76)⟩,⟨(R Z1391 u92 92),Z5415,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2548 121),Z5964,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z6772,Z3778,Z3778⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5107 u93 93) u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1756,(R (R (R (R Z5505 u27 27) u63 63) u117 117) u127 127),Z1756,Z1756⟩,⟨(R u88 Z2914 88),(R Z6162 u52 52),(R u88 Z2914 88),(R u88 Z2914 88)⟩,⟨(R Z4200 u93 93),Z6884,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4572,Z7157,(R u1 Z38 1)⟩,⟨(R Z912 u114 114),Z5236,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u71 Z2012 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3353,Z6432,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),Z4930,Z7398,(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),Z5341,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2245,(R Z5814 u107 107),Z2245,Z2245⟩,⟨Z3606,Z6680,Z3606,Z3606⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5038 u117 117),Z7778,(R (R Z518 u12 12) u27 27)⟩,⟨Z1470,(R (R Z5435 u27 27) u109 109),Z1470,Z1470⟩,⟨Z2656,Z6010,Z2656,Z2656⟩,⟨Z3831,Z6800,Z3831,Z3831⟩⟩,⟨⟨(R u71 Z736 71),(R Z5142 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1819 36),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2948 57),Z6216,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4274,Z6911,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4624 u109 109),(R Z7213 u52 52),(R u65 Z70 65)⟩,⟨(R Z966 u87 87),Z5266,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u36 Z2049 36),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3413,Z6480,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z339 7),Z4950,Z7495,(R u7 Z339 7)⟩,⟨(R u88 Z1228 88),Z5371,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2401,(R (R (R Z5842 u63 63) u114 114) u127 127),Z2401,Z2401⟩,⟨Z3663,(R Z6710 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5058 u27 27),(R Z7821 u52 52),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z5465 u27 27) u109 109),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6046,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3876,Z6822,Z3876,Z3876⟩⟩,⟨⟨Z782,(R Z5165 u109 109),Z782,Z782⟩,⟨Z1877,(R Z5570 u93 93),Z1877,Z1877⟩,⟨Z2965,Z6280,Z2965,Z2965⟩,⟨(R (R Z4316 u27 27) u93 93),Z6939,(R (R Z4316 u27 27) u93 93),(R (R Z4316 u27 27) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4682 u114 114),Z7284,(R u76 Z184 76)⟩,⟨(R u88 Z1009 88),(R (R Z5297 u63 63) u127 127),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,Z6606,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),(R Z4972 u93 93),Z7557,(R u1 Z398 1)⟩,⟨(R u28 Z1300 28),(R Z5392 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3718,Z6743,Z3718,Z3718⟩⟩,⟨⟨(R Z646 u93 93),(R Z5084 u117 117),(R Z7848 u52 52),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5485 u27 27) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,(R Z6096 u52 52),Z2837,Z2837⟩,⟨(R (R Z4118 u63 63) u127 127),Z6865,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨Z811,(R (R Z5191 u63 63) u127 127),Z811,Z811⟩,⟨Z1928,Z5606,Z1928,Z1928⟩,⟨Z3071,Z6331,Z3071,Z3071⟩,⟨(R (R Z4392 u93 93) u109 109),Z7017,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4405 u93 93) u117 117),(R Z7034 u52 52),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z5198,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R Z5613 u117 117),Z1951,Z1951⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6342 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4698,(R Z7292 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R (R Z5306 u63 63) u127 127),Z1025,Z1025⟩,⟨Z2145,Z5780,Z2145,Z2145⟩,⟨Z3493,Z6620,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z427 65),Z4980,(R Z7562 u52 52),(R u65 Z427 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5401,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2489,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2489,Z2489⟩,⟨Z3738,Z6751,Z3738,Z3738⟩⟩,⟨⟨Z653,(R Z5089 u27 27),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z5492 u27 27),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6116,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4162,(R Z6872 u52 52),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4464,Z7077,(R u65 Z27 65)⟩,⟨Z885,(R Z5220 u27 27),Z885,Z885⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3322,(R Z6394 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z293,Z4914,Z7372,Z293⟩,⟨Z1076,(R Z5325 u27 27),Z1076,Z1076⟩,⟨Z2200,(R (R Z5798 u107 107) u117 117),Z2200,Z2200⟩,⟨Z3563,(R Z6648 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z480 76),(R Z5022 u107 107),Z7659,(R u76 Z480 76)⟩,⟨(R u28 Z1409 28),(R (R Z5421 u27 27) u93 93),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5978,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3786,Z6778,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z707 7),Z5116,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u114 114),(R (R Z5513 u93 93) u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2933 57),Z6176,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4242,Z6889,Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4594 u107 107),(R Z7170 u52 52),(R u1 Z43 1)⟩,⟨Z917,(R Z5241 u114 114),Z917,Z917⟩,⟨(R u71 Z2021 71),(R (R Z5719 u107 107) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3375,(R Z6444 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R Z4937 u27 27),Z7422,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5346 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z2254,Z2254⟩,⟨Z3619,Z6690,Z3619,Z3619⟩⟩,⟨⟨(R Z545 u107 107),(R Z5045 u114 114),Z7800,(R Z545 u107 107)⟩,⟨(R u62 Z1510 62),(R Z5441 u27 27),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2662,(R Z6022 u52 52),Z2662,Z2662⟩,⟨Z3858,Z6805,Z3858,Z3858⟩⟩,⟨⟨(R u71 Z746 71),(R Z5151 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1827 36),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2954 121),Z6234,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4288,Z6919,Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7265,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5277 u107 107) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2071,(R Z5754 u107 107),Z2071,Z2071⟩,⟨Z3427,Z6572,Z3427,Z3427⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4956 u27 27),Z7539,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R Z1233 u87 87) 88),Z5377,(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R Z2427 u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3677,Z6716,Z3677,Z3677⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5069 u117 117),(R Z7828 u52 52),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5471 u27 27),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2738,Z6068,Z2738,Z2738⟩,⟨(R Z3918 u93 93),Z6849,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩,⟨⟨(R u76 Z790 76),(R Z5174 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1894,(R (R Z5577 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6296,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4338 u27 27) u109 109),Z6947,(R (R Z4338 u27 27) u109 109),(R (R Z4338 u27 27) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4416 u93 93),Z7055,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5202 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1960,(R Z5618 u107 107),Z1960,Z1960⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6356,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4712 u117 117),Z7298,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1034,(R (R Z5312 u63 63) u127 127),Z1034,Z1034⟩,⟨(R Z2161 u46 46),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3503,Z6626,Z3503,Z3503⟩⟩,⟨⟨Z440,(R Z4985 u114 114),Z7605,Z440⟩,⟨Z1379,(R Z5406 u114 114),Z1379,Z1379⟩,⟨(R (R Z2504 u110 110) u128 128),Z5902,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3759,Z6760,Z3759,Z3759⟩⟩,⟨⟨(R Z675 u46 46),(R Z5095 u27 27),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1712,(R (R Z5497 u27 27) u114 114),Z1712,Z1712⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6140,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4176 u117 117),Z6877,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4542,(R Z7116 u52 52),(R u65 Z31 65)⟩,⟨Z892,(R (R Z5227 u93 93) u109 109),Z892,Z892⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,Z6416,Z3326,Z3326⟩⟩,⟨⟨Z297,(R (R Z4920 u63 63) u127 127),Z7379,Z297⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5330 u93 93),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2208,(R (R Z5804 u107 107) u114 114),Z2208,Z2208⟩,⟨Z3581,Z6660,Z3581,Z3581⟩⟩,⟨⟨Z484,(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7671 u52 52),Z484⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R (R (R Z5425 u27 27) u93 93) u114 114),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R Z2637 u52 52),Z5996,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3823,Z6786,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z716 7),(R Z5121 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R (R Z5517 u93 93) u117 117),Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6200,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4249 u63 63) u127 127),Z6895,(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4602 u107 107),Z7185,(R u65 Z63 65)⟩,⟨(R Z942 u27 27),Z5245,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2030,(R (R Z5728 u109 109) u117 117),Z2030,Z2030⟩,⟨Z3382,Z6464,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z329 71),Z4942,Z7474,(R u71 Z329 71)⟩,⟨(R u88 Z1221 88),Z5350,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R u76 Z2281 76),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3645,(R Z6696 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5050 u63 63) u127 127),Z7808,(R u76 Z577 76)⟩,⟨(R u62 Z1518 62),(R (R Z5456 u27 27) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2697,Z6029,Z2697,Z2697⟩,⟨Z3862,Z6812,Z3862,Z3862⟩⟩,⟨⟨Z754,(R (R Z5156 u63 63) u127 127),Z754,Z754⟩,⟨(R u36 Z1836 36),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2958 121),Z6248,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4304,Z6927,Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4656,Z7269,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z993 u24 24) u52 52),(R Z5285 u109 109),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R Z2079 u100 100),(R Z5759 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3443,Z6584,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z367 71),(R Z4961 u27 27),(R Z7544 u52 52),(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R (R Z5382 u107 107) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5855 u114 114),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3707,Z6724,Z3707,Z3707⟩⟩,⟨⟨Z609,Z5075,Z7834,Z609⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R (R Z5475 u27 27) u107 107) u114 114),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u126 Z2813 126),Z6076,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4092 u109 109),Z6857,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u76 Z797 76),(R Z5181 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1919 u109 109),(R Z5584 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3020 57),Z6304,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4350 u27 27),Z6955,(R Z4350 u27 27),(R Z4350 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4432,Z7065,(R u1 Z18 1)⟩,⟨Z859,(R (R Z5207 u63 63) u127 127),Z859,Z859⟩,⟨Z1969,(R Z5622 u107 107),Z1969,Z1969⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6372,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z268,Z4904,Z7307,Z268⟩,⟨Z1046,(R Z5317 u27 27),Z1046,Z1046⟩,⟨(R Z2183 u110 110),(R (R Z5789 u107 107) u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3517,Z6635,Z3517,Z3517⟩⟩,⟨⟨(R Z462 u12 12),Z5005,(R Z7616 u52 52),(R Z462 u12 12)⟩,⟨(R Z1388 u92 92),(R (R Z5411 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2512 57),Z5954,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z6765,Z3763,Z3763⟩⟩,⟨⟨Z683,(R (R (R Z5101 u27 27) u63 63) u127 127),Z683,Z683⟩,⟨(R u36 Z1726 36),(R (R (R Z5502 u27 27) u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u88 Z2908 88),Z6150,(R u88 Z2908 88),(R u88 Z2908 88)⟩,⟨(R (R Z4187 u63 63) u127 127),(R Z6881 u52 52),(R (R Z4187 u63 63) u127 127),(R (R Z4187 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z4564,(R Z7150 u52 52),Z35⟩,⟨Z904,(R Z5232 u93 93),Z904,Z904⟩,⟨(R u7 Z1997 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3341,Z6424,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z306 7),Z4926,Z7392,(R u7 Z306 7)⟩,⟨(R u88 Z1114 88),(R Z5337 u93 93),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2242,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2242,Z2242⟩,⟨Z3586,Z6672,Z3586,Z3586⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5034 u109 109),(R Z7685 u52 52),(R (R Z514 u12 12) u27 27)⟩,⟨Z1459,(R Z5432 u27 27),Z1459,Z1459⟩,⟨Z2647,Z6004,Z2647,Z2647⟩,⟨Z3828,Z6794,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z723 7),Z5138,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5536 u93 93) u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),Z6208,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4258 u93 93),(R Z6899 u52 52),(R Z4258 u93 93),(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4616 u107 107),(R Z7200 u52 52),(R u65 Z67 65)⟩,⟨Z952,(R Z5260 u109 109),Z952,Z952⟩,⟨Z2044,(R (R Z5737 u63 63) u127 127),Z2044,Z2044⟩,⟨Z3388,Z6474,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),(R Z4946 u114 114),(R Z7488 u52 52),(R u7 Z335 7)⟩,⟨(R u88 Z1225 88),(R Z5367 u114 114),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨Z2310,(R (R Z5839 u114 114) u117 117),Z2310,Z2310⟩,⟨Z3654,(R Z6704 u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5055 u63 63) u127 127),(R Z7813 u52 52),(R u76 Z585 76)⟩,⟨Z1555,(R Z5462 u27 27),Z1555,Z1555⟩,⟨(R (R Z2713 u100 100) u114 114),Z6036,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3873,(R Z6816 u52 52),Z3873,Z3873⟩⟩,⟨⟨(R Z779 u12 12),(R Z5162 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,(R (R Z5564 u93 93) u109 109),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6268,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4311 u63 63) u127 127),Z6934,(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4670 u63 63) u127 127),Z7274,(R u36 Z160 36)⟩,⟨(R u88 Z1003 88),(R Z5292 u114 114),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u57 Z2086 57),(R Z5768 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3456,Z6600,Z3456,Z3456⟩⟩,⟨⟨Z387,(R Z4966 u93 93),Z7551,Z387⟩,⟨Z1288,(R Z5387 u107 107),Z1288,Z1288⟩,⟨Z2461,(R (R (R Z5861 u63 63) u114 114) u127 127),Z2461,Z2461⟩,⟨Z3713,Z6730,Z3713,Z3713⟩⟩,⟨⟨Z621,(R Z5080 u109 109),(R Z7844 u52 52),Z621⟩,⟨(R u1 Z1663 1),(R (R (R Z5482 u27 27) u109 109) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,Z6086,Z2826,Z2826⟩,⟨Z4112,(R Z6861 u52 52),Z4112,Z4112⟩⟩,⟨⟨(R u76 Z802 76),(R Z5188 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5599 u107 107),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z6324,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4367 u27 27) u63 63) u127 127),Z6977,(R (R (R Z4367 u27 27) u63 63) u127 127),(R (R (R Z4367 u27 27) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4444,Z7070,(R u65 Z22 65)⟩,⟨Z877,(R Z5215 u27 27),Z877,Z877⟩,⟨(R Z1975 u110 110),(R Z5632 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩,⟨⟨Z288,Z4908,Z7328,Z288⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5321 u27 27) u114 114),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2188 u110 110),(R (R Z5794 u107 107) u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3524,Z6639,Z3524,Z3524⟩⟩,⟨⟨Z472,(R (R Z5011 u63 63) u127 127),(R Z7625 u52 52),Z472⟩,⟨(R Z1392 u92 92),(R (R Z5416 u63 63) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2570,Z5968,Z2570,Z2570⟩,⟨Z3780,Z6774,Z3780,Z3780⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5108 u93 93),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5506 u27 27),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u88 Z2917 88),(R Z6164 u52 52),(R u88 Z2917 88),(R u88 Z2917 88)⟩,⟨Z4214,Z6885,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4578,Z7164,(R u1 Z39 1)⟩,⟨(R Z913 u114 114),Z5237,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2013 71),Z5712,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3355,Z6434,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R Z4931 u114 114),Z7406,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5342,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2247 36),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3609,(R Z6682 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R Z519 u27 27),Z5040,Z7787,(R Z519 u27 27)⟩,⟨Z1471,(R Z5436 u27 27),Z1471,Z1471⟩,⟨Z2658,Z6012,Z2658,Z2658⟩,⟨Z3833,Z6801,Z3833,Z3833⟩⟩,⟨⟨(R u71 Z739 71),Z5146,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1820 36),(R (R Z5542 u93 93) u107 107),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2949 121),Z6224,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4276,Z6912,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4633 u109 109) u117 117),Z7219,(R u65 Z71 65)⟩,⟨Z967,(R (R Z5267 u63 63) u127 127),Z967,Z967⟩,⟨Z2054,Z5745,Z2054,Z2054⟩,⟨Z3415,Z6484,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4951 u63 63) u127 127),Z7496,(R u7 Z341 7)⟩,⟨(R u88 (R Z1229 u87 87) 88),(R (R Z5372 u63 63) u127 127),(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2402,(R Z5843 u117 117),Z2402,Z2402⟩,⟨Z3665,(R Z6712 u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z594 76),Z5060,Z7823,(R u76 Z594 76)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5466 u27 27),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2717 u100 100),Z6047,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3877,Z6824,Z3877,Z3877⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5168 u109 109) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1879,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6284,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4318 u27 27),Z6940,(R Z4318 u27 27),(R Z4318 u27 27)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4686 u114 114),(R Z7285 u52 52),(R Z190 u100 100)⟩,⟨Z1012,(R Z5298 u114 114),Z1012,Z1012⟩,⟨(R u121 Z2119 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,Z6610,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4973 u93 93) u114 114),Z7558,(R u1 Z405 1)⟩,⟨(R u28 Z1302 28),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5866,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,(R Z6746 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5085,(R Z7849 u52 52),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5486 u27 27) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2850 u63 63),Z6100,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4130 u27 27),Z6866,(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5192 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R (R Z5607 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u28 Z3081 28),Z6332,(R u28 Z3081 28),(R u28 Z3081 28)⟩,⟨(R Z4393 u93 93),Z7022,(R Z4393 u93 93),(R Z4393 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4408 u93 93) u117 117),(R Z7036 u52 52),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5199 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1953,Z5614,Z1953,Z1953⟩,⟨(R Z3121 u92 92),(R Z6344 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4700,Z7293,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,(R Z5308 u117 117),Z1027,Z1027⟩,⟨(R Z2157 u46 46),Z5781,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3498,(R Z6622 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z428 65),Z4981,(R Z7564 u52 52),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R (R Z5402 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2498,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2498,Z2498⟩,⟨Z3754,Z6756,Z3754,Z3754⟩⟩,⟨⟨Z654,(R Z5091 u27 27),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R (R Z5493 u27 27) u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6120,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4166 u114 114),Z6874,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4466 u63 63) u127 127),(R Z7080 u52 52),(R u65 Z28 65)⟩,⟨Z888,(R (R (R Z5221 u27 27) u63 63) u127 127),Z888,Z888⟩,⟨(R u7 Z1986 7),(R Z5638 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3323,(R Z6396 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z294,(R Z4915 u114 114),Z7374,Z294⟩,⟨Z1081,(R (R (R Z5326 u27 27) u63 63) u127 127),Z1081,Z1081⟩,⟨Z2202,(R Z5800 u107 107),Z2202,Z2202⟩,⟨Z3564,Z6650,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5023 u107 107) u114 114),Z7662,(R u76 Z481 76)⟩,⟨(R u28 Z1412 28),(R (R (R Z5422 u27 27) u93 93) u107 107),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2613,Z5980,Z2613,Z2613⟩,⟨Z3789,Z6779,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z710 7),Z5117,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5514 u93 93),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u57 Z2938 57),Z6180,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4244,Z6892,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4595 u107 107),(R Z7172 u52 52),(R u1 Z44 1)⟩,⟨(R Z938 u27 27),Z5242,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2022 71),(R Z5723 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3376,Z6448,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z324 71),(R Z4938 u93 93),Z7461,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5347,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2256 36),(R (R Z5828 u109 109) u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3620,Z6692,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z7801 u52 52),(R u76 Z573 76)⟩,⟨(R u62 Z1513 62),(R (R (R Z5442 u27 27) u63 63) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2663,(R Z6024 u52 52),Z2663,Z2663⟩,⟨Z3859,Z6806,Z3859,Z3859⟩⟩,⟨⟨(R u71 Z748 71),(R Z5153 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1829 36),(R (R Z5552 u93 93) u107 107),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2955 121),Z6236,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4290 u114 114),Z6920,(R Z4290 u114 114),(R Z4290 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7266,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z5279 u107 107) u114 114),Z973,Z973⟩,⟨Z2072,(R (R Z5755 u107 107) u114 114),Z2072,Z2072⟩,⟨Z3428,Z6574,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4957 u27 27) u107 107),Z7541,(R u71 Z364 71)⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5850,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3679,Z6717,Z3679,Z3679⟩⟩,⟨⟨Z599,Z5071,Z7829,Z599⟩,⟨Z1606,(R (R (R Z5472 u27 27) u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2741 u54 54),Z6070,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z4050,Z6851,Z4050,Z4050⟩⟩,⟨⟨(R u76 Z791 76),Z5176,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1895,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6298,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4340 u27 27) u109 109),Z6951,(R (R Z4340 u27 27) u109 109),(R (R Z4340 u27 27) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4418 u63 63) u93 93) u127 127),Z7056,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5203,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1962,(R (R Z5619 u107 107) u114 114),Z1962,Z1962⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6366,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4722,Z7299,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R (R Z5313 u27 27) u93 93),Z1038,Z1038⟩,⟨(R Z2162 u46 46),Z5786,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3505,Z6628,Z3505,Z3505⟩⟩,⟨⟨Z447,Z4986,Z7607,Z447⟩,⟨Z1381,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1381,Z1381⟩,⟨(R Z2505 u128 128),Z5906,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3760,Z6761,Z3760,Z3760⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z5096 u27 27) u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1720,(R (R (R (R Z5498 u27 27) u63 63) u114 114) u127 127),Z1720,Z1720⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6142,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨Z4178,Z6878,Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4552 u63 63) u127 127),Z7145,(R u65 Z32 65)⟩,⟨Z895,(R (R Z5229 u93 93) u114 114),Z895,Z895⟩,⟨(R u7 Z1993 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3331,Z6418,Z3331,Z3331⟩⟩,⟨⟨Z298,Z4921,Z7380,Z298⟩,⟨(R u88 Z1103 88),(R (R Z5331 u93 93) u107 107),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2210,(R (R Z5805 u107 107) u114 114),Z2210,Z2210⟩,⟨Z3582,Z6664,Z3582,Z3582⟩⟩,⟨⟨Z485,(R Z5029 u109 109),Z7679,Z485⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R Z5426 u27 27) u93 93),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2642,Z5998,Z2642,Z2642⟩,⟨Z3824,Z6788,Z3824,Z3824⟩⟩,⟨⟨(R u7 Z719 7),Z5122,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,(R Z5518 u93 93),Z1803,Z1803⟩,⟨(R u57 Z2942 57),Z6203,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4250 u63 63) u127 127),Z6896,(R (R Z4250 u63 63) u127 127),(R (R Z4250 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4610 u107 107),(R Z7186 u52 52),(R u65 Z64 65)⟩,⟨(R Z943 u27 27),(R (R Z5246 u63 63) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u36 Z2035 36),(R Z5730 u109 109),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3384,Z6466,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R Z4943 u107 107),Z7480,(R u71 Z331 71)⟩,⟨(R u88 Z1222 88),(R (R Z5351 u63 63) u127 127),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u76 Z2284 76),(R Z5835 u109 109),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3647,Z6698,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z579 76),(R Z5052 u117 117),Z7809,(R u76 Z579 76)⟩,⟨(R u62 Z1519 62),(R Z5457 u27 27),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2699,Z6030,Z2699,Z2699⟩,⟨Z3863,Z6813,Z3863,Z3863⟩⟩,⟨⟨Z758,(R Z5158 u107 107),Z758,Z758⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z5559 u93 93) u109 109),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2959 121),Z6260,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4308,Z6929,Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4662,(R Z7270 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z997 88),(R (R Z5288 u109 109) u117 117),(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R Z2081 u100 100),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3445,Z6588,Z3445,Z3445⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4962 u27 27) u117 117),Z7545,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u121 Z1271 121),(R Z5383 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3708,Z6726,Z3708,Z3708⟩⟩,⟨⟨Z615,Z5077,(R Z7835 u52 52),Z615⟩,⟨(R u88 Z1640 88),(R (R Z5478 u27 27) u107 107),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u126 Z2818 126),Z6080,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4104,Z6858,Z4104,Z4104⟩⟩,⟨⟨Z798,(R (R (R Z5182 u63 63) u114 114) u127 127),Z798,Z798⟩,⟨(R Z1920 u117 117),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3021 57),Z6316,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4356 u27 27) u117 117),(R Z6957 u52 52),(R (R Z4356 u27 27) u117 117),(R (R Z4356 u27 27) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4434 u107 107),(R Z7066 u52 52),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5208 u27 27) u93 93),Z864,Z864⟩,⟨(R Z1971 u110 110),(R Z5623 u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3197 126),Z6374,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z269,Z4905,Z7316,Z269⟩,⟨Z1047,(R (R Z5318 u27 27) u107 107),Z1047,Z1047⟩,⟨(R Z2185 u110 110),(R (R (R Z5790 u107 107) u109 109) u114 114),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3519,Z6636,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z467 76),Z5007,(R Z7621 u52 52),(R u76 Z467 76)⟩,⟨(R Z1389 u92 92),(R Z5413 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2518 57),Z5956,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,Z6766,Z3775,Z3775⟩⟩,⟨⟨Z689,(R Z5102 u93 93),Z689,Z689⟩,⟨Z1729,(R (R Z5503 u27 27) u117 117),Z1729,Z1729⟩,⟨Z2910,Z6152,Z2910,Z2910⟩,⟨(R (R Z4188 u63 63) u127 127),Z6882,(R (R Z4188 u63 63) u127 127),(R (R Z4188 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4566 u114 114),Z7154,(R u1 Z36 1)⟩,⟨Z907,(R Z5233 u93 93),Z907,Z907⟩,⟨(R u71 Z2007 71),Z5650,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3351,Z6428,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z309 7),Z4927,(R Z7393 u52 52),(R u7 Z309 7)⟩,⟨(R u88 Z1115 88),(R Z5338 u93 93),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2243,(R (R Z5812 u107 107) u117 117),Z2243,Z2243⟩,⟨Z3589,Z6674,Z3589,Z3589⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5035 u63 63) u109 109) u127 127),Z7686,(R Z515 u12 12)⟩,⟨Z1461,(R Z5433 u27 27),Z1461,Z1461⟩,⟨Z2648,Z6006,Z2648,Z2648⟩,⟨Z3829,Z6798,Z3829,Z3829⟩⟩,⟨⟨(R u7 Z725 7),(R Z5140 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5538 u93 93) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),Z6212,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4260 u93 93),Z6900,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4618 u63 63) u107 107) u127 127),Z7210,(R u65 Z68 65)⟩,⟨Z958,(R Z5262 u114 114),Z958,Z958⟩,⟨(R u36 Z2047 36),(R Z5738 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3390,Z6476,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),Z4947,Z7489,(R u7 Z336 7)⟩,⟨(R u88 Z1226 88),Z5368,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R Z2316 u46 46),(R Z5840 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3656,Z6708,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5056 u63 63) u127 127),(R Z7815 u52 52),(R u76 Z587 76)⟩,⟨(R Z1574 u27 27),(R (R (R Z5463 u27 27) u63 63) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2714 u114 114),Z6040,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3874,Z6817,Z3874,Z3874⟩⟩,⟨⟨(R Z780 u12 12),(R Z5163 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1873,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z6272,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4312 u63 63) u127 127),Z6937,(R (R Z4312 u63 63) u127 127),(R (R Z4312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4672 u63 63) u127 127),Z7278,(R Z162 u12 12)⟩,⟨Z1006,Z5293,Z1006,Z1006⟩,⟨(R u57 Z2089 57),(R Z5770 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3458,Z6602,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z389 1),(R Z4969 u93 93),Z7553,(R u1 Z389 1)⟩,⟨(R u28 Z1290 28),(R Z5388 u107 107),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2463,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2463,Z2463⟩,⟨Z3715,Z6740,Z3715,Z3715⟩⟩,⟨⟨Z623,Z5081,(R Z7846 u52 52),Z623⟩,⟨(R u1 Z1666 1),(R (R Z5483 u27 27) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2828,Z6092,Z2828,Z2828⟩,⟨Z4114,Z6863,Z4114,Z4114⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5189 u63 63) u117 117) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨(R u121 Z3059 121),Z6328,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4368 u27 27) u63 63) u127 127),Z7011,(R (R (R Z4368 u27 27) u63 63) u127 127),(R (R (R Z4368 u27 27) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4446 u114 114),Z7073,(R u65 Z23 65)⟩,⟨Z879,(R (R Z5216 u27 27) u114 114),Z879,Z879⟩,⟨(R Z1976 u110 110),Z5633,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3319,Z6384,Z3319,Z3319⟩⟩,⟨⟨Z290,Z4910,(R Z7341 u52 52),Z290⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5322 u27 27),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2194,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z2194,Z2194⟩,⟨Z3527,Z6640,Z3527,Z3527⟩⟩,⟨⟨(R u76 Z477 76),(R Z5012 u107 107),(R Z7628 u52 52),(R u76 Z477 76)⟩,⟨Z1393,(R (R Z5417 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2581 u52 52) u54 54),Z5972,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3782,Z6775,Z3782,Z3782⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5111 u93 93) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1760 u100 100),(R (R (R Z5507 u27 27) u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u88 Z2920 88),Z6168,(R u88 Z2920 88),(R u88 Z2920 88)⟩,⟨(R Z4221 u109 109),Z6886,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4582,(R Z7165 u52 52),(R u1 Z40 1)⟩,⟨(R Z914 u114 114),(R Z5238 u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u71 Z2016 71),Z5714,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3357,Z6436,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),Z4932,(R Z7409 u52 52),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5343 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2248,Z2248⟩,⟨Z3610,(R Z6683 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5041 u63 63) u127 127),(R Z7792 u52 52),(R u76 Z522 76)⟩,⟨(R u62 Z1504 62),(R (R Z5437 u27 27) u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2659,Z6014,Z2659,Z2659⟩,⟨Z3835,Z6802,Z3835,Z3835⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5147 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1822 36),(R (R Z5547 u93 93) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2950 121),(R Z6226 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4278 u107 107),(R Z6915 u52 52),(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4636 u109 109) u117 117),Z7222,Z87⟩,⟨(R Z968 u87 87),(R Z5268 u107 107),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2058,Z5750,Z2058,Z2058⟩,⟨Z3422,(R Z6486 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4952 u27 27) u93 93),Z7498,(R u7 Z343 7)⟩,⟨(R u88 (R Z1230 u87 87) 88),(R Z5373 u107 107),(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨Z2408,Z5845,Z2408,Z2408⟩,⟨Z3666,Z6713,Z3666,Z3666⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5064 u107 107),Z7824,(R (R u76 Z595 76) u92 92)⟩,⟨Z1585,(R (R Z5467 u27 27) u114 114),Z1585,Z1585⟩,⟨(R (R Z2718 u100 100) u114 114),Z6048,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3878,Z6825,Z3878,Z3878⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5171 u63 63) u109 109) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1885,(R (R Z5574 u93 93) u114 114),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6288 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4328 u27 27),Z6941,(R Z4328 u27 27),(R Z4328 u27 27)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4690 u63 63) u114 114) u127 127),Z7286,Z194⟩,⟨(R u88 Z1015 88),(R Z5301 u114 114),(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5776 u114 114),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3472,Z6612,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4975 u93 93) u117 117),(R Z7559 u52 52),(R u65 Z415 65)⟩,⟨Z1313,(R Z5397 u114 114),Z1313,Z1313⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5867 u63 63) u127 127),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3722,Z6748,Z3722,Z3722⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5086,(R Z7851 u52 52),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5487 u27 27) u63 63) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2857,Z6104,Z2857,Z2857⟩,⟨Z4150,(R Z6867 u52 52),Z4150,Z4150⟩⟩,⟨⟨(R u1 Z817 1),(R Z5193 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R Z5608 u107 107),Z1937,Z1937⟩,⟨(R (R Z3092 u52 52) u64 64),Z6334,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4394 u93 93),Z7028,(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37382 ok37382)
