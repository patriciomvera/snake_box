import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36900 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 118758261948448) (lf 90117)) (node (lf 11476967587) (lf 9371972893730832941080) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1035930175722291258) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144045712428351662) (lf 936856483759947784) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 684626317392527492) (lf 10470121548) (lf 828759099599880230) (lf 684626317392527492)) (node (lf 130303739125901) (lf 126454307012694) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470487) (lf 125351037141068) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360920) (lf 8560036924712169029644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 5637586955) (lf 1044949474571255856) (lf 1204243)) (node (lf 65424633159703) (lf 14630469708) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025212113) (lf 738675009538785306) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195149) (lf 7453223277486374420500) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 123151745466379) (lf 118761216098378) (lf 1269787)) (node (lf 175926222913568) (lf 8486484153190006341676) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805189808295) (lf 122060287205470) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 972874286601994262) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3252619) (lf 13960151072) (lf 1138823)) (node (lf 125355869642914) (lf 94568469413932) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698537163) (lf 9371972912422530613306) (lf 14698537163) (lf 14698537163)) (node (lf 1007667) (lf 1044953869933412360) (lf 1007667) (lf 1007667))) (node (node (lf 9887797105876965343236) (lf 1138742) (lf 8191246172719034187814) (lf 9887797105876965343236)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 104576584825607806998102042) (lf 1144039658134208588) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1941693) (lf 882806691430170636) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 981886979388424203) (lf 1044943977549987910) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 15435874390) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876195) (lf 792724802137096230) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 1044936278552674324) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539944263818) (lf 1117015860944044039) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 105558753935414) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 936830095480487944) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457347) (lf 8560172038198548529174) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 999910174259494944) (lf 1409392645)) (node (lf 1035923583015338118) (lf 864793393506025530) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 9372062987713613070400) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 972858892767887372) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 15301927012) (lf 1044936280029069354) (lf 647199)) (node (lf 12819226791) (lf 17046683702) (lf 12819226791) (lf 12819226791)) (node (lf 123160135155868) (lf 1144050653250650196) (lf 123160135155868) (lf 123160135155868)) (node (lf 1153061708850118878) (lf 8191246158425383026700) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 47832447049751) (lf 1035933476472012864) (lf 8560172060188781084734) (lf 47832447049751)) (node (lf 12953559197) (lf 139653412798566) (lf 12953559197) (lf 12953559197)) (node (lf 128108474425541) (lf 101166881923120) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162407) (lf 118761215655956) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1144000077460652056) (lf 1302559) (lf 1302559)) (node (lf 42336097181763) (lf 136347495530550) (lf 42336097181763) (lf 42336097181763)) (node (lf 15235375275) (lf 909801896485847048) (lf 15235375275) (lf 15235375275)) (node (lf 3440973) (lf 7453223280784909303834) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 83571943997464) (lf 855785095276511268) (lf 1105927)) (node (lf 26941055131685) (lf 119857237147720) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 126450683002952) (lf 123159329751184) (lf 123159329751184)) (node (lf 139654621749478) (lf 8191048000041778364428) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1695919) (lf 94563637493771) (lf 118759605272624) (lf 1695919)) (node (lf 105564995944592) (lf 123158187999296) (lf 105564995944592) (lf 105564995944592)) (node (lf 140202833862863) (lf 9372063005305799114848) (lf 140202833862863) (lf 140202833862863)) (node (lf 3252619) (lf 7453160227091591118868) (lf 3252619) (lf 3252619))) (node (node (lf 1261021641035644936) (lf 123154631229516) (lf 1071971073677705284) (lf 1261021641035644936)) (node (lf 106115691405471) (lf 94563100852268) (lf 106115691405471) (lf 106115691405471)) (node (lf 56631493189671) (lf 130854232744046) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178801) (lf 114359275880470) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 8043555118842196099096) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1035953265466703926) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7453277314084833198088) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 909828290133966874) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3162479) (lf 891806189405683744) (lf 155659)) (node (lf 12013854883) (lf 12483526714) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 981886979388571706) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726385) (lf 7453376393276635529224) (lf 7315726385) (lf 7315726385))) (node (node (lf 83572548509830) (lf 10470121558) (lf 891813892429758502) (lf 83572548509830)) (node (lf 103915728511117) (lf 1117015863360159840) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104419007622332438) (lf 119852807929932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040507) (lf 7305676342096147333132) (lf 1040507) (lf 1040507))) (node (node (lf 5570207763) (lf 119852807667723) (lf 114361961480254) (lf 5570207763)) (node (lf 136902151184537) (lf 16643981388) (lf 136902151184537) (lf 136902151184537)) (node (lf 141302345441489) (lf 909811795379175450) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162383) (lf 7453232284685629177876) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033136959498) (lf 126452897726550) (lf 130856380924014) (lf 10404368998033136959498)) (node (lf 141300197744825) (lf 102259413696566) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076843046387410583718) (lf 7453115184498247565320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 882806692101259286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3449251) (lf 130854232637472) (lf 1204363)) (node (lf 1368103) (lf 94568469676076) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1144019866924679232) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651140118577370775602) (lf 5682263784414951669772) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 95118293082253) (lf 12886040640) (lf 8781559997477323096102) (lf 95118293082253)) (node (lf 4228243499) (lf 139649520484396) (lf 4228243499) (lf 4228243499)) (node (lf 122610245066955) (lf 125351037157460) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826438225983) (lf 999900281742016524) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704425477) (lf 1116994970222805003) (lf 999910180299456586) (lf 5704425477)) (node (lf 105015911276715) (lf 125358956118106) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 909818392448942118) (lf 15504007363) (lf 15504007363)) (node (lf 3244315) (lf 936856484565254164) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 1117018061242564708) (lf 103914386186389) (lf 103914386186389)) (node (lf 6644359235) (lf 1035933474257109046) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093924) (lf 6493929528659879837704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227975) (lf 936859783234404374) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 122060286967840) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1116994972639232058) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 125351037075528) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 15436177510) (lf 8191210146121038413866) (lf 1187975)) (node (lf 35737416622125) (lf 12482936890) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701915) (lf 1026943867054456918) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148553160883421374) (lf 972888579582279692) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 84023517546408279781031942) (lf 123151745351691) (lf 936859785918758974) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 94563637575724) (lf 35738356244535) (lf 35738356244535)) (node (lf 130307766132901) (lf 114361021456432) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309863) (lf 1044953870738718740) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 10201137176) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 125351037141046) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757540335786) (lf 7453223270889304653832) (lf 129757540335786) (lf 129757540335786)) (node (lf 3391829) (lf 7453232287984164061210) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 981868287690473483) (lf 7453340379872779288612) (lf 581639)) (node (lf 59926403964965) (lf 136349911810120) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 1026940568519524424) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 891789696731185164) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731789) (lf 94567328825388) (lf 936853187909369904) (lf 2214731789)) (node (lf 417827) (lf 139650862661696) (lf 417827) (lf 417827)) (node (lf 1144037465621479630) (lf 1103463281961631756) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3449251) (lf 7453178241490100633620) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 136347495530507) (lf 8560289157077627813956) (lf 101715094462601)) (node (lf 140200551866543) (lf 94563637755948) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 1071961173174108222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 972867689532129302) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293657) (lf 1026904284635512856) (lf 53330676293657) (lf 53330676293657)) (node (lf 47834058006599) (lf 864793387868880954) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735119) (lf 855785093397463048) (lf 8523735119) (lf 8523735119)) (node (lf 3277151) (lf 972885281986871322) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 891809487940616224) (lf 548883)) (node (lf 8338730055520019054755) (lf 1278036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857281687620) (lf 1026922976333430842) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 202317522337840) (lf 936859782294880264) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 352267) (lf 136349911965816) (lf 999900283486847014) (lf 352267)) (node (lf 6936768500368374268044) (lf 11543167020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16644776088) (lf 1026940568519524428) (lf 16644776088) (lf 16644776088)) (node (lf 25502367852) (lf 8560054939110678544396) (lf 25502367852) (lf 25502367852))) (node (node (lf 10403094675) (lf 125353654517814) (lf 891820490707484740) (lf 10403094675)) (node (lf 16644513944) (lf 15033172052) (lf 16644513944) (lf 16644513944)) (node (lf 1153045214564942032) (lf 134703730999328) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293455) (lf 936845489448812564) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 1008926169741606919) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305118384) (lf 981886979388424246) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274597) (lf 5534689829625983565832) (lf 7047274597) (lf 7047274597)) (node (lf 3350935) (lf 118759605059606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3187075) (lf 118760409694240) (lf 1597587)) (node (lf 10847144907794593103878) (lf 105563585773622) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495254455082893324) (lf 1116998268757901376) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007219) (lf 6272559594774731063308) (lf 2007219) (lf 2007219))) (node (node (lf 774698310208405636) (lf 1106004) (lf 8560289140584953397286) (lf 774698310208405636)) (node (lf 7449600047) (lf 622646) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867210) (lf 1026940568519524436) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093884496544365527102) (lf 936853185493450764) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 702645114753925252) (lf 105558217064459) (lf 127557308973160) (lf 702645114753925252)) (node (lf 855787295844221082) (lf 125359358771296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876069) (lf 792727001160351786) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 972886381095862292) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 774704908015599640) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 5771952182) (lf 14161584323) (lf 14161584323)) (node (lf 16644907236) (lf 972859992011096072) (lf 16644907236) (lf 16644907236)) (node (lf 3408201) (lf 8781559988681230073878) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 9060319243) (lf 7453250307880231714852) (lf 11074084997)) (node (lf 11745468587) (lf 105563585953856) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 119852807913544) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 8781325796003048243212) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302667) (lf 17046683659) (lf 972886382572257322) (lf 1302667)) (node (lf 4362477585) (lf 126456320278586) (lf 4362477585) (lf 4362477585)) (node (lf 69825364451415) (lf 1144040757645852758) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249018081) (lf 118761215590412) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871620378758) (lf 139647037456456) (lf 936857587298123844) (lf 86871620378758)) (node (lf 69823350956087) (lf 1116987273641377836) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074085041039229092) (lf 108864000188486) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244331) (lf 7010456384819777716246) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 119852807929910) (lf 55531042086981) (lf 55531042086981)) (node (lf 893005) (lf 828753600028393480) (lf 893005) (lf 893005)) (node (lf 3539285) (lf 7453250302382673575962) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1630343) (lf 1277963) (lf 8560172045895129923620) (lf 1630343)) (node (lf 11068532859376786292772) (lf 125354795368524) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1026943867054456904) (lf 14698569923) (lf 14698569923)) (node (lf 141303956299961) (lf 7453223273088327909388) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288604689) (lf 1008900883859898412) (lf 972885283463266352) (lf 3288604689)) (node (lf 102266595197074) (lf 14630469704) (lf 102266595197074) (lf 102266595197074)) (node (lf 1144037465621381278) (lf 738672810515529750) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3383707) (lf 891794094777696276) (lf 3383707) (lf 3383707))) (node (node (lf 119307280490633) (lf 9328836692) (lf 8560199086184591867974) (lf 119307280490633)) (node (lf 1144019871287689374) (lf 1035922479140929580) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 131407277777095) (lf 114362497851462) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473717) (lf 972868789043773462) (lf 3473717) (lf 3473717))) (node (node (lf 87046201075363972919787536) (lf 1026904284635660312) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151012419) (lf 8412580091001303466042) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503584176538181550126) (lf 118759604944904) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408225) (lf 936859783502839834) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 104465953177632) (lf 1138821)) (node (lf 10773348923200854310916) (lf 15302099044) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1144016568389910586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 118761215557640) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 11543085067) (lf 936856485773213734) (lf 1400971)) (node (lf 8707709974640019669132) (lf 11543347244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765696389844703002698) (lf 1026943867054456908) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007277) (lf 936845488911941644) (lf 2007277) (lf 2007277))) (node (node (lf 12013723795) (lf 102259413696523) (lf 909835988728627270) (lf 12013723795)) (node (lf 34638576050203) (lf 17046683732) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 855774097408770084) (lf 6913040483) (lf 6913040483)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 120409073901723) (lf 1144034160575987723) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027620231119024) (lf 1116994970222805046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274569) (lf 828743704423596040) (lf 7047274569) (lf 7047274569)) (node (lf 3473729) (lf 7453340372176197894166) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3416479) (lf 118760543928352) (lf 872488965)) (node (lf 95668720124038) (lf 125354795368502) (lf 95668720124038) (lf 95668720124038)) (node (lf 5302214727) (lf 9150593972437638709312) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 1138774) (lf 972874287944171562) (lf 647185)) (node (lf 16040468655) (lf 15033172022) (lf 16040468655) (lf 16040468655)) (node (lf 999919527894007962) (lf 1035953265466703956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310388959) (lf 972885281047347212) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85772108734596) (lf 981890277923356683) (lf 1071984267011932264) (lf 85772108734596)) (node (lf 12953559227) (lf 126459138850916) (lf 12953559227) (lf 12953559227)) (node (lf 13134568226422340206660) (lf 909820591472197674) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178789) (lf 972888580119150612) (lf 3178789) (lf 3178789))) (node (node (lf 990895282651873428) (lf 85772108202008) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235342531) (lf 5771984950) (lf 15235342531) (lf 15235342531)) (node (lf 15906463915) (lf 747672307484590088) (lf 15906463915) (lf 15906463915)) (node (lf 3195211) (lf 765696601867157530) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 7010555471708161441828) (lf 13221601413)) (node (lf 11745452195) (lf 1144019868938387520) (lf 11745452195) (lf 11745452195)) (node (lf 15034097870) (lf 139646433132616) (lf 15034097870) (lf 15034097870)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 837764092583575563) (lf 999917875941326890) (lf 1433735)) (node (lf 864788446912544912) (lf 12885524544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 105785658223678075989245982) (lf 9150593986731289870426) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162371) (lf 8781695091172493295628) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 5771984907) (lf 8560199085085080240196) (lf 13745439023113)) (node (lf 96114251527134608856825886) (lf 8412553061706957799468) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 14497022075) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 855766396733489174) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 136349643374616) (lf 12819095707) (lf 12819095707)) (node (lf 125357547602052) (lf 139646433148982) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315497005) (lf 7453250292487068925960) (lf 7315497005) (lf 7315497005)) (node (lf 3490135) (lf 7453277323980437848090) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 102265050841099) (lf 972888581192892452) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 126454307012692) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647172) (lf 1144039658134208584) (lf 186922681647172) (lf 186922681647172)) (node (lf 141303956185305) (lf 828753600296828940) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11879456905) (lf 102258474139659) (lf 936859784979234864) (lf 11879456905)) (node (lf 169328146415636) (lf 16643981384) (lf 169328146415636) (lf 169328146415636)) (node (lf 193520556818464) (lf 101165137092630) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260681) (lf 1044916484389994516) (lf 3260681) (lf 3260681))) (node (node (lf 972861642219094152) (lf 136348770959444) (lf 1044953874094161990) (lf 972861642219094152)) (node (lf 1581121) (lf 1026915279752052780) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 1103509465611436106) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408183) (lf 8191120063133374562326) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 1035911484024733720) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 102260219117626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718415) (lf 7453340364479616499720) (lf 17114718415) (lf 17114718415)) (node (lf 3375461) (lf 1044949473094860826) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 101166210138144) (lf 155653)) (node (lf 12013838499) (lf 9371981900930087698456) (lf 12013838499) (lf 12013838499)) (node (lf 126457193447558) (lf 1116994970222919738) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449976937) (lf 972885280778911752) (lf 7449976937) (lf 7449976937))) (node (node (lf 684626317392527492) (lf 10469670923) (lf 7453277330577507614758) (lf 684626317392527492)) (node (lf 103915728511141) (lf 1026940572277702746) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 126450682986572) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360888) (lf 8781397853597086302220) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675923) (lf 9060401206) (lf 999917876343980080) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 15033172044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179345) (lf 765696607303057434) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 936838892378947604) (lf 3244301) (lf 3244301))) (node (node (lf 32437673615379) (lf 125353386082390) (lf 999917878088810570) (lf 32437673615379)) (node (lf 106115691421881) (lf 9150593961442522431532) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266394310) (lf 1103509466953613406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 8191147084731138834454) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3375481) (lf 14497021984) (lf 1204359)) (node (lf 125355399856260) (lf 94568469561388) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 9371981919621785370682) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 1071975467697684488) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 12482723851) (lf 936859784308146214) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 125355869110316) (lf 4228259887) (lf 4228259887)) (node (lf 122610379350219) (lf 1144050653250650188) (lf 122610379350219) (lf 122610379350219)) (node (lf 1810621) (lf 891813890684928012) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 1026922976333217799) (lf 1071965575314260038) (lf 1220629)) (node (lf 11585104749883086422042) (lf 16643981398) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 134702523793446) (lf 15369789635) (lf 15369789635)) (node (lf 3408153) (lf 7453340371076686266388) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 1117015860944044043) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6644342851) (lf 105558888153142) (lf 6644342851) (lf 6644342851)) (node (lf 8121032777) (lf 972858892499451912) (lf 8121032777) (lf 8121032777)) (node (lf 3178821) (lf 936857584211116054) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 1071967769371164704) (lf 2483134469)) (node (lf 1400875) (lf 102265050955834) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 5637767240) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 8191020978444014092300) (lf 2007269) (lf 2007269))) (node (node (lf 647215) (lf 15301959780) (lf 7453340383171314171946) (lf 647215)) (node (lf 16040452263) (lf 105565599039546) (lf 16040452263) (lf 16040452263)) (node (lf 1826911) (lf 1026940568519524438) (lf 1826911) (lf 1826911)) (node (lf 1153061708850118846) (lf 8560181039900245147660) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84022336846697872777953286) (lf 1144019866924613643) (lf 7453376422963449479230) (lf 84022336846697872777953286)) (node (lf 12684992669) (lf 139654620758136) (lf 12684992669) (lf 12684992669)) (node (lf 128108474425509) (lf 855780694478536752) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211559) (lf 999913476418420756) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 94568200896536) (lf 2214846491) (lf 2214846491)) (node (lf 46734143692867) (lf 139646433067062) (lf 46734143692867) (lf 46734143692867)) (node (lf 130857723248842) (lf 114358336356360) (lf 130857723248842) (lf 130857723248842)) (node (lf 3457357) (lf 6272640667264605274138) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 83567984181259) (lf 882806693040783396) (lf 73735)) (node (lf 26941055131661) (lf 123155772080200) (lf 26941055131661) (lf 26941055131661)) (node (lf 15034097808) (lf 136347495612488) (lf 15034097808) (lf 15034097808)) (node (lf 2039929) (lf 8559982881516640485388) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 94567328809004) (lf 999900284157935664) (lf 7600842271574581133446)) (node (lf 1466419) (lf 125357211287616) (lf 1466419) (lf 1466419)) (node (lf 140202833862815) (lf 1103463281693196296) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260675) (lf 936831195797438484) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 125351037075463) (lf 999917877686157380) (lf 84122774184073)) (node (lf 140200686117051) (lf 94563637723180) (lf 140200686117051) (lf 140200686117051)) (node (lf 65428391780423) (lf 909831586588475454) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211569) (lf 118757322391574) (lf 3211569) (lf 3211569))) (node (node (lf 999903581552459926) (lf 8412490000317058220056) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 43435608825923) (lf 1144039658134208566) (lf 43435608825923) (lf 43435608825923)) (node (lf 8523735143) (lf 936845488643506184) (lf 8523735143) (lf 8523735143)) (node (lf 3490139) (lf 114361558581274) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 909820588183601184) (lf 286731)) (node (lf 15235080355) (lf 12886179904) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1026922976333365306) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522370664) (lf 936857583271591944) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1138699) (lf 123155772080139) (lf 909828290939273254) (lf 1138699)) (node (lf 130304007577741) (lf 1035953269090599012) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930329) (lf 125351037157452) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007707) (lf 7453250294686092181516) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 123154362794038) (lf 118760007991358) (lf 1812127763)) (node (lf 12886417560) (lf 17046683724) (lf 12886417560) (lf 12886417560)) (node (lf 9445746397716005191888) (lf 1103509462390210586) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211535) (lf 6494019607249497178132) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426501148682) (lf 136348502523990) (lf 1071984268622545000) (lf 10404369013426501148682)) (node (lf 141300197744817) (lf 102259682132022) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 936825697433911304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211583) (lf 891813891356016662) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335435) (lf 3473785) (lf 909831583300042784) (lf 1335435)) (node (lf 56628540137507) (lf 1026915283510263852) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928551710733) (lf 1026926274868248640) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023669) (lf 666609712812425228) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 1105992) (lf 118761215803430) (lf 95118293049477)) (node (lf 7449468971) (lf 12482723894) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066907) (lf 126450683002964) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902529118) (lf 1044936278015803404) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981044251920580612) (lf 1144016568389681163) (lf 1071967774337515594) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 126458467762266) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007331) (lf 114360350367782) (lf 15504007331) (lf 15504007331)) (node (lf 3277083) (lf 972885281584218132) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230805) (lf 1144039658134208523) (lf 121506572230805) (lf 121506572230805)) (node (lf 97322144410151951708749891) (lf 1116998268757737526) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15638249700) (lf 828744803935240200) (lf 15638249700) (lf 15638249700)) (node (lf 3260743) (lf 972888580253368342) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 828753601907441700) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 1144016570403504186) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040730831) (lf 126450682921032) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 7010438364923710062604) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 16644104312) (lf 972885283060613162) (lf 1302673)) (node (lf 4362477615) (lf 119859250413626) (lf 4362477615) (lf 4362477615)) (node (lf 53332690001999) (lf 1035951066443415638) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249067257) (lf 8191264172823892541452) (lf 17249067257) (lf 17249067257))) (node (node (lf 711652314142883974) (lf 123154631229512) (lf 972888582937722942) (lf 711652314142883974)) (node (lf 35738356244527) (lf 94563771793452) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474179749) (lf 118759067967536) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 8560289130689348747284) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 10201169944) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 126450682986550) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857051963562) (lf 936838891573641224) (lf 130857051963562) (lf 130857051963562)) (node (lf 3424597) (lf 6494019610548032061466) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122439) (lf 1008889885857349643) (lf 936853187104063524) (lf 1122439)) (node (lf 59926403964941) (lf 10469670988) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933443) (lf 1035947767908483144) (lf 5704933443) (lf 5704933443)) (node (lf 25233924200) (lf 909804095509102604) (lf 25233924200) (lf 25233924200))) (node (node (lf 3288473613) (lf 981879282806915083) (lf 8560145030894435418160) (lf 3288473613)) (node (lf 3959873587) (lf 622664) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926708908190) (lf 909804098797781004) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3482023) (lf 792714901499150356) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 136348770959436) (lf 8781695121958818873412) (lf 119307280507017)) (node (lf 140200551866527) (lf 94563771973676) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108608643271) (lf 134704134651972) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375413) (lf 6494001593950499291158) (lf 3375413) (lf 3375413))) (node (node (lf 10625612834976808763408) (lf 1143997876691976216) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630151028807) (lf 864793388137316410) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735087) (lf 882806691161735176) (lf 8523735087) (lf 8523735087)) (node (lf 3318163) (lf 8560172040397571784730) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 909823886718533664) (lf 548899)) (node (lf 1351717) (lf 1278038) (lf 1351717) (lf 1351717)) (node (lf 1477237857281671176) (lf 1144016568389894202) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 202317388120112) (lf 972888579313844232) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 614411) (lf 139648446742539) (lf 1044936279760633894) (lf 614411)) (node (lf 8707709976289488486564) (lf 102266124582956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354476007576) (lf 1035947767908483148) (lf 136354476007576) (lf 136354476007576)) (node (lf 2105581) (lf 8781415867995595816972) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 126452897726518) (lf 114362364133444) (lf 12013707411)) (node (lf 136352328261784) (lf 15301640276) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564909264) (lf 111058929401888) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326223) (lf 855785094202769428) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 1008926169741606923) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 1008908577555300406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 666607513789169672) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 999900282413105174) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3219847) (lf 1044942872669356064) (lf 1597603)) (node (lf 10847144912192639614982) (lf 10469605430) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124496039062568972) (lf 1144019866924777536) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 688139) (lf 8781650069469870669862) (lf 139275)) (node (lf 11879702699) (lf 688182) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253867162) (lf 1035947767908483156) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141304358887647) (lf 8191210129628363997196) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 85772108734610) (lf 105558753935371) (lf 130855843856494) (lf 85772108734610)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 59930162520101) (lf 101166479269930) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211553) (lf 8191246162823429537812) (lf 3211553) (lf 3211553))) (node (node (lf 121506572181645) (lf 85772107956248) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 125351037042742) (lf 15235326147) (lf 15235326147)) (node (lf 16040960227) (lf 8559964864919107715080) (lf 16040960227) (lf 16040960227)) (node (lf 3424585) (lf 118761215672342) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 9060401163) (lf 972870989006585892) (lf 13221568645)) (node (lf 102815948431523) (lf 1026926278626541632) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 125351037141064) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 6272586616372495335436) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433739) (lf 17046790270) (lf 936859784576581674) (lf 1433739)) (node (lf 11215908654132681342992) (lf 136351925076026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451407) (lf 1144050653250650198) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249018049) (lf 999913475881549836) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 5637767179) (lf 972886384317087812) (lf 86871553228934)) (node (lf 69823216705591) (lf 837764093791649836) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 134703731900490) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260715) (lf 7453178242589612261398) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 123151745466422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892973) (lf 7453232278088559411208) (lf 892973) (lf 892973)) (node (lf 3359063) (lf 936842191316533274) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 1278091) (lf 936857585150640164) (lf 1122313)) (node (lf 11068532859376786292748) (lf 126454307012684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1144037459110920264) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456473) (lf 972867688861040652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 7453376415266868084784) (lf 9731940489)) (node (lf 3422855189) (lf 15033172040) (lf 3422855189) (lf 3422855189)) (node (lf 1144036915530023070) (lf 747680009770287126) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178761) (lf 909808493555613716) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 119852807913483) (lf 118761216065606) (lf 119309428007061)) (node (lf 9371810785588751483038) (lf 1116987273641558060) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407277777063) (lf 118760544362566) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506485) (lf 6494019608349008805910) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 1143997876692123672) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 8486367067296275890234) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114718439) (lf 999900281473581064) (lf 17114718439) (lf 17114718439)) (node (lf 3440993) (lf 972888580521803802) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 107764488110112) (lf 1204357)) (node (lf 125905692565667) (lf 15436316774) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175202411205714526218) (lf 8412697184591615311930) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 1044949471886901256) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 11543863340) (lf 972885282792177702) (lf 1663115)) (node (lf 8707709976289488437388) (lf 11543412780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765696389844703002650) (lf 1117015860944044108) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007261) (lf 972874285930905612) (lf 2007261) (lf 2007261))) (node (node (lf 14161207443) (lf 102259682131979) (lf 114362498351174) (lf 14161207443)) (node (lf 32439015923739) (lf 14630469718) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024067) (lf 909817292937314340) (lf 6913024067) (lf 6913024067)) (node (lf 3211543) (lf 114361558532116) (lf 3211543) (lf 3211543))) (node (node (lf 120409073868947) (lf 1144034161448697946) (lf 120409073868947) (lf 120409073868947)) (node (lf 1153027620096901296) (lf 1144016568389681206) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755017) (lf 7231790284410349322248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506497) (lf 7305793441184017317910) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1044943972181000224) (lf 1409359877)) (node (lf 1035923583015338118) (lf 126454307012662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 8486529200181396406336) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 90119) (lf 14630469643) (lf 8560081977201117233194) (lf 90119)) (node (lf 11745452199) (lf 15301640246) (lf 11745452199) (lf 11745452199)) (node (lf 15101305051) (lf 1117018059967332436) (lf 15101305051) (lf 15101305051)) (node (lf 140204310388927) (lf 7453376395475658784780) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237015) (lf 1008911876090232843) (lf 7453367415764194721854) (lf 1237015)) (node (lf 12685107373) (lf 136354743648356) (lf 12685107373) (lf 12685107373)) (node (lf 13134568226422340206628) (lf 114360618803242) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3195173) (lf 8191264177221939052564) (lf 3195173) (lf 3195173))) (node (node (lf 990895282651873420) (lf 85772108218392) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161633475) (lf 119852807847990) (lf 14161633475) (lf 14161633475)) (node (lf 16040878283) (lf 792708304429383688) (lf 16040878283) (lf 16040878283)) (node (lf 3342667) (lf 855768595756744730) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 774702701744422923) (lf 7453277329477995986980) (lf 11074183301)) (node (lf 12550758563) (lf 10469605448) (lf 12550758563) (lf 12550758563)) (node (lf 123159329751184) (lf 119852807929928) (lf 123159329751184) (lf 123159329751184)) (node (lf 17114800375) (lf 7453178237092054122508) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 864785690750451723) (lf 891813893100847152) (lf 1695879)) (node (lf 105564995961004) (lf 12885590080) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025195727) (lf 9371972930014716657754) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 6493929535256949604372) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 119852807847947) (lf 118761216049220) (lf 18143619768329)) (node (lf 96114251527134608588390430) (lf 8043645201829859950636) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616135) (lf 122058139721822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457325) (lf 882787994900365334) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 139648178307096) (lf 14966579355) (lf 14966579355)) (node (lf 125357547602052) (lf 1008926169741606966) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941733) (lf 936842190108573704) (lf 1941733) (lf 1941733)) (node (lf 3359067) (lf 936845489851465754) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143286557491204) (lf 10469572619) (lf 1044949473765949476) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 136349911810132) (lf 130304007577771) (lf 130304007577771)) (node (lf 186922681647124) (lf 1117019159478976584) (lf 186922681647124) (lf 186922681647124)) (node (lf 141303956185273) (lf 7305658327697637818380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14026940553) (lf 105557411676171) (lf 972888581998198832) (lf 14026940553)) (node (lf 20669825044) (lf 17046683720) (lf 20669825044) (lf 20669825044)) (node (lf 193520556818464) (lf 114359276625942) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667668) (lf 119852807929867) (lf 1071975471858434118) (lf 972878684850667668)) (node (lf 35738356162593) (lf 1116987273641639980) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 1044946172479602762) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424567) (lf 7305703369191469744150) (lf 3424567) (lf 3424567))) (node (node (lf 3422871587) (lf 1143997876692238360) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 102260353335354) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718383) (lf 936853185225015304) (lf 17114718383) (lf 17114718383)) (node (lf 3391845) (lf 1071971070859132954) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 891803990382395424) (lf 286725)) (node (lf 15235063971) (lf 11544002604) (lf 15235063971) (lf 15235063971)) (node (lf 126457663250566) (lf 1144016568389795898) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449976881) (lf 8191237149027105013768) (lf 7449976881) (lf 7449976881))) (node (node (lf 79174032212100) (lf 10470121556) (lf 855785095410728998) (lf 79174032212100)) (node (lf 97318390243469) (lf 1026943870812586080) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672326) (lf 136347495596108) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302812229816) (lf 828755799320117260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812111379) (lf 5771804683) (lf 1071975470382039088) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 15301640268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 792718205067329562) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260685) (lf 972867689397911572) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 125351037157387) (lf 122060287901790) (lf 50031738740763)) (node (lf 106115691421873) (lf 9372062976718496792620) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394278) (lf 5460866824533992112136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 8781442895090918227990) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3408249) (lf 122058139484192) (lf 1335431)) (node (lf 1026915284114751620) (lf 94568469594156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 9372062984415078187066) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 8560289124092278980616) (lf 811059) (lf 811059))) (node (node (lf 86321394720901) (lf 12483387450) (lf 972888581327110182) (lf 86321394720901)) (node (lf 7449485359) (lf 126455380754476) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350171) (lf 119852807929940) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153055660864929980) (lf 909828289194442764) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 5704425491) (lf 1026922976333217803) (lf 114362766786634) (lf 5704425491)) (node (lf 105016045559979) (lf 17046683734) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789603) (lf 101166210834470) (lf 15369789603) (lf 15369789603)) (node (lf 3162395) (lf 7305793440084505690132) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539877081226) (lf 1144037459110920203) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 981890277923356726) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 8191020976244990836744) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162439) (lf 972886381230080022) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 14497218592) (lf 4630618117)) (node (lf 25841543503907) (lf 102265051054138) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027448523) (lf 5771984968) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 936853187506716714) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 12482838586) (lf 16040583343) (lf 16040583343)) (node (lf 53332690034775) (lf 1035947767908483158) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061708849987774) (lf 8781541968785162420236) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 84023517438318590189256710) (lf 119852807815179) (lf 936857586895470654) (lf 84023517438318590189256710)) (node (lf 864795044787617948) (lf 837764092583657516) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 125909316706469) (lf 891809491497566256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227943) (lf 1044949472692207636) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 102264782405656) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 5772050486) (lf 46734412128323) (lf 46734412128323)) (node (lf 130857723248810) (lf 118756382867464) (lf 130857723248810) (lf 130857723248810)) (node (lf 3490125) (lf 6494001596149522546714) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 83568521052171) (lf 909828290805055524) (lf 188423)) (node (lf 59926672416811) (lf 125354795368520) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 139646433149000) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 8781343810401557757964) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187857) (lf 94567060389932) (lf 1071957878195994672) (lf 1187857)) (node (lf 450611) (lf 126456722931776) (lf 450611) (lf 450611)) (node (lf 140202699612367) (lf 1103492968507588616) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293443) (lf 972859992816402452) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 125351037075467) (lf 1044953873959944260) (lf 101715094462613)) (node (lf 140200686117039) (lf 1026915279751938092) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 114361960980542) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244337) (lf 1044917583901622294) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293663) (lf 83568655515672) (lf 53330676293663) (lf 53330676293663)) (node (lf 47833655337027) (lf 1144040757645852726) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449927759) (lf 972874285662470152) (lf 7449927759) (lf 7449927759)) (node (lf 3539291) (lf 7453340374375221149722) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 118758664650784) (lf 548875)) (node (lf 12013887651) (lf 1278024) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1144016568389828666) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657385143260479536) (lf 972886380290555912) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 106507) (lf 125354795688036) (lf 114361558679590) (lf 106507)) (node (lf 103915460010125) (lf 1144039660147687524) (lf 103915460010125) (lf 103915460010125)) (node (lf 16644833497) (lf 136347495612492) (lf 16644833497) (lf 16644833497)) (node (lf 1007675) (lf 972870987395973132) (lf 1007675) (lf 1007675))) (node (node (lf 5570256915) (lf 123151745204235) (lf 999903583229689918) (lf 5570256915)) (node (lf 16644571321) (lf 704596) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714764496) (lf 1071941381964808218) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244303) (lf 7453250299084138692628) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 139647037456470) (lf 8781695136252470034526) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 102260219002934) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870067985174806694) (lf 972854494452875272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277119) (lf 909828289865531414) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3506553) (lf 891820483057057824) (lf 1597579)) (node (lf 56628540203047) (lf 1116987276057837612) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495254455082893380) (lf 1116998268757835840) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 622599) (lf 1071971071664439334) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 12885426230) (lf 4228243495) (lf 4228243495)) (node (lf 122610245001371) (lf 136347495612500) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 7305766414088694906892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86321931657363) (lf 105562176553024) (lf 14497218744) (lf 86321931657363)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 118758396878886) (lf 1859779) (lf 1859779)) (node (lf 3293467) (lf 8560172037099036901396) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186381) (lf 1144040758250029158) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 5100863542) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 7453160220494521352200) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293511) (lf 8191264178321450680342) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 7453232293481722200100) (lf 9463472261)) (node (lf 10994520702001000833034) (lf 105563585839168) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893198023) (lf 136347495530568) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 16643981323) (lf 8560172049193664806954) (lf 1433745)) (node (lf 35737416605713) (lf 123157785346106) (lf 35737416605713) (lf 35737416605713)) (node (lf 69825498701911) (lf 1117015860944044118) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067233) (lf 8560199054298754662412) (lf 17249067233) (lf 17249067233))) (node (node (lf 711652314142883974) (lf 125351037042699) (lf 118761216000062) (lf 711652314142883974)) (node (lf 69823350956091) (lf 981879282806997036) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307497435301) (lf 1071953476592713776) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162411) (lf 693636808134836246) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 10201235480) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 136347495596086) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 972867688592605192) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 7010528444612839030810) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 936856485638996004) (lf 1237127)) (node (lf 26941055082509) (lf 10469687372) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1117012562409111624) (lf 6107619411) (lf 6107619411)) (node (lf 141303956300009) (lf 118756651302924) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2214731785) (lf 981879286095626284) (lf 7453367408067613327408) (lf 2214731785)) (node (lf 12550824099) (lf 688200) (lf 12550824099) (lf 12550824099)) (node (lf 1144037465621479582) (lf 1071933685383413772) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3514795) (lf 101165002129428) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007063) (lf 139646433067019) (lf 936859786455629894) (lf 119309428007063)) (node (lf 864796144299262110) (lf 981879282807177260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 128108608643239) (lf 114362363633732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797))) (node (node (lf 10625756950164884619280) (lf 864774696976515096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687899719) (lf 864793388674187322) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 909828288926007304) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342687) (lf 7453376403172240179226) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 114361020842016) (lf 77978150488493595035746308)) (node (lf 3020202019) (lf 14631010394) (lf 3020202019) (lf 3020202019)) (node (lf 1663051) (lf 1026922976333447226) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 8191264170624869285896) (lf 1007735) (lf 1007735))) (node (node (lf 1155211) (lf 139648446849150) (lf 1071957877524906022) (lf 1155211)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794139) (lf 1117012562409111628) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 828759097855049740) (lf 2105565) (lf 2105565))) (node (node (lf 14161191059) (lf 864793387331960843) (lf 118760410644548) (lf 14161191059)) (node (lf 136352328261784) (lf 15435874388) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214430691536) (lf 16443375648) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 1008926172627337306) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231151800) (lf 1026922976333217846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498697) (lf 6124985639985762959368) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408193) (lf 1044936278686892054) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 909835981346619424) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 10469670966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495254455082844172) (lf 1144019866924793920) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2023635) (lf 828743704692031500) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 1106006) (lf 828759099868315690) (lf 253969)) (node (lf 11879702695) (lf 704566) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253801626) (lf 1117012562409111636) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 141304358887615) (lf 7453367388276404027404) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 83572884127876) (lf 105562176667712) (lf 122060287705182) (lf 83572884127876)) (node (lf 846779546229620890) (lf 136354475212896) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 55531981545509) (lf 855777395943653418) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244321) (lf 8560181044298291658772) (lf 3244321) (lf 3244321))) (node (node (lf 846763051944411276) (lf 864776900563173400) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 139646433034294) (lf 13624729795) (lf 13624729795)) (node (lf 16040960203) (lf 7453178234893030866952) (lf 16040960203) (lf 16040960203)) (node (lf 3457353) (lf 1044949472826425366) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 85772107710475) (lf 8560054952304818077732) (lf 10000375941)) (node (lf 11611234467) (lf 1035933477881299008) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 126450682986568) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 6493947545257412608012) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 94561624227851) (lf 972888581595545642) (lf 1695883)) (node (lf 106114751783085) (lf 139650460008506) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364418639) (lf 8412724223781565628506) (lf 69825364418639) (lf 69825364418639)) (node (lf 17248821441) (lf 1044949472155336716) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 9328820300) (lf 8560181070686570725444) (lf 1253401)) (node (lf 69823216672815) (lf 837764094328520748) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 111063023444042) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309867) (lf 792716001010778134) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (node (lf 15302435010) (lf 125351037157430) (lf 15302435010) (lf 15302435010)) (node (lf 7315693645) (lf 936839991085285384) (lf 7315693645) (lf 7315693645)) (node (lf 3408215) (lf 8781415875692177211418) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 94568470110252) (lf 972886382169604132) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 136349911810124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119860928987282) (lf 1035953265466703944) (lf 119860928987282) (lf 119860928987282)) (node (lf 136905775456441) (lf 8560027917512914272268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 1026915282369413164) (lf 936857585955946544) (lf 11879456909)) (node (lf 20669939748) (lf 15301640264) (lf 20669939748) (lf 20669939748)) (node (lf 1843297) (lf 765694408279801878) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 114359141662740) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 125351037141003) (lf 1044949476047650886) (lf 119309428007049)) (node (lf 1144019871287591070) (lf 981879282807242796) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 135805324288199) (lf 134704134701130) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522869) (lf 7453250300183650320406) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 1026904284635693080) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9150449853951027707962) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 1044936277747367944) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 8560199061995336056858) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 108863999754272) (lf 1335429)) (node (lf 125905692565637) (lf 16644276344) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 9371927876426256826426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007715) (lf 1071971069651173384) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 1105974) (lf 936857585284857894) (lf 1155085)) (node (lf 1433647) (lf 11543429164) (lf 1433647) (lf 1433647)) (node (lf 12765696389844702937114) (lf 1035953265466703948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007229) (lf 8560081960708442816524) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 102260219002891) (lf 118760544862278) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 15033172054) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913024035) (lf 114360216150052) (lf 6913024035) (lf 6913024035)) (node (lf 3227927) (lf 118759605043220) (lf 3227927) (lf 3227927))) (node (node (lf 6862900449933387776138) (lf 1026943867054456843) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 105557948629046) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 7305577260705321746440) (lf 8121032805) (lf 8121032805)) (node (lf 3522881) (lf 936856484699471894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 114362765885472) (lf 2483101701)) (node (lf 126455045701766) (lf 136349911810102) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 9371972915721065496640) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 253963) (lf 14630871130) (lf 909828291207708714) (lf 253963)) (node (lf 12819226795) (lf 15435874358) (lf 12819226795) (lf 12819226795)) (node (lf 14832853149) (lf 1144039658134208596) (lf 14832853149) (lf 14832853149)) (node (lf 140204310257855) (lf 936857583540027404) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47830433718291) (lf 1026926274868150279) (lf 936856487383826494) (lf 47830433718291)) (node (lf 12685107357) (lf 139653278580836) (lf 12685107357) (lf 12685107357)) (node (lf 13134568224772871192612) (lf 118758665314346) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227941) (lf 8560199058696801173524) (lf 3227941) (lf 3227941))) (node (node (lf 8117414155484147122316) (lf 1026906487148806168) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 125351037075510) (lf 15235375299) (lf 15235375299)) (node (lf 16040878251) (lf 101164196823048) (lf 16040878251) (lf 16040878251)) (node (lf 3375437) (lf 909811792090497050) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 837753097467133963) (lf 972874287541518372) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 10469670984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027440272) (lf 123151745466440) (lf 14027440272) (lf 14027440272)) (node (lf 16712130791) (lf 936833394283855884) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 94563100622859) (lf 909828291610361904) (lf 1433759)) (node (lf 97318457409680) (lf 12885606464) (lf 97318457409680) (lf 97318457409680)) (node (lf 140202833862875) (lf 9372063002007264231514) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195139) (lf 828744804740546580) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 119856096297036) (lf 999913479639646276) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 8412580083304722071596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616103) (lf 134705745166440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506477) (lf 891795194289324054) (lf 3506477) (lf 3506477))) (node (node (lf 12819095703) (lf 774702703892070424) (lf 12819095703) (lf 12819095703)) (node (lf 125357547602052) (lf 1026940568519524406) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941677) (lf 972870987127537672) (lf 1941677) (lf 1941677)) (node (lf 3391835) (lf 972874286870429722) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205143287027277830) (lf 10470121544) (lf 828755801064947750) (lf 9740205143287027277830)) (node (lf 103915460059301) (lf 139648446742612) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531270608053633044) (lf 1144040757645852744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303956054201) (lf 7453232280287582666764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027202705) (lf 9060286518) (lf 8781560002974881234992) (lf 14027202705)) (node (lf 30239992635415) (lf 688204) (lf 30239992635415) (lf 30239992635415)) (node (lf 23623114784) (lf 118757323137046) (lf 23623114784) (lf 23623114784)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667656) (lf 119856096297046) (lf 8560289158177139441734) (lf 972878684850667656)) (node (lf 175926223028272) (lf 8265123224305089069100) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941351) (lf 14497218683) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522871) (lf 7453277321781414592534) (lf 3522871) (lf 3522871))) (node (node (lf 3422904355) (lf 8265123213309972791320) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 981886979388538938) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452495) (lf 972881982243979272) (lf 140203773452495) (lf 140203773452495)) (node (lf 3424613) (lf 891802890870751264) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 909818389160312864) (lf 548869)) (node (lf 11476983971) (lf 1278006) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 102260219150394) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944113) (lf 8560172030501967134728) (lf 7449944113) (lf 7449944113))) (node (node (lf 83572078723204) (lf 10469687307) (lf 882806693175001126) (lf 83572078723204)) (node (lf 130304007577765) (lf 1035951070067343456) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248672278) (lf 139646433132620) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854496202495295672) (lf 7010528436916257636364) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3422724115) (lf 9328836662) (lf 909831590682116158) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 15435874380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709890961617) (lf 101165405528090) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293453) (lf 828753600833699860) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845061103626) (lf 126450683002887) (lf 127557846040680) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 864793387331960886) (lf 106115691389105) (lf 106115691389105)) (node (lf 8781695141208057757862) (lf 828739306377019400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 855785094336987158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3424633) (lf 127555697704992) (lf 1597575)) (node (lf 125355869642884) (lf 94568469659692) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710789) (lf 1026926274868215872) (lf 59928551710789) (lf 59928551710789)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 95117487743109) (lf 12885426187) (lf 8191264187117543702566) (lf 95117487743109)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 121510733373595) (lf 123151745466452) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 114361558466572) (lf 2089087) (lf 2089087))) (node (node (lf 5704458261) (lf 1035930177937129530) (lf 118760813297738) (lf 5704458261)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 855775196920397862) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 7453367392674450538516) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 1144037459983581280) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 1026926274868150326) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 8559955857719852957704) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211591) (lf 8560181045397803286550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 127557308317728) (lf 2483200005)) (node (lf 32438613270563) (lf 1026922980091658298) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027448519) (lf 119852807848008) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 8781316788803793485836) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 15435874315) (lf 972881984525680682) (lf 1187979)) (node (lf 1450033) (lf 12482871354) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 1117012562409111638) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153061708313116862) (lf 936859782563315724) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 84023517546408279848181766) (lf 123154362794056) (lf 972886383914434622) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 94563100704812) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 909823890007081008) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 1071971070456479764) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 119852807913526) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857723052202) (lf 1044909887320227848) (lf 130857723052202) (lf 130857723052202)) (node (lf 3375445) (lf 828753601236353050) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 83571944112152) (lf 114361558663204) (lf 319495)) (node (lf 24741897609229) (lf 126454307012680) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1008926169741606984) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 101164465258508) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 94563771711499) (lf 7453340386469849055280) (lf 1140957193)) (node (lf 483379) (lf 136352327729216) (lf 483379) (lf 483379)) (node (lf 140202699612319) (lf 909801899774525448) (lf 140202699612319) (lf 140202699612319)) (node (lf 3318163) (lf 8559964871516177481748) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507029) (lf 125353654517836) (lf 1071975471724216388) (lf 119307280507029)) (node (lf 140200686117023) (lf 1035922479140896812) (lf 140200686117023) (lf 140200686117023)) (node (lf 108203214782563847118798918) (lf 118760007491646) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260721) (lf 7453223278585886048278) (lf 3260721) (lf 3260721))) (node (node (lf 35736342700049) (lf 981868287690719256) (lf 35736342700049) (lf 35736342700049)) (node (lf 56629748359235) (lf 1144050653250650166) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449927727) (lf 8560081958509419560968) (lf 7449927727) (lf 7449927727)) (node (lf 3162463) (lf 936856484967907354) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 101166881308704) (lf 286739)) (node (lf 15235113123) (lf 1278028) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 981886979388637242) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522370608) (lf 8560181037701221892104) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 221195) (lf 136349911810059) (lf 118759605190694) (lf 221195)) (node (lf 130303739076749) (lf 1144040759659315302) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034163352) (lf 1008926169741606988) (lf 15034163352) (lf 15034163352)) (node (lf 1007725) (lf 8191120057635816423436) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 125351036895243) (lf 1044939579503476798) (lf 10134659219)) (node (lf 136352328261784) (lf 14630469716) (lf 136352328261784) (lf 136352328261784)) (node (lf 1153045214564942040) (lf 134703462531104) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260687) (lf 7453277320681902964756) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 139646433148939) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 102260353220662) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3309887) (lf 114361558548502) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 3539321) (lf 114362363183136) (lf 1335443)) (node (lf 10846928735012479320070) (lf 102265050841142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124496039062568972) (lf 1144019866924712000) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251))) (node (node (lf 702640716170477700) (lf 622603) (lf 999917875672891430) (lf 702640716170477700)) (node (lf 7449468967) (lf 589878) (lf 7449468967) (lf 7449468967)) (node (lf 120410684874907) (lf 139646433149012) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902398014) (lf 7453340366678639755276) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86321931657349) (lf 105557948629003) (lf 122059750834270) (lf 86321931657349)) (node (lf 855787295844221098) (lf 139652607492186) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859747) (lf 1071947979034574886) (lf 1859747) (lf 1859747)) (node (lf 3326235) (lf 936857584076898324) (lf 3326235) (lf 3326235))) (node (node (lf 121506572230797) (lf 10470227992) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624713411) (lf 5637734454) (lf 13624713411) (lf 13624713411)) (node (lf 16644907238) (lf 936831194992132104) (lf 16644907238) (lf 16644907238)) (node (lf 3342663) (lf 8560199059796312801302) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 1105931) (lf 828755800930730020) (lf 10000343173)) (node (lf 10994520702000933650442) (lf 105563585937472) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 5772050504) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 972859992279531532) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 16644137080) (lf 7453376411968333201450) (lf 1695889)) (node (lf 4362477613) (lf 125356808634426) (lf 4362477613) (lf 4362477613)) (node (lf 52232909938767) (lf 1144039658134208598) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067201) (lf 8781559983183671934988) (lf 17249067201) (lf 17249067201))) (node (node (lf 83573018345606) (lf 136348502523976) (lf 999917877283504190) (lf 83573018345606)) (node (lf 35738356211759) (lf 1026915279751790636) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074085041039229124) (lf 104465953677374) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195179) (lf 6493947550754970746902) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 10201251864) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692805) (lf 139646433132598) (lf 46734143692805) (lf 46734143692805)) (node (lf 893029) (lf 8560027915313891016712) (lf 893029) (lf 893029)) (node (lf 3490133) (lf 7305676349792728727578) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1368199) (lf 1116976279532273688) (lf 972885282657959972) (lf 1368199)) (node (lf 59926672416781) (lf 119857237147724) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586627) (lf 1144034160575987784) (lf 6107586627) (lf 6107586627)) (node (lf 141303956299993) (lf 828752500785184780) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3288473609) (lf 1008900880973791243) (lf 936856486444302384) (lf 3288473609)) (node (lf 12550824083) (lf 704584) (lf 12550824083) (lf 12550824083)) (node (lf 9371954918371161129118) (lf 738671711003901972) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3547567) (lf 882786895388737556) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 5772050443) (lf 972888583474593862) (lf 101715094446217)) (node (lf 1144019871287689390) (lf 1026915279751970860) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 135805726957799) (lf 1103509465208782916) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424565) (lf 7453232285785140805654) (lf 3424565) (lf 3424565))) (node (node (lf 10625756967207516225552) (lf 8412580072309605793816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834057990211) (lf 864793388808405050) (lf 47834057990211) (lf 47834057990211)) (node (lf 69826438291503) (lf 114361558433800) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375457) (lf 972886381498515482) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 118759067353120) (lf 1106053)) (node (lf 6778363941) (lf 15033663584) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 1116994970223034426) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 8781559980984648679432) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 11543085063) (lf 7453340380972290916390) (lf 1269899)) (node (lf 8707709976289488486540) (lf 11543314476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 1144034160575987788) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105533) (lf 7453277316283856453644) (lf 2105533) (lf 2105533))) (node (node (lf 10403111059) (lf 102263641669690) (lf 999906881764573252) (lf 10403111059)) (node (lf 1531963) (lf 16643981396) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 14496522272) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925))) (node (node (lf 120409073885339) (lf 1026940568519524363) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231151792) (lf 1035930175722176566) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121032807) (lf 6493920521460625080328) (lf 8121032807) (lf 8121032807)) (node (lf 3440961) (lf 1071957876451164182) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3391869) (lf 114362497417248) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 10469687350) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8412697187890150195264) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 704523) (lf 7453277332776530870314) (lf 385041)) (node (lf 12819243183) (lf 14630469686) (lf 12819243183) (lf 12819243183)) (node (lf 990912328639266970) (lf 1144034160575987796) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304358756543) (lf 936856484028383244) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85771907383428) (lf 105558888153099) (lf 127557845844072) (lf 85771907383428)) (node (lf 855786745484361882) (lf 139653010145376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 1103492970789290026) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 936859783100186644) (lf 3277089) (lf 3277089))) (node (node (lf 990878240020267148) (lf 85772108136472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 5637767222) (lf 14161600707) (lf 14161600707)) (node (lf 16040960171) (lf 972862191034384392) (lf 16040960171) (lf 16040960171)) (node (lf 3162443) (lf 1071971070590697494) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 85772108652568) (lf 828759099465662500) (lf 11074117765)) (node (lf 12550774955) (lf 1116998271174115392) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 136347495596104) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 94567328563244) (lf 8191264189316566958122) (lf 1302663)) (node (lf 106114751766673) (lf 12885491776) (lf 106114751766673) (lf 106114751766673)) (node (lf 105784551419033653416149022) (lf 8486511200076538052698) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1157564758855778496) (lf 8781650055176219508748) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18143619768341) (lf 9060401228) (lf 936859786321412164) (lf 18143619768341)) (node (lf 96111964126363120197550110) (lf 8043618180232095678508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074085041038983332) (lf 13960151163) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391789) (lf 101165136347158) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (node (lf 13222035588) (lf 136347495612470) (lf 13222035588) (lf 13222035588)) (node (lf 7315693613) (lf 972868788104249352) (lf 7315693613) (lf 7315693613)) (node (lf 3424599) (lf 7305703371390492999706) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 10469425163) (lf 936859784173928484) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 125354795368532) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1117018059967332424) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 6272640659568023879692) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14026940557) (lf 1144008871808172043) (lf 972886382974910512) (lf 14026940557)) (node (lf 20669939732) (lf 15435874376) (lf 20669939732) (lf 20669939732)) (node (lf 23623114846) (lf 792716006044074006) (lf 23623114846) (lf 23623114846)) (node (lf 3227913) (lf 118757188173844) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 126452897726548) (lf 1071971073811923014) (lf 828746454143238280)) (node (lf 1144019321196232862) (lf 981879282807259180) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 114362766286922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 972870988067061782) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 981868287690965016) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 102259682246714) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 1071957875511640072) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 118761215705114) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 111063023042592) (lf 1597573)) (node (lf 94569074278532) (lf 17046929534) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198019) (lf 8486529196882861523002) (lf 13893198019) (lf 13893198019)) (node (lf 1007699) (lf 999917873659625480) (lf 1007699) (lf 1007699))) (node (node (lf 9887652990688889487364) (lf 442379) (lf 972886382303821862) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 119858310889516) (lf 3288719403) (lf 3288719403)) (node (lf 12765696388194831515674) (lf 1117018059967332428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1941725) (lf 855785093665898508) (lf 1941725) (lf 1941725))) (node (node (lf 14161240211) (lf 102260353220619) (lf 999907981276201030) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 15301640278) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15504023779) (lf 118758262661156) (lf 15504023779) (lf 15504023779)) (node (lf 3277079) (lf 999900282278887444) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 1035951068658057312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 105558217064502) (lf 4765294659) (lf 4765294659)) (node (lf 7047258185) (lf 7453151213295266594824) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 972885281718435862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 118760812396576) (lf 4630585349)) (node (lf 126455515504774) (lf 139648446742582) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989319) (lf 9371981922920320254016) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 936830095748923404) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 385035) (lf 15033491552) (lf 999900283755282474) (lf 385035)) (node (lf 16040452267) (lf 16643981366) (lf 16040452267) (lf 16040452267)) (node (lf 15101304989) (lf 1144040757645852756) (lf 15101304989) (lf 15101304989)) (node (lf 140203773386943) (lf 972886380558991372) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 47832447000599) (lf 1026926274868150283) (lf 972885284402790462) (lf 47832447000599)) (node (lf 12953559213) (lf 136354877866086) (lf 12953559213) (lf 12953559213)) (node (lf 13134568226422339960868) (lf 1071950178057830442) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3309861) (lf 8781559987581718446100) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651824268) (lf 1035913686403563544) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1613893) (lf 126450682921014) (lf 1613893) (lf 1613893)) (node (lf 16040681643) (lf 882780298318970888) (lf 16040681643) (lf 16040681643)) (node (lf 3391821) (lf 118757590827034) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 864774695634010123) (lf 8560081973902582349860) (lf 13221798021)) (node (lf 1417261) (lf 10469687368) (lf 1417261) (lf 1417261)) (node (lf 123159329751184) (lf 125351037157448) (lf 123159329751184) (lf 123159329751184)) (node (lf 17114783975) (lf 972862191302819852) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695903) (lf 94567328743468) (lf 114361558761520) (lf 1695903)) (node (lf 105564995960976) (lf 119859653066816) (lf 105564995960976) (lf 105564995960976)) (node (lf 123710025195679) (lf 9371972933313251541088) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227907) (lf 7305586274501646270484) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685140) (lf 123151745384459) (lf 1044949475913433156) (lf 1261025489527685140)) (node (lf 106115691405487) (lf 9150449846254446313516) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 127555697860712) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 909809593067241494) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 774702704428941336) (lf 14966579351) (lf 14966579351)) (node (lf 15302434948) (lf 1117015860944044086) (lf 15302434948) (lf 15302434948)) (node (lf 15906676909) (lf 8560054936911655288840) (lf 15906676909) (lf 15906676909)) (node (lf 3440987) (lf 8781442897289941483546) (lf 3440987) (lf 3440987)))) (node (node (node (lf 84122371432581) (lf 10469605387) (lf 7453250308979743342630) (lf 84122371432581)) (node (lf 95119232770189) (lf 125354795368534) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681532436) (lf 1144050653250650184) (lf 186922681532436) (lf 186922681532436)) (node (lf 136904835801273) (lf 8191102043237306908684) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 936845489248239752) (lf 9060384822) (lf 118761215885360) (lf 936845489248239752)) (node (lf 34638307581975) (lf 704588) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025212121) (lf 1071939182941552662) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178765) (lf 828752501322055700) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850651272) (lf 123154362794070) (lf 8781650087062056714310) (lf 972878684850651272)) (node (lf 175926223028256) (lf 8412697176895033917484) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143297191) (lf 130855843356782) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 936845489583030294) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 113263053914246) (lf 1026922976333332538) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773452463) (lf 7453367386077380771848) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457381) (lf 909817289648668704) (lf 3457381) (lf 3457381)))))))
set_option maxRecDepth 524288 in
private def p36900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53e036814e8f5f1e443d75339870e0b7a95dd2bb01894cde02b827f266b080410f53338e160312998c0f505b14cbe96c81eaa65b4b5c381532b8216050a124c31904914ca623684c509354c9e2628cdea5fb01bc97e5325856e0dca98cc0dd26314c8e1a6837ca643211c3c0c8390f014c7e03180ed038a07ac0a1931da54a1cd298dc80b0ea54c6606582dea62f01c422383ff875a0ffa98ac05b02694c4e04f93118eaa1fac383530f81ea0a1416c530d856a0b7a985c8270f2d4c2614282dca60f0ad411c46678cce4c163488825107220da981c67f06214aae06580d725554c0603692ff821e053a376c6ed0f9d4bf615a925aa5f7191c33352f9908e1f7641c87dca5ef4a943a848279052209a97ac71101891f663ec87f710951f2641c87c8a5e70b9c17b51f98e9a47e416952c383f2490e96192648eff0df4921877e8d5f194426686aea5e30b9c17a524f85d60d4c18f4843908a210c92752ef8896038a976c1d906ed1b9e07986e6a5d701b40ee814aa59f0b9c96752e984964b9e06292830e9d4b96418874ca5c703cc04052e180a247ea96fc0df01c20dda96ec1f90aca08da96dc8210e894b6639a92d790421bda963c067258d4b5627a81eea5a7056c0f552d180ca03149518148a59f0bd4917831ea59b21143bf52cb85ea4b269268666a58f00ec03a470190661c028dbc6290d2246dc40d41858e121d340628185049d49b637886ae8ff318a493687f8a58b024403381f9256a4b0e1258743258320cc3a752a1a5421d1295fc06725694af60e180c501424aee38488310dfd1b9e04a804d01591b6e026804f0379001e3a087490db61b9c37987ad000d1ea638680c48dc30314384870d0db61b8437987a9000f001c03c52b990421ea295bc741256b07e411852b3874a120c1fe52b180ea000c0a152af80a2473a956c09f05a61c044198762a557013c04052a98136111407152a7a546031294fd29f01894a96410871ca5471c74950c8210e194a7e387857502851da63738768800f001c1fc529d80ae087a94dc8310e314a660aa8080a52f019401e80ed02b6498e03a80c524c61bca94ac2c1252701bc11c529190161caa947c37903d549c69388740a51b072c0a1528b90621d02944c06b01014a1e4198726a50b113c27947a590621e92941c8330e154a0639881eca4fb03c493e527f86f210dc93ec1eb018a498c39841a1812e068293dc377056e0e6a93cc0cb05b149de0b780808e3f1c7c4058746a4eb050c03a92738e3249c641886f2a4df1ccc38ac8330e2949b6422881aa4d71b9c3a45269809a0202933c2b701ea0b72113c749018a1b9c38842218442007411341a5812e0692932c1f9045d069608b81a48ec30b4c062876124c720c438452618196497e0668376a4bb01bc160925b83fe08e240ac60d0dd71bac40a5259a352199292bc071075a100a92ac01f0066087a929c0532385494635686f190861bc441ac8350d21483607c82dca357025c0d2450b8c8e46aa1b8c4530a150dbe1b880dd06dd1df62d1920c8ddf1bbc3be522fa45e1dfa104c209041618fa376c6ed1059493e3239232a44348843bf524d904a1db641c876c8dd3209c374924b8f2e0df2924c46708f5491e32a83ed090948d634884fb246a20da3cdc7f50dda1e6c1bf5245a3c200d2921c6f10f25490627c84670fe648fe3e5847aa47b194c357523b83d20dfa91cc7930eef21143bb523789ee1f2491ac8390fe148ce34486ae8edf1dbc1bf86e90f2d48c6421922f908a1daa916c2f723c71a448f1876ea45704fc182481f903e18a23e5c8290f9548a632d86c2a44f1f8c3fb8786a44b1f1c3edc8450fb5488e3ed9221908a208a90fc6e90ef60c1290ec48524371f1c3e9c8450fa54866414876ea42f196409f8486a42b0d043525213857a0972908c6890d56182c907c843108a203a906c66508c713dc41388290fe5116622c80cf08c5482e3658682a413194c1a88302a40f119c23c52058036480e01883d69d733ae413690f0a403080c1008334a3ff0d8c19851fd80d603e404051fb80d6021a5a9c33f06722d4a8e4c3b523911a1e3688686a3f320c43b051f786760cd28fac0cb019e13aa8f9c45303be13aa8f8c6cf23df0cfc35251ed80e20ffa3d5c7ab0aeb202c38f456b8ad615d431f51eb83be054a8f4c0d501b600d28f3c53f23cb1a443fe91e3905220ea8f0c203040a18fa8efc071089a0ffa8eec65b09d1476e22b80e2a3b3045423a51d7806204da3f3c8310fcd47563208686a3a7190432d8684a3a31124230408580d603e404251cf80d602128e6c65b0cbe169a8e5c2b90c01472604d844d0849471e28285010d49470604d83af238113b6223840180e20eb420044e989da037c27451c5888e11828e1c06b01f60212041c06b01f6020a8e0c445084946fe22383fea37b1a441be883710721e528ddc49923731a443ed91b7908a20d28dac20704b91fee41c87faa36709c4348875b102e20f28d8c57f048146be08a811f037146b632386890b1216342c785e12357199c35691a99046469e4228842a34b192c33451a3823e067a8d0c6390c6a16242c182c30471467e3268668a33b19a48cdc61b05e946662e982cf0c25465e34682eb06920c72120c207057609028cac68b098a11b424c51938ba210b28c8c2cf0ba609c28c7c3ed0821) (ReplayFast.packedGroup 6 0x101e203824e81470a8c05186f70e323f447ba8e8b011e073408582ff01d61c44828805120160dec3a492d582aa47ea3a4c1cd030a4c740f5471181d6019c03581f5008608bc3a487eb0e221b9439080c5002a05241ce83ef219e46fc8694719854602440fc87191ea639340e6831901d6098c12792b78eaa1fac383872d013e000c0c3527785a6490e1bc830aa293033430051438616407a38cc2ff03f2024403382a30e32396c13192428e330bfc0fc809100ce0a8c18c93d28def0a8c83f8fc91ede39f404881cd0632042c131824d080f1d543f5872d030d028e03580f3009a028c2038fd11eea4a640e681850e3220c4398900b01e24e82203c4071ea61cac37b80f11f791cae02680f300d64a6237bc2ff03a201340798fbd06f61cac41086f71fc11cae39a81ea8def019c035871d277e49dc774440783f2024403382a30632093c3a8874f104220cc38e87450e66101c078939f1ebd101e02680f300d64a640e6818527423d7a0c2c1cd00ce0bfc99540a39f92028c078900681470134079806b253241fc7b7810b039a0c6404881870e4e20cc39993a1200d01f6051872b212e439c7f290c31bf23e6403e815b205501f603e81851e4601540e581f9011e0a84033902b080e450a132c10b039603bc04786f30dee20c441087190e9a1cd49b8824b03da09948dc9194a28703bc1ff824b0e9e20cc3858733018a07b421b913b89ea11848a443ff812a097c0584185821603bc0fc808f0542019c01d92c70de620c436c8741030a00541188437073a0fc48a1807107fd01f607781f9054201f4815440781ee45221ffc06707fe101c379855910624ada1ffc075007e0ffc89d52c3880a450a03ec15b0216072c047806703121ca4393882110661bdc38e87450e1601d403e93710462031401f83e90ab24f327d6c08f27951cae0518fad210641fc7e48f6f01220c640e6810b0e56061a94ec6a709d13ec63a8874f104220cc38e870b279e0512395c31901220a8c395880b0ea6093c12681f303ee097c94e904c9f5b019c15692c305fe3d4c7be8dad1eea023c0e680ef063207e412787510e9e1d5441088330fd61d1438587330f161cb411880c50ab210dc9e8849527aa3eb47af837b06b217a43538fb10c02037496a84eea7b7041477053d581de0314269835906f63d7a9e8c08f03154f1e02a8130a5874b0c6da8fd91ea607449a98fbca5870ab4033808f27aa4b0a989c15506154b0e0e693c7216d1e3e02a81388147028c961878f210641fc6e98fc91cfa0a8c048831901de00e4131931304991e3e17f878f1ea54b0e05192c30146023c0e693d1210641fc6e98f6f1cfa0a8c18c806304c609343a888210e3a4cac0ad9006a7a307340478067055a4f446f090b71efa3a5c18c81f90216039c01c824f0ea21d3c41088330dbe1d143858015046e03149ecc39d07e2156421b90f327af01c420353d1855a019c04793d127ab0c640fc93d3849e1d44410874524c94f460e693c79eea4f1c6ec53cf899e0312051d09721ce3f948618df91f323abc03382a1011e07e407781cb021600e4131824b258a1d443a787550ab2208441987eb0dbe1bdc3858707002a01e406280a307820f8c9e6d13b228613b48a452c39f923f6472d8fd100ce0ab4046826325854f2e0c6931b049d4f2633f8492a78f4d4c805531ba6361caa3c7c08f055a0bfc7be8dad1eea3934077831903f200e41319313049d0e663f5878e87230e6434b83908f771e443dd51fd80a247f29d3c04f274d4f164188724a7870234075826d0086027a9e0c8210e7a1d1410c8591046108e6037802f04714efe081815702854ef614c93bb81ea0b7a9dcc09703b64eaa92dc06f24b54ede0ff82c325254ed615a82dca76707fc11153b18196033c27952e7a5ce093a041c05301051c3e38780c4a75f05a4971534980ce4d229d6c0fd088e038a9d5c0fd2753112407152bba576028a520ca2f06a229029d3c16301014e9615c82dea7470adc1bb53a186f607aa9cfc2ff24c94e7604892d0a7371e943795399a50e1e9a9cbc3a508394a8695080c4a72b0a9c932539381fa4e3a9c8c7a70f7320cc3dc538f81320acc071470980c6031438488310de601e40028226a54703149518144a71b01bc15a80e2a70b07340479384a717033c9c4c0e105b94e1e22484f2a4eb0bfc93a538582164e0e17f92d0a703093c0078186a5634ac41ac423f80de08fa9bfc03901454df606782dea6f74b5c3a8537981de10e49b4537781de10fc2af93688e1b031438692d700f14dd6142929c8e271c4c062537384be0b729b8c06302b605129b7c0cb01ba0b729b6c37905b14dae1a481eaa6d31034370c0630dc14d9e13291b6a6cb037406b8238a63f056c98f53638e120312113c22704614d861a4835115a9207641c881d0c514d7e1a68aaaa6bb0eb41eb535b82e604c29aac06326a94d6696b8764a6af018c03e5355807a01d29a9c15b01da0a8493a535180c600fc2078076a5630de416f527580c64ac43f58749045e003c0029274a563018c37d872125614a8695082348f1b202c3c6534f86f24d3612f82d8a51f4a3c16c534b850a0b829a4c10b0396024418c82ff030e4cac9a3d2a50e514a0e00a80c525061b729a2c7eb0ea94d0e087933ea6830384230533f80da077c0a6533d84020a5a99dc10f25d5)) (q (ReplayFast.packedGroup 6 0x4e12422c06925b9210621d92b2907f07149df483d81f249a241dc071275920e60e29370906707149a94831811a4dfa414c2a72589208634692ce903f1a34927481b80b6087a285c6890a15205e344923c901b01b48f5407980c601e203ac06300e901ee031807a80ef018c03b44a18d16128224ec68b093912663458498830f023c0c3422f80ce08ba125c091049506260478188831b023c0c643f980d20fe204fc08d013d106e049841a87ef01a41fb43fd80d20ff21fdc06907f508ce0338232846f019c11b423180ce08c211ac067046905260328148828b01940a2414780ca051a0a1c06502851066049841881430234050424f8122093a20ec09308391aae34486aa863b1a3418e449f8d16127a24dc68b09350c8e346832286431a34190431f8d1a0c7a356c6890d591ac634486b0849b0244126480b80da4e9a404c829103d201641488048faf20a43eb47b390521eca3bdc8290ef51ff641487fc900f20e440d47bf90721efa3abc8390ead1b7e41086de8e7b208439e471790421c5a3fbc83126c51b6641886d88f6f20c4404479f90621eda3cec79f0f391e263cf87888eeb1e7c3ba475f8f3e1d7a3fac7f70fe91f8e3fb87e28f9f1fdc3e747c58fee1f121d5c81707551ffe40b88068f87205c3e147b5902e1ed23f6c8170ffd18a642286288f231e443f647eb8fd6203239fc7eb0e7d1fa640587e88e6f202c39b46dd90661b7239dc8330e751a464208690906f20fc348481b906e1a423d0c83d0d211b9641d86908c53206c31443ab8f420eaa00ac6e500291b8e37180148dbf1b7c00a46dd8dba005236cc6d900291d1607680630e894a360339394a4cb042c032928c8147070c051521381e6482e0269288a3f301bc98351df8d164ca2357c6890d5d46fe04c9212a36b190490546878c821a1a8d8c071237d109604d84248163025405845518c8615428d1c06f236108f6037823c847701bc11d425d8132097279fc09923691a06320868082a701b40a9408980d60222057c095015d02b604a80ac829b01b40a6454f8c86153a2abc6430aad154e32185528aab190c2aa46838c821a0a342c6410d091e2e04b91a2833f025c0cf419d812e06720d1c0970345100e0388402880b01c4202476382ca4cea3aac3b523bd021602880848e9b03ec957424180de090238cc6cd0d49020616292ee80fb01f4040909721ce3f9486182a1011e07e481580f10e9a3abc131824b0eaa1fac383809f006e00e402087191bf11d36873902b1fca430c6b187631bf21c94791930102ca441a3a0d1f904951c9607881c303f2023c1508067020a057401d92c70de620c436c87250e821d3400a80a303124ad4932824b0a3611bc18d865726cd1d8e3b18169220d1d8e026806d25c51d6e0b293008e9f05549804745a65e01d20a5c25f043d020603e80811fb2420c85b808f039a0c6415681f9049e1d543f5872d21ba028c787816501464c0478740a3811e04140c34081810201f40518fd120fe37640e6900b06f6052c786930102ca42f238ec52d00691c2e3b880c5902e1d6a051c08100fa028c38e80c51b6a3ef43858ee902ca3f82062c0c50e8a059c0b291268e8b3c640b68f388e3b0a8c6e98fc9200e03bc0e6831906f61c7478481652115028e0368763014636d47de870b25fe3ba2385c37b038e052e077815d265e4b1a051c06d018a4bfc05140c5854607e4082840681470a8c04881f90632093c3a788330f161c2c3a888210e8a0734033806d1b3e3bcc077837b018a4ad41ac84370ab217943538f3f0c020374051814a8ec70a8c0368dd31f92401c07781cd06320dec38e92ff1e111c760ae81b78e2207aa0b1c0ef258d05460368150814704041518406810301f403680811fb2420c85b808f039a0c6415681f9049e1d543f5872d0146101c0828f0f02c61d8a051c08f0202061a040c07d05461c740408fd1011e402c078837b01463a2c96192ab217906d60db86a303694b0e01b805120a209b495652ab82d247ea3b1d2ab0295028e05190bc8317019c9e0875081030a8c04881f90316020472d8fbd04c6092c3a788330ec607ba040c1f90546020475280eb04c64a628a4c101080d02060b482a3012207e418c824f0e9e20cc3c5870b0ea220843a281cd00ce01b411885592586098c1308e6b1ce203c41bd8051018a0d642f18081086e1a9c8a48ecea5870a8c0488319049e1d3c419876303de39ac075929981220c6412787550fd61c1c2038003013d07be15192988317062c0518fe0831707e404880670546073418c824f0e9e1d5441987eb0e161ccc39684070316040408280a3054601b478c901f02c603c41bd81ef029603140ef92b7898e44a294cc0f106f60b4a393c26304c239c2203c091039a0c64203471d854641fc7e48091039a0c6480380f10e3a39f413192b704991c76051908a8e23024439b8733101620cc3a987272701028e026806d275d01f603e80a3212e439c7f290c31f320a8404781f9205603c43888eaf04c6092c3aa87eb0e0e027c01b80410e333c8c883808780d605bc04347119fca40ac08581cb011e1c6402680f301e201ac94c87108e3303cc13092af20d11c460fc82a100ce01ac12592c50ea21d3c2ac882110661c743858145018a0fd421b92c28147028c7ec9083216e3df437bc08f039a0c6408582ad03f2) (q (ReplayFast.packedGroup 6 0x41e47f8482183f20a7c0ae816327c21bcc9728821049d41e69f493ed00fa012c83c801b00aa015c9758d1b02ba056c7705079a0f21d8c79e83ff01e2490c9d35079a7e607e414f90790ea24b5c0b18f369e7b056c7d44d7b9af61c9479e53f382ba056c9e08ee0a7e30ffc9d653e990623ef279cd3e9009a03cc79c92b725113ce602680f31e724a240ba8ff2a7db34a47e453e9a42605d487d53cd8906052295bc17521a944ae3fb92809e7301cc0254e13858a18022f2c83101e234a40fc807d279a482c0aa91250bca09843a6906499cb140c23045e581e2070c0fc8067053e0244414824b0ea64b04948873726663c6405185e5020a0c5c89581ed03120dbc35f92b680974fa4025418ba402087a025c07d1a5220c40c58f39009605cc709404b80fa34a4418818b1e72015407881c303f2019c14f809127e238443b18dad021601540258dc90f1e06c40d98ce503f20a7c9f6404b886e07e4033829f01220984414824b0ab21d442f28e17058a180435f8e15087e38242768dff27ae012c1ce86dea7e34bd49a290789e730154689c16f2511062e9f48d1302aa03c40fc8067053e024479c8ce71b3e04140c58dc900ae460c83c5347828a4d1c0c4518383861d4c96092910e6e4ccc0c481ed086e125426384f51c2a0784275507987fe092a79cc15503f20a7c0ba8f390496098495790789e7303c40e18067053e02443a992c125221cdc99984371e7204140f6818909ea125426393f109d6460a9f8c1e12305344e68993e981e603dc7084d139a26484c6cf8157278236b29ead3d506d9344e0fc829f1a26092c130825f242637248a1c0570161344e07881c300ce0a7c048875325824a4439b93332426339c6cf8105014607b40c481eb03160c5c26383791b920dbc70a93630d7e171a688c025043d20c669481f9053e024403e8347228603bc6888d131cd6098c1258741268a1c1c41885d126ed4f9e0fc92e5049e4f9618b836ca75b03bc0fc829f1052092c3a8859927594f3e2ac93d71d753ffe0fc829f04961d4496b93e69a23407c9f4807d1a52450c6888fff1de64f3c06f845d20794f3e3b18f5f00aa025407783ff279d0c3e1c4867d061d4f3e08581cb03f2019c14f80911052092c3a0875325820de49489333030e4f3c18b80d906d93ffe0aa815927823d7a688d1431a5201f49f2901f03f234440b9903e9a234f847ff93e90ec63d7c08581cb00ae344414f878f036206cc9f6d3ed01614fbe0c3931b049d4fb612f828f04961a943a990a925220c5c0c353e5a2864f846898d2903f2019c14f809127ca3bca9f5c31b27c54fa607b903ca7c74f8c09553e782c63ce29f0c0ef053e09848534d1b83f2019c14f809127c209847808d1b27cb04140b1803b0de61bd494592e50db21c5411792bf049e146c095865706364f8e978846b0c521daa9f0c0ef03f20a7c853824b1e021d4496b8162a7bf014494452c3a5861d429eac2c50d81450e8a180eb1cd6370480f921302ea40fa9bcc5dd0525450e69481f9053e02449bc8e6b1b82098c1258741268a0de438393df27aa450a9efce6b052a3bca9eec45501c50a56020809e85230a543508290a6f34de46e0921327ab05bc80f53799a5201f49bc8dc0a7a7087c10285c8a6f30d1c6898ef326f23ffc07992aea79f10dc2f280e3058a410a9bcc1f9053e0984023937f26f2092a0c5c1f9053e0984414818b04954f3602680f301220de41ff87408e7b0d040dc42f38d7e0b141ba418b83f20a7c3a892db045e195c39e8717268a019c048804703160bca1e3d1e50a790bce0238015043204ac28d82f30b9e0f1c29c846b0ff14f2e0f684f509194f060ee8150a77f00bc09b53af813e001412553858216070c37f8705278a1cdc0c381eb062e0de41b650a58fb6131c24c4d29a00e03c403e93851ba6429473e82630072027c381908b25ae34a403a8f0902b61d8c7b750a5a14a422a9d6d2d726ad4e9e14f809105a61d043b28005273f4b5c03a5277838600ec3a250a59a523c243b18f6f24ee05cc852527780aa49dc12f90a304cb03dc05842478216056c0e1829f0de64f140c48187048e099293bc0f102b6024493b8075000a4dee9218740a4ef0a7c07886fb0ed249da854c389061e1b2c1b750a783ee00f4125937b00e934a603180f1038634a414f809102ba041401d80750e8a1bcc37a86f906f24f143fb87150e6e028c0c4812b03da0c5c23484c706de126485387db0d7e20d430290a8a70b4e148459381053e401c0788e7d04c6010c970904ca72f26bc4e18343272b177414b4043808607dc988c09f2622092a9c2d21321164e060ba90a4a6ff024413081f70e814de63a8873d0432173c9bbc69126e31e741bf536787660ec431f536380ae0a3c058526580ea49cc9325353858a1ad41ba51d38d96474a997c7770ed54cae39e8750a6531bc4355531d809e4a22983c83725ff1fd427b52e385424b76075804304da4ab2967c7c5106d4b1e087814ca58b11a41e48478a5874b6c94652bd82b6499295dc67f0b5d4ad608284069f63074c7d84741853e1d0294cc2a92531475e00f91d6a55b023495652b3811a4aea113c067044d4a8603392a0a4db1a2493652ab81d24af294bc09326f149a61509376800f01a4003524f838a4a5a203c2a9080d09260488248a47b024c9cb51eb855a) (ReplayFast.packedGroup 6 0x284399c7010e65021e0258087217935d601c8744848f115c1234d3788a64f5a694c2c523b5346e2298404906314842e443ff8a4e1622043c04b1fc20ffc0aa8d2903f20a840438263009620c4869854d006e47ec6f643ff80963f8469481f90542021c131824b268a1d4c39b80eb0122019c0258831038607b497a854d09ea10dc6f6912501f6116a043c04b1fc2012c75288311a52012c04383ff1bd9179696c81ec87ff0ffc07b912487ff179402a81c307fe4492675c3ad0e4f114c8f645e59aaa1c9478c42478d7e384a043c087009603cc9058171224d021e079804b0bc901f64058f8c809701f4025824721063f6485b8e97011e404c0e180e9010e378468d80390e4e3c3c3b18d371ef91c9e15381f90a9a09ac01c8d1b01d2010c0e1808f00ce351c1a3810527de0c6c7ff86d90fee0e7421b83ef00ee0f8c83b43ef81d21be439b91bd03d5021e74b9083054e404c074804320b601440438e9721060a9c7ec901301d2010c82d80511e1e010496a9083054e070c0fc810527de0c6c0478067068e3ffc94d86d90fee0fbc0a28f7d03ba05a40a843ef873a0fbc87991b121f1010e13380428a9b00e4073931084df041401c80e703f2023c153806700ea1bcc37a928b25ca1b6438a928d257e092c12786570a36099c9f54247809601f469482a11af603c41238fd11cb607e4131824b0ea24b5c1378ee90ec63d4c2a68db50072056c03a454d85423f4472d81f904de3ba4131809101e205bc9bd426f81e2010479c42478a9a091c745826f02ba056c78687631ee909be01c8d39038603c41a3874500ea1bcc37a93c50e02027c13786910f121c9c78687631eea042c4199197030d1c9e05183f585ce0c72123c2a103f2091c01c90d2848f33ac3928e3d048e05cc7644247854203c404781c319d61c9471e87631c9a042c1fa803f1d6a056c9f08e71048e152c110825f272d091e15080f1011e070c726810b07ea00fc75a8ceb02b635d4766824726ae103476393171d750fd60ad81f900ce01d4379929b25161fdc36c8839257e10dc1ce83f5279d15363938dd90a9a05548678f7525d6006c8fd50cf82aa055c7868dff809e47ea2a6c7271bb24adc74589af036a013c9cb825f04da153482847278e4e433c01b8dff25aa43b26ffd0cf006e05540ab90fd1b12367c0228dff240604d287ec03725a9433e0aa81f90542434c6c490cf27823932867c2a103f2434c0ab8e3d009e4b52854c0cd0e83032c1b6472781e21c9c3a0803721da42a486750ed9b1236b402087631b3d433e867876302de39341319396a19f06d479b80411c9a05a44d747418e4e07e415090d31b1239340b48763036a26ba393c1f901e20a8403390cf006e1d0439390a981f6344c85450d59d76157c76650a981f60a8486a90a900824abc78050a99c7a01249298eb48e83042c04780f11b12098c8c1824a8e4f00dc0fc808f01e242a40b7874105221c9c4e1474182de1d02854c1b51e6e010485450d584c2010c0238e3ca19f07e404780f10542434c6c490cf03f2013c0b790d51ce21d0618583790e82097c2a650d58426098414889c2a1a703c479c50cf83f203c415081b51e7242a64d781751d913ce613193109af73ef4418900a9a533f24694907e809701f479c804b21063f6485b8de1202635ec87c50798066088a83bd1ed21e53ffe39881eb1f5f0bd43b68fa98f2a0df26bdc0f71a3603b40e1808f054e07e40338095068e35ec03a86f30dea4f1494592e50fee1c5494692bf049e10dc17586571f523df4182806d03ba1d8c3bc80e31e1e1f741628105025643f436c818908d6110c24c4fa9811e34de0858d369af703dc15381f900ce00dc01f90ed0162097c12588290ea24b042ac92d7266613b49ab83eb21e534de15381f900ce01d4379928b0fee1b649ec92be9a3705740ad8f0f0ec63df2187c1450aea1b8a025cf3900fa012c83f8fd11bb20a8404780ef1a363c343b18f750396042c80590d31af6414402a82251a6e099441090d502e60c3a6bdc15b00ce07d49aa803d249e1bcc37a86dd086e4a6c945839d028a08c41f9855927ae433a68dc0ef1fa2023c1508067068e041401d900b038605740b186f30dea1be49e287f70e2a1cdc0518189025607b4173831d08d2131c3c387e309312086147828d0d49089607b81b3015d012e11280f727da3ce403e834727d2012c6da88211dd201543b18f53038a0ffa025c22527d24fb403e804b1a3601540e180f707ff0ffc07880f703f2019c14f809104964b049998d77886e11726bac1c301e207e4033829f0122092c9d688290ea24b047d78559254a4ccc0858839086e0fd420291709a37346c0aa93f29a3703dc68d80571aea0ffc7ff88290cfe15642d74d759a36015c07b93f11af50e261c486a4844b3fc483c93e927da01f40258225248605cc8c0478f875a47b2112d2430ec63cf411292428a9b08842ed93d2844b1d8c8b6825f27c201540e180e503f20a7c6ba8d7720ee3ea4085878f036206cc9f78247062e01d4854803f0d4a455c2a6822507b300cc1ec5079a0f24fb479c807d068e4fa49d38db510423ba40b98ff2a74f41e49f4815527da012c9d3805500ae346a9d3c15507fe45b60e180f103f2019c14f8091049620a43a892c10ab24b5c9999357086e0fac202916ca48735dc3928f36a0f3)))) (q (q (ReplayFast.packedGroup 6 0x4bc4385827084d70434861804b1bb2052c85e80f904d60b7c07c82b90b8e1774170426b9fa2060c07c837920163ffc3a481691ee9060e03592b7107904360a5804b021a09bc0c1826b07d6396a1f8c0fd05bd0fae01c80750de63f840fc82a725ca092c12f82b7070e49e49f3426b83063f8407a82b7070e4c3c7e082b7054e4d34853418384d6073c0e181c1056e0a9c0fc809100ce0fac7359041007201d4379928b25ca4afc1278559062e060c1bb86d90d7e0e7482185651a6e40d21f5c26b012a073c0e183f1208201b4841903c84d73c040fc82a707d6092c3a0824f068e1a341638ea5203e35d413591bc8e8307e415383eb0496097c1278317056e0e1c3a082d89e030a9c78086f303f24b94125825f0df21cdc79c901f056e03d4947518180da07740714f399e021bcc15381f925ca092c12f80f5056e0e1c16c4f0181ea0adc9aa93bb070e4c24832426f84de3f9479c8f00a27700e403a4f01821a09bc025814b1e0244ec7f2517180b64efc40d513b9cb600e415381f907d601d412786f325164a341a487451f793c067f28f011e73071c7de4f019fca3ef415381f91e021bcc37c928b25ca1cdc946936b049d3c0607a935500ea3f0401b8707850a4d8c9e94401871a1a92137c10d0296012c20080f50e5a1c1c757902b220e358c1378d751e460de48a5817306151c1e39682a703f20c641f5824e88df4ad478044018e5a052c08682a703f20244033846f07d6093c18c8eaf007201d437986f90fee1cdc21b902b227607b21f5c2a70122019c3a892c125ae4b6c999807526ae4afc21b803f00720fac2ac8eb508023aea237c04b0296043479c82a70e0e40ac6b1846f08d63c8a867d23906f911be15381f90122019c082803b00ea4fbc37986f50df20c6c9e2928b0db21c5439b8189251a4afc28d81ed08de195c86793e28e0f097c14290a720d111ae02a80b0821b052c025810d08d61c1c6da516d8bf21b02383c0f9056e1c1c16f51279fc243e607c8ce68e0f0e1c7f0446b854e07e423580cb01f237040e1870721bb36b46f687631a26367c18b810527dd1c1e0e182b7054e07e408593ef062e0db41c38dec88d711ac38350a58ec6344c6cf8317049e1d4c94880a31b811c1e1268dec87570eac16c446b8e0e11aa7d8c16925d63d9e00d92888e0f0a9c0fc8707008602148324f27a5364a02388c5210a9d1c1e15b838719ce0b6412f824b268a1c1c04f8041008a3c9c9298f3688d70a9c0fc846b0e2239ac0e1880b1c7a04149f783171d4a344e0ee82b7070e0db2388c1dd00d60adc15381f90122019c04a90f301c610dc80f81c325ea1c3c9a2873703d64d3c125446b854e07e403383f10e223934752810b056e02441c382d904be092c9f7846b062e434c7654ce7809e344a388c3f1049a3e3404a806b056e0a9c0fc809100ce042c9f783170e220784894846b26e6092a388c2a70122019c80f80e324fe0db2235c7532522042c7d8818887e3070c0e58f5e8757097c125410d8096043407c80fd1c2104360a582a7009604347f28db50e22396c1d58f5300863f048fe81691fc10eae3888e5b1f7a071c68482a703f2024403382ff19ce3ba4020883f02061c6c39085750dc61c0438a92c124d61c3c9d780a1025608dc13583c508d6146c1f883ab0f41339e17f87111cb6339c7e091fd02de3f82673c2a703f2099c961824a8e23339c7de82ff0e22019c41f872124d64a32673cf5321e63f82388cee920fe3f82086c14b054e07e40488067009643743968f6719ce37e46e08319080e4a64388824f021a09ac0f6875325824a449998835214a4f427b3c2a700863d9c83491fd21f2441a7b3c2a7008607e495a93491ece202c78c8f0102d247f27b3cee11ece47f40b78f8ca1fb0ae416c50ed85720b7286ec14b054e07e4048806700961cb486e8df91b12370418c9349012a1c441278dad03da1d4c960806d09ea4a4499993d1086e12542638e1503be47cc0718e090572110470b50dd829607e486e814b009643b4883806b107a43e60ba914aa1db07e42039349020a43b4879880b1e3143ce0358169107943b6770907f1f194376757840726920414726880b1c79428e88381f9080e041478c507f80d605bc41e472d839a070c815414b8096052c07e90a28297012c876814a836f0aac3d4414b8296374c86e8e7d01ce00e483f8fc90096425c1548319039a1cb438886ff013e097c85180fd200e06dc0f6837909ea4d0416c50dd809603d486e90ed856e4ce484550dd9f9241fc80390970552052c6e980ed063206dc1bc81c30e2207b402580f5011e43749a5904ca1bb13d403181f7049e4b04999843708c2428a869c1e106d9433e03187f7214e131c13491ba9e731cb4379807500060014203472d86320aa49e292e50e5a003c127472d863207340c3414b9f92012c79c9007211639f407480f920fe052c84b824d870e42da0a5c2a90296010c784904d02de47f20a5c10505520c640e692b5030e07cc0fb872d209a4d14028814b049942de15b82de9e73012c79c908a86c30d840715083856e07849d54d2983c234a283bc1f704964cac10c505b8c02404e29385c8836f070c0db4fffa51226bc02781b49e7301ac9c0883c810f177414c404b8096021c86e4f0f821e054a040c1dd00da0202764c14d1bc300c48f64d7b83da) (ReplayFast.packedGroup 6 0x39408680ed01ce40f4735901f1f7a07e40aa80ad030a4c047af41858dee0eac81540ad9f7a05540c28ef3256a40ac9758d13003604648fb8335067a02b2086c04300f60554025810d1b6a3ef403580e9107a396a086c04300fa01ec025810d049a09bc6f6804301ca1cac03d426f816a039415381f902aa43e46e080e903ce362402a8d3904de36b43b1810f1bf20c6412787530f1a0d64353814d01ba037c0ef8e150d52416c70b426fa1f21bdc1d58df8849b0a9c0fc826f049a03940aa9289009a3822126c15500d6039441e824d0e910436021807b02aa012c7638e1100d620f2021c07b02aa010c0868fbd02ba056c77493011ea50d7606582dc821b010c03e807b02aa012c20386df021a4cec15b83ef02b60e2c7c6410d809601ec03e80430dbe101c0aa835d021911be07e82dc821b043498081e2821b0554963872d01fa07e4033846f1aee04321aec72d009601ec03e80430dbe101c6a981df08de0d740ad81df1f56140c0fc82a701ba0fc418c824f0ea61e34948837906b21a9c274849527a11c76297871c9aa7055496384490e5a0a9c0fc846f0632093c3a9929106ba056c7d5850327a2271624a84ea8ea31124278435d83f20a9c18c824f0ea61e347af810b05fe3eb481f835d092a140c94e46df880e1d3c79e903c88df40ac0ad8f98880f019c0fc82a7080e4c4c3a844078ea206140aa8379070e1cb42378319021a101c12781df0ea64a443c683590dbe1cb479d84d327a11d4678c815d203d1b7e082815d1f5a134c820446f9e4605748154407a29205320c2c1851ebe0574770418582b2056c779404380fa0a9c0fc807b009606146da8dc104de37b46da8e1101fa010c1268df88087384407e82a70086070c0fc806702aa0c6408686f7049e36b43a9810f0f1a101c2378d8926e64a62237c2a7021e101c036843701fa025469c80e303be38542218e1720b61a9c958440781ba0532021c05500b636240218dc884df37040e18d9f02ae4374137418580fa0a9c03d804b030a449c36f418582aa03e498e815523fa0a9c0fc846f02aa47f407c806b107a061412684068e57055498e46df82aa47f47de8ee91f82055c7a98fe121e6010c72d446f8e563a940219064880f3abc0219068830b101c2378105008638f203ec07b02aa01f46e9900702ba056c78493011edd060e1dc83b70c7d01f6025807d21f2422a086c09105520c64973407d809601ec0aa91fd209a07dc07c8fc91e120414803815721163dbc2038fb1212d01ee086807b00fa3764076900a829749c4118407d80f60434025900b01d23a2c0c190bc80f7043403e80ed1f7a043403e80e701da39ac086807d01da012c36f807b021a01f4076814b03f202dc8158319049e1d4495281851ebe043c80f8165278e06c419989c480f7043403e804b00f603b436fd03d07df407c1d5c2b707170e1c1f8426ba6ce0f5a03dc10d00fa03b40a581f9016602dc033902b1de640f418c81050076093c3a892d725b61b7c1ce807b257e0f9c2ac9035044b111c9eb407d821a01f46da83ef1cb603a47de407d821a052c025807d04d608946ba90f91c11089613582251bda0adc1c383f11c210896072880b01ca02dc83f80b5224a41fc02a82251a720e2c035809521060adc0fc8f8d2252042c9f7831706da037c1d592a525b6051495f84830ab2101488c438b870a0e2c6a986a49a730a2c058426b9a7209ac7044ec7a07a03a47634e099d4a03a480f4d3987de367c6f680b7016a02cc08281f927de0c5c15b8067070e42949878dad1b92011c1b680df03c2385469c92a50dbe05141ce848323da382269cc0b701ca0eae3a883aa87df039402691ce84d70adc072933880fb04340a5804b07de09ac69c807d1aeb36240748dc080fb43e403e426b87de052c08680b7009635d46f6875b04d535d683f910700fb03949a4807c87df052c0fc810d009609bc3a483ef21451d263a48105080e34e675780e920551d2677980e91c790fbe03590f3107a05d48a581f926924f6c203426f9bf24ad46cf426b83f237e46d68319030a4bdc127410d8296012c086826b04de0fbc85e470788d212621f7c3471fa234e416387071e1a1d8c7ba81cb0e923a2c01c80750dea1c0404f80a10bb20fbc80547499e1a1d8c7ba810b03960e1c15b930f20a24d5437986f925364f1439b8145030e062418b836d03c2435c805870b898a07b2383cfd1007601d437993c50e163dd493282fd0e0d1c2e689900b062e028a383c03b00ea1be439b86f3278a4a6c0828347039605140c38189063a1e1c3f1900b232a07b2137c10d217a04340a5826b04de012a1f5c16d267d09be7e890c3039a0ab493a8f7507d63a2c01c80750dea1c0404f80a104be17641378f0d02ca043c0a6900b01ba032c9b68d7484df01d437993c5055a073416381050e0e061c1a4874104dd0fae86182ad1fa2073493a8f7501ea0fac3858f0d02ca26bc4e381b1066627141a48741269641423a0c1f526aa49c4117470b855a0734082803b00ea1bcc9e2928b030e1c1c1a4822f03e607d49ba90508e0f49dc80543eb81ea0de48058745006e00f4383905084d704347e8804b1bb209ac85e82b701f20e1c7d890f903060b647ba8f0d1d16097c0e5810b0082402c04f87030dfe1c149c292a5278a1cdc0f08145031207b426290d684df)) (q (ReplayFast.packedGroup 6 0x23b406a80d109d6119c478894b0b1e035406884eb0d1a1314266899b0d8217842e993ec91e3196417593ef012a3aa44b088f121212586233868d018e026c04c84871ef21f54131881d1f06145c87685ca91e3034c06880c701320bfc85f910d04c60ddc87190ed0d8123b606988df80564a4a440c68d0136025ca0f84b50986220447888df11da4c1a440c88512ba1a34440494b92961a344ae8961284b0f249d6541f91ea1a8c36980d3018e507a440d0351101508e178863ea8430354068809b012e18d432d84f109712206233847911020f2443e541f85ba0e6aa0ec3770729506e8d386aca80f1f3c23c495d8bb22572a01c6010b95241e27586c691af235c346890727eb193433488250ba6201a488c5e10d59241e4888807104a19a4325890692ab12eca0148f5a80e233c4aa88a527ea235e46b887491db026c04c88f491c71dd4417866891af235c326834111c619a441287c9012a025c0dd81b5097a048ca0088ec91eb175403d88f4a7eb2284015941b10e64fd46a9940ea8370cfc04a80990bbe0a64109864d283350243345417812a026414b82910bbe4fa2a0ac53b28271fb43b8541185ca0bdaa07c095012e06d24aac95511494f1e1a093c692ab2554439540d86a6142aa05c76d05e9478e8f192f0a81320943b692f0a807026c04b84dd0969259e2c7855092bb026c04c85d712cd25561a08095012e06d40dd8123097a4bcc3b987750f9e500c4aa940112b9500e3469402a80f0c249fb8872a80b4fe4a0054038bb21a42a00c46908f548ae32c922aa7ff1dcc3e7847aa7fb11ec9fdc2f727f31dd43e853f7812a00a400c8097026a06d29fac34127e7025404c809705321a7c0dd53f1803200ac10f53ef81a200a40a953ed8f421bac305478d867e025400c8099005647c43c68298902b20543d053eb8f421fb429c4d138872344a9f4c0190056088a9f1c7a10dd6183a4b3c07b12cd4f863468806a7b319349ec521fa43e21229edc5d1106d4f4e9e98304a7b30c1433493d38dde20ba488c09b0132175c48853d185ce48b29e7c4c90935244603d8910a78f025404b84bf03754efe376847a9013202442453af81a6031c16e523fa47e1b929d6d03508f14e9e351839aa72f199441293918ff6201c30e853aa70b20bc3325381856a4d8a9bdc05901614dd65898afd07962bb29b6c20d041e18fa9b5c091053e4bd29b1c1ff04754d3e1328343015d4d3627880cb08bd4d2e21c83a507fa4e4420e534981fa117a9a2c06703ea1b6299dc43d074a15941fe532d8216490a995c09308761fda989c2ad03aa1ea2988c0f504f202c2987c1d9065a0672985c64f0d594c2622a8404a5ef0acc16e52ed888e1172973c2b304ee4b66100825ca1bb173c86e48439086208a961c46909354ade982919ea56b0b3c8de52b38c1a4ac6375882aa54f4be424d52a3884a172a94ec30b0d094a6624b8418a51f15fc11d5281856e0db293fd32d013d49e63fa8836a4ef026415e80e2a4e3040c0858e28a4cb04748d5524380ca4a8a905c6cd0d81480e14f81f704c2092a8fec1d723e7045c0a943df889a0f7a0a3c1c5254e051a8edc1d9065a0af41b65183865a46fa8a5c4f70fe21fcc3e4882708fe11ec20486190cc945261a38243065d44a614582e181ea02c216dc2e1019a0b6a893d2190f2d446622e8510a20f0e6c0ee93a2a1e343c41cd50f389161a1a878d0830a29437628c853aa1af146431450a788ce429a85ec7f51095429e357847b0f962122852c48b214712fc28750978da61a9209cc111033904ce09c801b026541fe1a38394a0d30af41ba506581ee117a828c3090d090f7e1da93d687ab0f5400f83dea09b1e843758612a0870164820c3af07ad40fe172877505e940d63e78836a0571f243fd85390c4611e280fc3d10865128626884a0a017119c3e48478a00f0d341904fff8ba21b926f6c5d11bd93f062f086aa9f630b941a883049f5b18e42a8854f00be0ec41eb4fab8f0648649794f9984ae47da7c6c5210b853d7e25e8f5e9eeb1f242668f6f8fe213da7afc19709653d4e264849c9e7b1f3c41686689e77023c0498dc108d248fc3ef43238c4e0c8a79cc6470cd13c8e15e83729e3320943344f0d83d213f2784c5d108613c06292852300693bce31a84b09dd30cec3524ee1a6160dfa139c2cf04e53b1e12b85c49d4b05cc0dc4e178d2218543344e15906a0b9c96683229c23095c1974e098f861f826fcc2e7064537b6049808d0861376698286689ba71af41984dc9904e19a26e0c469093d36d615e832d25d936b603387ad257249ac6cfc7a9001608c26c4c093087a1fda6bbc01b043d1cce0f58733013d35d602c80ae9aa7016c1114d13874a103441ec3f9273601e23d5c065090621043d581489063010403280e9013e20fc94d86fe8f1b190c11147538a4e170a1abc2a306f64bd41cc83568e9303ac214804525651cb625f81be8e5700fc20583f9273601da37bd0f7081643c236fcecf0aca3aea289c04d015d1436255878a880f144c34a850c87df0adc16e438b813e1ccc0f6435981f2014c8e740ad86f6071c3a2407b8bb620c2025c19d0342047c2584043809601ec0aa8043015a3764805815d02b63c349808f7484df0b74126c0e108b906163798078821b015409a40ad82aa01f607c8088808701ec025807d0086) (q (ReplayFast.packedGroup 6 0x13d4a3f548188123802a3fd47f0fe6162c06d80c900d611842498e18a8ff162c06d80c900d651fc2308deea8ff05cc2c5806b01b603242308e18a8fb147c2a8547b8b6216bc28f8554a8e7036406485b10bbe0b72955c08f2555232e1a083148b17162c2c788cb08c619aaa09c7b90e8549d6156927491971fcc46548b180da3ecc0ad90448b1722c4a3980db019201c42c5941308c245caa09c7f32825162e20688b128e61fcc06d80c9282611848c345878b1618cc2c348b181b6032403888b108c23cba458c7f3116151e601c9262a8ef3e240ad901aa8eb3e440ad9022a8e7036c064945128e31184896546fa236452e20591129163232c8a588b0a8b7152ca2d546380e201b47ae81591de1515e19582f0a8ab191c355414785fe0ab40a354518fe61232a09c17309254cb60e5932ca817502c4125247842e175c29f483d8026001441e51b58cb646d28c6c33d28c545fe2339246a2fb0fb478b50b3838a1fda4bfc06d00d625fa7d7c5df23e136ae2ef86a4935b049c23f499f85ca3eba395c39f0e551fce6d587f3135a267a858d0dd28260bd24cfc99f21421b2c34080db01ae0324038806f00da01ac013801708c238647d990ab22e6227445582ff081645348ad82f323121594a2b83daa143036c06b84f0a04b3da46e6815b2001267e06d80d7133d26b64d6830928a222d26d5c7f31b553d5e1f89102935b1fcc4d691349b57036c0648461230926b606d80d7135a1b2c27849ad81b6035c342899f8cb613c24bfc94112fe3664036806b1313055c6d5497f80da25044a3c06b1b7925064a0815b02ba3b724a0ceed02b23d5a496c2370e3e0522493cdaf02ae3682489c023002e04d2481c15b2049231646290b12142156c85948c5918a45f42ae917e918b157c2b2918c8fe71fcc33f890301b6035c27894548fe7231433b87f2918b251c49388c51225249e481894701ae036c27880d928e6249c1ba910d128224b432b83ed12fd24b64a88351125925064a083511359251e038806f0cba0ffa493c0d71206036c27894730da62244322865d128e44344bf898907da26b41a9946f124d262606b890301b613c488686d312a20d4ca37891692ff035c06d84f100de26344bf898909ee1fbc8d386ab0aca156c8584947868e251c4cf83ed131a51c44bf499f935a51c44cf494792a251c44a3547380e2447aa38c64528d951be19c8394a8db4bfc919546b8bc61aaa97fd2ff109551a61a8881728cf0df4a32c79d1099518e25e8197037151863b682f68fa71f4c90b545d82b60574771545991820f6a485c0d901920b7a436c4bd0d492186436886107da219a481d45d0cb619fc3f948ff8bbe155a462c8fd1216240ca2c88fe918301c4037945e8fe701c403788bf116a22ac458846709ee1fc43f987c90fae481c92383cd118a2304a2fc51f0b11517606d865b019201c40138017236a118488d945d07b6515c45a83ed115551760358def00e2446c889840b1155516e00b802504455166233924709ee1f4e3e987eea8af16944625455a25e514e06d80c908c1514644e88591162486e233944f2436485aa27c127249151361508226800f001c118544b8c7218f41085449823a044c0dc5447897a06faa22c1f528870abc118544180a647eaa1fd1e927ad50f622a93d6a87717d42938582a8730ebc2125437854a03ac3d45435895646aaa19c209252550c624b818ca85f072c0858148a85b0ef431f542b895a4722a14c2a7046d509e02e83dca83f046c0a94139834e04e29a3c1cb0216055c9a3541d81e6473a9f7c5bb0c7d4b3e1a181bb0e5a04448d551ef937a049c53b50e380da01ac0bc50bf80de08ec01580e2a0270ce43524f838cbe1b027bcc6d523dd3aa630c861b27f93a1625f851093531a843498396934f0f3481544778c4611dc29e446b8d421a7c0dd846b0371266e3e28800932b15442a7805f208125f629082510b8925e63d087c3086925c6264849892d74b3c8c9496186a20dfa4a5c09b0132404a46bcdd1210e102c84448c391ae215c19f809b012a026403d85dd0b92230c14b82990b8e145c2e782c704261784306853b11eb1ff440948d791ea163c4a588d71122258446748d79296235c4b0c5971191235e46b88ce9297252c32e88cf12bb026c04c895c9297026c04c894b12bb167403d88c2929723d42c78891119d23c632e88918da61a0a446c76d05f1222609182f8910b1b9443ed21905e9052e0a5807889f7130c27d485790ae229243ac7c70fa6121a42bc8a110ea224447a86d5278e4fbc444809b005a006404c807b11ae2234342848b110a215c43e83db027e0f347c448d781aa034c04d80990c66197432d9402912321d49e388d7112123a61a386c290eb0354063845f10e922561368e8490eb23d446b887512d625e404d802d0032026403d89a907ba0f44889487590ea23c41a0868d11d225c44ae8095012e252c234889512f9252e04a8097106e1f3c0da812308f523c643a888891db14648db48818136025c25e84b490eb21d41a088f50da6035406880c71102196c47684eb0d8243b41cd48ed8682025404b8895897a06ea440c34111ea1b4c06980d1283921d645088f501aa034c068888109d621d432d837711da44341a9889491db23b44ca84cd133523b626284d1134d21d644288f51142220443a86d30d06) (ReplayFast.packedGroup 6 0x79c42c8131020605042009450828303b401d85750df201d206bc40b01b6035c0138023028212eca3f84bf09fe067c212902f22ba3f9c8ab8483092e4d1a0a0c48b09ea10344ab8141121600ec2f29014828305540a0489d922635aa0a0c3790076227445a81410e8a345482391792029255e206840b12ae51fc8af495781de055401d80750de6102c037806112ae516c42788b5213240bc1f482a12165255e077803b00ea1bcc945929b020601bca3f840b213240bc83682a1107207d41f68230917f11d431f48598262048c8718f490262056442c47178262048c4bf806b026201b4091817710b11b7639f82188803074c1e0c4830289050e0e9814287030b3c1c043a9a2a2103c8ba4283850622fa0f3c1e7026201c41d4901d0e2e40441e08f330516032400b80af00e2343c06d8401097e116c81b43c180e201b47ae810300de401409194630076018401380171cd2023407389570e06027c050825f117e3ff49aa81f50dea1b741e083d72059255e0388e6901ce048ca31803b273d251e0e892748e2f04c41d4871703cd21462e786908e2f01c40368f5d0206048ca31806f200a058c37986f50e2a1c04077803b00c204aca3f902d07920f0c05087171cd2402499b8ffd10a24d12472c3d7205d0ea61d383a903ce04c40ae807100de01b484e8fa321ea058c1509173109e239249ac1c50e890ea61d381e7026201c4037806d223642747d1810312160de41c383a9263d23960e2810302ba03b403086f30df24a6c3fb8737107207b427a84cb28a1232e37980748bcb07142f248bf802e344238bc09103f21b7234ec0e90141162e38b872883cf01ac03883a71c1504c606d80c9026211846d2806b1bde51fc6d281e705f90c060358dc285fb01c40358e0b051b520470d41e785fa162c0b993c9026336942c5813103ce01ac45f8d9283cf04c46d28946826336940358131074e37ba098cda50b1601c40358131117e3672098c3010986162c6d281e7051a04c20f3c023002e141c25f935b05f904c6180858b28fe3694098869d0d4a1424429848303cd214e036806b1b5d079ea3f8da50b161a741808d9502621a9436686d50cfa26344c589350d12191c334882b0dd6079a17ec06b1b41079e2d18853060210fc0e48da50b1601848c2895702e61744433860b03ce0bf234ec06b0046005c7818ce2851b1a4c34f83a70a2104c6036806b051a04c46c88db302e63d5c33f88ca851b01ac20488bf1b3504c624180d900d60094472828d0d3a369c6c781731eae42bc098833d1bce09746ef469d8d461a743508017004a19fc10f8f7906190a3600b8025051a087a472c4830d423c94350806b1b4e373c2ab81730262239410b89829b2b36942c5806f00d6374445f8d949b4b369401f91530b160c0488884f51de2072476f806d00e23e2c2f2c0ed0bc93b7e07684f500e201b445f85e51dbd3bc60388ef1117e4072888d45322a6162c038911b117e3cba7cdc2ff106517960ad85e500e93c9633f947a9b4b01c4a3f91532222162c792817300da3e6c6d2902ca57f147c2a7524d8906219a8a9d47f0816036c064806d22a611747ce5153a2a60c028c2c0db019201ac22e8da0a2f351cc200c90b071f0e3c20051638bc60d4498548b18eea0bea2c5c58b004e008c00b88b1097e0f5c09b91629163514c458516380e201ac6d18f3108163caa458c30100e245cc03691531f65162e180806b0b160e9c70c918500de01b48558fb321fe22c48b151658cca493417b5163887e01840e9848310a6000e07782a10fee490c379800300e9454e24188b48b170c04035858b1be201c488e806d00d63e44241817d28ea219a2c5c3010b160e3c4854f4ba2a6103c8bc4f43881610348b2458b8986143c4859453070e162c7a1843f00de01b4030904521563ecc8a680ed02b6120c42981468b17514c8c24505881a461a180c58b06023d2c95f840b22c61412098c023002e0d0c0985163a8fe458c280915aa8df07e411345058b160c047a58505074e145295fc301074e46160389172a28b0a9c95f50af8506206a7abc023002e04da282d0af0daa03647ab8505121643fa7abcf57230942be06d80c900de42bc8a2845d2309451636686d501b2035c0368505208a3ecc41982ff06ea4532857d0af0a0a42aa7a5c3011e930e9c7a1c06b1c31377e6ef826311c90e361c683f09dc7196c3404913804e005c32183da8603162c180806b12263b8c28188bf1be53cce06c80c905b93b8e489806b060222fc6f749138b160c04489840b077e01c477185031e653b8e0388023002e3c0ca3749138b160c047718503122605cca3f91129227244c1804f33917e447a781c17302693b8ea3f9117117f05cc489458b8b1622fa672c8250eda50421d4c2ff22890c0618080711e5e01c41808f3328a6140c798430181b60324180840d07523d247a28ce51e950ea62c588bf0602102c2c5806d07523d0c7718f291dea03b40e2945d28b63c0c2f293549e8701b403585031dca3bdc0bc8da582b621621d4cf43074f036c064845c860301ac6d2948506021fcc2498da2860301aca418da285fb159415787a925720ff400883a9074e4b4418082fd0cca18a4411548580d63694036817928a201ac03681792907140c6d0547f804e005c1eb458b81b6032403584f50b1651fc2308da0a8ff))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc31786a4a07f40fc34854b98c6a12caa5bc057015d52d617294b0a3e70b1c1494ea99d5247caa59c0f7015d52c610982f4a95f11cc0cd84b2a95b18dc804447d8ee61dd43e786910c3e11f2920c4cd248152ae81a847ea6e34dc4426494d929a1b12a54cbc706a232daa53d1f7065e07640cf54a5861a05daa51d1e50a75502e172940aa94319742c6549fa5e60bdc1728b948b37166c59c549d81be0dd2a4dc4cd1985526619f9096a92f1b2c914494f802e253aa4ac3511dc1524e3258dd8a9230af4a47c1d906e546de32a91b6a91b1f747b754318b9e50c2a45c031003e04d2a44c02f2355521e17282f8a90b049c17b54838c821b4435254818eda189c17a547f8ca60d44356484b8fc6212c355547b8d9e1b02917d22f07e951d634693d0a8e70d3497d922107e951ae23e94638f9e2002a2dc65f0b1951661de83af0a9d514e91886aca8a3168c33251f38cd220943b687c923e5510e313847aa86f084c1df8554a86b502c335524d86c64932a18c59d22f150a6412866aa83b169428f9222a7f314642c885cf27d54afe2d292bea79740d423e53c98c9e51aa911c65d0b05270609389c092e311a44b88647244548962348dc1244a11e29cfd02b10494d6e09389b4a21b1344886534f803e088a911d2230cc94d3631586a4a627367c0be530b85ae0a6a926c6cf2499425e32090969bf337e491792f09087210c33453058caa18a2975c3cd240d4b3e8f6858ca1af195486b4ce599ca467a770cee1233d4ab62f1930aa51f1a24403882525f549fe4128664a4f311fc92cd3f905f549362df86c6a453196c36251ffa6421ab28f9c47b0c4e0bda70ac68d1c29461634486471bb145e6982866a931713344c550b18b2242c28aec4bf259d0e2e074838aa2af05b40a7515381d64ab24bfc0e912fd45460469436a223019c98950e388924d323d5c1d30f55124e2ee84929e971034a404f439e863d2a86ec1cf286142ce07e92ec894311b4250424985520922857c439247921161558844908301a44204fe7897a3f9a84ec2b510b1214e0ed8852909f076c427469d80821a724bec5dd12f9411e2c890dca05b0b0c947501586a2205a179c1e105e5404607b934e9a7303dc69c483f80ca20fa804c33923fd3e362ed8f8c9a1f076c6874ee38d963b8a802c04d283914360ed850c9ffb1b2c9144f3f85763cfa7f3c19709693d760cb8f57896618f419a4f49811e02446fc4f3388ae3c9615f80e29e071a243d04ef18d121a2c4cc494d8c6e0cba3e0c21704e910c645785cd1de23c0c2ed84308ddb1bb48d24431812602344a683c908621f043e5920713093c3e2ee85db11e53c0e45785cd012602341e884330f821f0c3e584790c3e1e82778c8af0b9a024c04680910bba176c4708975042e09d43ae87c508613b7e2d285850b060b04229878f24b6154a734c3630d85389615a823e9c0b00bc00d82229bcf07fc11e4ddf8b9e14e26e7c63b0b1136e629085db0aa136be0ad92749b4b03bc0034d9f82a23c3c0bf483d84c207ba003c83d000d36760fc94289b371b343624d9580b604da60fc59d0b2e307a6c9c9411be1364607e84069a2b167c68a4d8f8b2e2bda282c5051c3135ee07c82de8a0b14148b94d6b95ea34562d18b3a9a230f441e68aea98f716442cf859d18f5227601c889c9a1f047ca1a4ce382d6484a4c6c1f5055a08ba289c0f30a2514ae29580349317191c92c86aa92ef0ddc1ba83390669255e2b8943c913b039c93f807490df047c25791aa90cf07648f948598ae608fa429c44f095a13ba3f9c11725d51c5e5028217143115a60ee83748927095c14943a78bc61ab4424877b100a0c0c3128568862b0d043678394851b1cec3a141e780a64a220a0c08923f6033c00f91ec8263175429c40d785ca46da030c5652885005e1d381e7002e51fc036885308163e7200bc1e7002e0a3420583a7205e124c42c871703ce0a34205840d002e0e9c8af867f113a01bc84c813102b2035c03081410fe643bc8ae947309fe0c52249c85903ce0a34098815901ae124a3f9c131051a05640f380d724990a3600b80d710b204c438b81e7051a055c248806b0cfe26342048dbe851b035c42c81e7051a124e3f98492851b005c06b88590e2e079c035895710de19fc14688670a06120c70284091c49255e06b88590cc6124200bc8590e2e255c00b486188d211e200bc0d710b21c5c0f38131131621840ac8027002e0f6c4bb88c10cee12424bbc06f00d626344bb855f1b7125de0938976931b01ac6e347f3a49a1fca4c5c13102ae218606b88590e2e079c0138017131619dca2c88609317035c248885893071aac8d4866892ff01046bd49578cfe035c248491383ea51321c7c5cf0a7d0c561c78314921749ac11848e5a4f213f245ac5031389035ea3f80d6909f12b40cf430188c2058e283816285fb0714078924281af0e9c06b41638a121a9206bc06b01ae22d40f38de310b21c5c098830102c60a8407882fd0cfe07140aa810300c2213c9e587350e624a943fb83e9028922d606b88590e2e0554098806b074e0c0417e81c50cfe51cc799890b28f6097c1bc82851b160104399c0e90e65058e037806b1ba9035e1d380d682830714076810302c60a8437992d725364a2c41c83ed07d2367a06bc13103ce1c5c42c80d708160554013801711ca) (ReplayFast.packedGroup 6 0x604195849d195f130c4a64ca78686163cae08c97865e3256171943493d7367c6c9911d222a44d4a868df08a17262c29085dd04ae17142e4845101360d0c28585698bf6038c1b595c88a17198c186858f0bc20d0c32186d71dd232241998347058a15a416f8297239e06cc246850b02f2364ca0589ea99130d0c0c781af01c60ae414b498b8a42177412b85c50b92026c32195c72142190cae382570a4217742e485c508a232d41a1809b082a17844c58425004e0ebcae583610a9e0ccc2c78181031e038c16a8297013a06bca4c8c8929da127c3f087c31e12323e64692a71945322666c8cc7192a337426686510ba248424c5c2570a4217742e485c508a2026c20a8643084a009c1d7854f04ae0d0c2ee8cb52b960d84199818f01c617dca7f858f05aa0a5c33288250fba02740c095c70bc2262c24f8dc108da329c7a98cae931753fc33288250f7e3c246478c97131632221b0c35f06c1428665a8343032e12f47ab833323e2428469455cb8bf60d8c07195c9831e0ccaae3c5dd097e3de265ac34301520b5c14b4c31979a33046188351196a3304ad58cacab8b12fc28a55c3832e12daae0c0cd01960dd2adfc2b706e956f61a8837cab6f0f44adb55bb842e2a6a75cceb920dd2f5e328865317ad50562369414a54f1944268846d254e1aaa828c6d109164142378c3510de24ab2adcc33d06d6063c19855b7879a31327d0c3d12b6d3e267c4867f1f4156de1e68c46ab6b3b8c8da95b389160c2aa76c46929d9549e1b49527065d14ae8a4837c8a5314a429547d98fb2121a421c6471085553e261954eab63192c3268bd0ab5f055418952f989924f3c97c8816a9b3175ca6c55adaa86201ca8785372851536610b9542a8371e7c37f4f198c9a3c62a0ac659027e536424d480fa82a3b8a3f4d41b101d135e38787e909ad56ae328846d09a24a9c9195047861646d23fec7fd208d52161729484ab53085c55454f3842e53caad3c6190935569609394438dca48b43e59442ab4719443298b4aab434054918d2312981491e10b924704ea1d7c401559f859e46643cc837cab3b23d4309559b857e3ff2893d23b224e0bdaaccc6cb1ffa115c91454d9a9b2121aacbc44f09d54f7603893dc910b085c442541585ea163ca0a54c396c2530c5d65595824e1e8aac9c2e521614a7632d929cab230f44a87558f8792456a9fdc12727f556360dc810d037549e60939278ab170b0ca195589824e535aac3c54f00be087a43ac46710e946a633491a90d591e66375879888b7037c22d4edf8a3e3b7aac2c5e10986531a483c0e1057e241aac1c1e913c1241e3678906ab03046c0a7557d859e55f23e9c7d309ed55fe32f86c2aafb4f8c8de957b8bc20d1c7fe5579859e2b6a6e4d4d92329204e6e488130c1555de1678adeaaeb0b3c40a53e3859e4f8aab9c7db09353dd67ba9206aae3123c8ea556fa46e2182ab6c6812ad70c2424755698fea2062ab3c0590379559626284f6a42f11b42629216aac70b8ca585561aa5e41a619a90690661557e167860caabb0b3c6a5555b805e00cc23a54c9824e5322aacc88d108d0b3616682c90e1d555e55082cf15c1555606784f08d63201c42386b0aaa70f249035551898613daaa7c5e10d81553609394008f470b9491643d38db21e8c1e9554b8a3e154a961c4c30d893cf61e48f3d10c1118e2318668a37346e49615549803a00cc1eb554787924892aa2c6192759550e70b877505ea188430d8dd8a79f11a49e7519d88f21f443e78775105a46725e5c64d0c922f2a1d3c653074d5506114953f85ca1934181553d812e0084a99553baa5e0cbaa9ccf91211e37c487090231f36442aa7fc64729fd54de2278451298d54d622784f0aa670cc419980992a5d54c604b8099066554be17682ef006954b6326864b174552b6a56948caa570d8c1ca4e17905e385aa94c2cf06f94a76365929caa4f0afc36155258d261b0aa91c32f2a4316f431f526f825649bc0f6548d8d9e0d8c3625455898a52348ca52ff899a4bfca2a551f85c60bd2a33d4670d595476292851f287d546e2c485852a3311548f65517a8fe0d44a335515a9621552a89d1e1043d53e610b9397a9f24e5aa88c1230371543e34594deaa1b10fc395550b824606040dc53ef8d96196c91494c706564fbaa6cc7d70fbd531e36594c6a49b0ce492686cf29b154262ea8836aa0f175ca81549b8992526aa82c2171541540e10b903eaa03085c5534ccd89a2132466654ff8c92192c66854fd8c760cbaa7dc7550b0d53e630d9434a9ef03c448954f586a246f2a79d21929811ba63748664a9e3118c97d54ef86a2267aa76c46d1959501ea038800a9d71a8c25f819f066953a610b8a94a9cf06bc14c47ad8fd61eb2a72c12708f5466e3ba919aa9c717541e893aca9c30f3423c54df88d24eb278cc2e5103a3c62a6ec3d1205533262688cc89d53049c75454db8906390aa6cc3631299535e9fd847ea9ab1a7c349848b0a1d06660cc836b096618d436254d384260efc93c54d185ca195c31454cf83d22392a66c4cd09ed4ffe23393ff2821532e257863ea817502c8cf54bb867a065ca5d54c9a7f6513aa63c65b0d8110ce219899b0a7953162f0947ea987085ca60c2e505e93d7625e833d1eb950b61dd942c916322c434854bf8672425a16cc0fd05b152f60cb81baa977)) (q (ReplayFast.packedGroup 6 0x4c52881d10318814d8601a81932a654d7e26693069313473c0bc4941928236f44c48d98a16b09841be4c1d8d161a3460e505d84860fd2829c09701320cd2827c697037d225685a8895209d3bdea44825c9d37026c77b4e8d83c20cc2739ce7321723a6c133905c9ce739cc130826d1d1939ce739826320a54cbe1a6831e8ea31d4425a450b832a142a996c4f109694be615982b90b890c4e189910a88b7032c22d4cd98a42154466c92a780be153a101c63b0406561a920c1d7022e0532918c1d9235535de0178d769def0ebc01a4da39b623bdc6d1815b1dc947fe08181449b6347fc6d8815d1ec547fe0ab81591b890eee1dd842480e31484038476f8ede0bd27eec2c104753efe7ee837b1f7d3ec63298fb0a29f120c9965103984a0d245f35049a092453c1bd9102a35b102470651a9a9824cbc7d85133832212ca5fac64727a63ce24c5c98b17e942861a68b889eaf2b0456a834915d1367e64b935f1559364e08d863e99bb03340658372986330c48974cd98a42172499a8550998f01641324ca783be05f2038c0710b89325e1a88353158522ae00b88aa992b191c8d449838c8e260a001c06700052fd65fa8353175532261a6923326420c82618d1330d5244225f6c17103692f5e1a691ff06412e861a68351171d2e6e17893669733017409a49eb97da0d4c5d0498b86a20d345cc49798ef621224b8c4bf290525462e88c06929f044c08a863e922f191c5eb48c1824e4902339c4bd096111ee978834d245d0be6918947e80e3177429082f90aa2086c2a7805f0b920ebc038809b0686190c47e84bd08f61a9436b8673097a1484321865d118218fca2480348ce701c42ee85210b920be42a7855100be086c47e84bd075e11ec228809b0c02036406e8035032a19ca47ec3af0ad3114421242f98bba0be403885210bba1724228854b0ad24afc2b780270c8617741a186d70d4a14842e484bd084a00c410d83bb284515a629085dd0b921144300821d043601c429085dd0b92114404d80d9019a037415c82c3058a15a425e8423006a0654239867389e212ca2b4c5dd0a42172420a8027084a00c41dd821d0436163c32182f10c7e19142b486730cea473c0a995388ad3084c47e8b2d168615a455f8b350992568247ec665104a1db497894c117262e445cd8971171901c62ee807105f122362e88690911302a40dd481981c602a48ae450b88e612ca24ec5d1209910be2e8866685f30d0c14c829301524e92038c0270bba0d0c25f94830a421724228821304360874038854f075e109423d842f05f219142858569093a267c1a48351184912765f38bc1093a2e622b4cc2d18822fd42e8868923c5142e2b4850b26c2267a285cab10ba2142a2b4cad90ba215a224ec68d069a17448de447b88a2026c31a8473006a03644608600885f0d0c2ee82c7052e027429085c904be009c25f94830c86086c10e80710a9e0ebc1df830d042610542f0847b0ab217dc94982f90c8a1274304842f15a62c243468978885f142c2b494c10ee21dac3e191a7085e51fc585456995861a346ec450b95821a246ec449da12620a486042f9897e190c24e407188a2026c29082f90846142c31a8473006a01bc03880d9002e18044a7895111fa245c1a991ac8a17108c25f85210c8611ec2b7849d8c7e5124178447b897e114404d860101b200d433094490c7d0be622885210c86109401883bb05e218fc2b78660804f0d0c29085dd04ae17144c58027032e12f47ab82f30665009e44686430a42177412b85c50b92114421283bb075e153c2c785550426009c285809b082a17841a189eb0ad2331c06580a905c60a5c1638c310d2a0be440c82e3042610542f083430c2220443b687dd093a11ea40cc58f0776190c5938611102220643b687f509ee130c9f7847b911206d217cc2e304262cb464481b5024653b417c87730f9e11ec58b4c89865613ac4a64c3184261a940dd81bf0d9606040918b2d05f21dac3ed94ed093d27ae44685210bba095c2e285c908a210941d780270a1647244c5809b1862322495f848d13d5323e1a892f899130d0c3008e13019a322419949eb86860c345968b43191e0a5c15c8d7b23960b7c2ac80cb01ca57042778333035627aa647c343015206bc1998d29199a44d2618c88d1316190c29085dd04ae17142e48451084a0ebc2a78555003e0d0c35286d7257e19e433d8de70c02472c70980cd0666473c8fe9538911b190c29085dd04ae17142e48451084a0ebc2aa850b131610542f08343097e520c35286cd111a0a140dd8181165a2d0c9538c8f1862551c631488d9316142c2ee852104ae17242e28451084a0ebc2aa8643068612fca4186a5192e0b8c3668213004e026c14b80a9165a2d0c25f85e1157e194c44680e3031e0ccc0dc834702465564356488d8bc20b141998181254e2c8a285c98b0a42177412b85c50b9211441a18643084a0ebc2aa854f0426163c28584bf0d4a325c1718c95050a1cb4091866b111a209264ac2570a4217742e285c908a210941d7854f06861554109802701360a5c0548c94992f0d0c8fb832f031e4d4a64ac58f04ae0d0c64b80e3031e32548fb4c978b1e0b1464b450b8bba148412b85c90b8a114421283af0aaa262c2a7858f04260eec00f80270686190c2858ca70cd620943b6951f198f0cbc35d863e893b) (q (ReplayFast.packedGroup 6 0x3ec98e4c1386a242825e7cbcf18260d246194c1998322f641a48c34a80753a4571532d8bb209d24aec0f902ea0222010c95d004148868cf9221232d443625f8718a0a7519480a5035898a4c1a77ec6390b91373e06a80d10136025c996402181aa00b48f6802091bf40d492448d384ce098c77e48cf8672414a464c5dd129522f631b863b0b0522e62e992b4914b40640ad8f868753163c20683a88043233c6e788a510e6503c09188a11152008406880d5018e034c46f858f06160b9417b81730ed63b8c8d3877711a651fc90485e10aba161c46448a581a2034c6e78099012e163c8da837528061a0c31b9421066e034406a84f301a60dd445488a111a6229445e88b906924432a01c58f236a0354069809b01321a4c82dd05b0b8d373e461802101a2035406380d30b1e237c04c80972d1e0d8c4bb863b1b9e500a42bc0d301a2215c1b64dcf8c6e373aa10c09b012e18d4b489420ad2713c4b48c4bb096d500e06a80d301360264a01568f8132025c9cc568d8132025c19d8332a7330ce4199484190824e6486e56698cbe149cb34568b806600c4178566f8a3e59ba52aca59255a2952b44c33b04f20adc19a81d901c55a0e1a19682ad0f05d4a20419b8a4200c412b82ef1d8e01ec8fb845103361092b42c099013601ea057c2570676124c14c80f5015d54162288e1283f707d40fd82f4846707d411952c98c9a4b24a60507980be41e41ed499baa0a2cc229fc5d5086a266c29f46258c4a0bd2b41d5cd072d4e6e9cd95f2a9f3175ca7c47f98ff214e2b40c1f52cff0a84118567d8b9e14649f5567b8b9e174464556798bba59de29385c4a21f424c7ca82ff221d59d629385f30b8947ce1a4919706fa090c8f95673869259c634691bcacdf58442c648e986fa1784474527fa05649fab36d6670b19094e12991f6acd717849f656698be6160a1ecc01d07b1599e1609432accb1a2c37256638bbe154276fcffd1dbe531ab30c5f3298d5676ace853eacbf115c22787529d1b076c746565d8cbe17cc2c2565b81de03c46e1565980c603bc14f870eacaf1a7c35081baacab00cc0158025003a0cf4a9d5359a6b24d52b29c59d15155946a6390831ff91f6632887d92465593e02080e9013e176434e526f82060714937564d897612fc0cf564b8d3e1a8c14b54ff809a53fab24c05704c94876903846724390c761a982eb0639532ea658334909f177412b8333065e18ec08e884f0b91484602a8264987f044408a84b297e716442f1864f24212ea661f8bf306a62ea2ad3c44708091dfe8cb83490efd1aae26491a70fb6569c35556478d9e54f43625465a8ca25821ffc3ff0c0159168d8801f239d590eb208b3b0b222cfaa80d501167559062ce85971671544e028951291bf237c07147678e6e1d9ab1fcdf102b63e42b1ecde502b63e02b1dc039013d58e60858144ac6f0d040dd5635a6da0972b19c46f072158c69b691bea6b34d64169562f8cc616c27a8c1c71ea158b62af8006ac570ab43fb5629874a10e41fc5627807201dab12c64b1761588e06580df08b93b6e175831e9b53077c0a84d979db636a46cb56218122023c7294b9b806600c45cd561f82ae38d2b0ec0fb0111586e2ef854eac330d0c2ee8970ac2f167c53356158da21452b09c51f0b4a1542b08c20705764a4a986c0f92619583e02781349ecf05440a780cb1ecd58366d683f9001b0034b05c013044d294652881e91375582615c937d2395581e22184f6abd7176caf5560580ca019c1835603897613742595601858608faa30c12728c157fe34992beabfb16749cbc5cf272d20264049232abf7113c21255f9884612c274dc05f1d35402e8058f38a353194c8d455f7892e3f1a890c5650aba44826d2c2a11b49487e329921f102d1c36031870c9137026404a8291113557d601d810501da0624a448076a75303ec03581e1275157ce21c83a507ed57c608295ef83860622107c25d041e170a9e6c1d3279957b607b8445015e007c2124edb82ba056c76d55eb8a421712af4c7c90f614b0e1a392c28a670a9c134853320ed579e2938ec6abcb194490f86ae92d717444b54f938c7a0cc26e9c6370c6a065c7af833d1ba5240e7c989031be5578e19e8330abc3493425855df85ce0c7aaeec68d2925260e2f08982abb7102c8af55d9a3ca04c2aebd089090642426e3c15902ae371a0c2c03d268a06129dfd3bf0cc9575617583490605402e80588249c230cec70855d39d8e095ca7e4ec78bba3b1a8ffc15723fd46b636791acab8712f4ae155d18daa3a12249c33b0925429636890a4852b03a414a52298d9648a2285c4bd0a1530763448c1c828f019c0a3529f80ca4a7a1abc1c706ad4f9e15393e69dbf197476f51ff838a47faae7c7470df201d40028230ab9b0b5c16a80e2a6171b3425d930aab97017413553fba89e0b9c9fd52298cb61b041629228ab9348145cc45ff8cbe17fc361558780ba0f5aaacc4e30a21549e36182bf2a4e0ccc08e819eaa8f165c217553d86ce0d94071552b8d9a0d9436182b913514c2e26e8510a35b0ce4a954f4381524c2a710c097013612da701cf431c0646b471055398c6a18dc090550d867a034406983752a7953fe07980b08aaf155c2a8852307ad36a60ae81571b51522694386f48afb15f431f544986821cb29f7c4c30a1d4f4e0df81bb0222) (ReplayFast.packedGroup 6 0x38dc0ec81e11b5e38ac7148e4301da023c1c68e3b08de38d41d593171c6638e4150803f24c511be221843b1c8e49cc71e438d860238dc0ec8e29011e38ac07681e11c86077471392711b5e009471781c101ba10fc24184010006453c2ba8e33054e1be471893550e1238b2180c1e31c8a009471781c101be032c06e82ad0602389c0eb81df1c52390c715808f01da0e342378e3322ae4af4398883ca57b0094717806703824cac3fb8e3d088610fc7238e3b24e70ed44ab515786f20fc2237c38d1c5603b40e080df01960dec237883d83e213d4230446f871a0c047138e2b01da075c714808f03be390c0128e2f055a019c0e087310e6e1fdcae7843f0ab220f471d438d83c639140aa93031c810c06a7480251c5e0bfc15680df019603746748e2b01da3e6c3a08e331c6a38b4237838d1c820a1c180470984ee11ba0f1c1e3078303b471541e3a57a009471781c103c638ec2af840d2c1a0ab471b8daf078249cc9ab41e3804a38bc95e81c10eaa38f404981e30e1239047238daf1c6e4d4471395190062455c71a5351855a0bfc9508559261136be0ee8e2b02b6389a0f1c7551c7a36bc72192bd01be078c9a8878f1c71078e04980251c5e019c0e080df01961bcc37c92d725364f14995873722220a9c1508e3703ba07640f18e2b1c4e38a42309271092e13d40c6877f03e14d9629385bf0b094af605c8daf1c8610fc95e8e3a9b5f009471781c103be07847138daf1c6d4af621d969a9b5f36bc715483d88760f7c71e476981e238aa1e0c1c103ba07640f08e2724e20f04721424981de4d520f1c1dd03b238ac95e8e26804b0094b578d84804b009406e96db03c6009471580ed03ae38a40ee8e370196037403a86f30df64b943b492932c2207cc0ff8e311c5a20f412493731c65078e06e803d2d6d0096b578e2b1c4e3614076815b29b6391c9b281ff040e38b4718803d00ea1bcc37d929b0ed2009471b81e3107a4da2012c1c103b200949388144a9b7361438494daad5f032c06e9293003a5abc94453699c8a4da471947099c8205543848e4526074c0c71a56d7880a38ea384d6d102aa03743848e2f29d25b6471356d1888210f471d969b8eaa38f2384c2af038238ac0768709081a103c71d8e39262e38faa74c15b1c55536e06580dd252658440ff8e311c5a024415594db29d25b446c254dbac2238c4155809101ba4a4c0ff8e2d003a08fc0658e3529b64a240ba8e40a9b736140f1924f1c8a11042bb8e3aa6d3032c06e857321da0b7c120833f010d078e9b481e31c8e36140768e370382037403192fd1c5a00f4b0092932c2201d42bf81f31c621bcc96b8e3b05525afc972843f1c86076cb4d8e28a57b4af4714536983c6391c06e8e330b03361471b837b054603b492d8e2d007a4d641308e312346090471d85590b7e344c71e41e3adae361407681e31c52076cb728e4308864bf4716924f041758440488e30841309dc16e41e3adca07046c2808f03c638ec2ad844126d1078e09d818103c6023cb7280df0bc2361467493650066082c0ff82071c5a4f5c2c0924f041210f4a6d8e3cadcb03741558e31040e4a4aa74c1e11c5653a472156d1803a473aa6dc4a9254500961038e3103fe38b401580252dca15fcb6894db1c755b96019802b004a50f471d84831c86390469481e12d9e5af407f56e38afe50f2b70c29f2d9e38cab6fc1dd02a55b76b088e30adb70554b6cd293005e053ab6bc6071c655b56207936ba7ae0eb471c42bb8ab238fc15d8e31056a38cc1618e4700ca0a749b587eb0be2038406e86a70d52390c496d6c309e1003e0e8806505fe00243d492d125b6003c11b40098012002c496542f846e1c7ca1756d3ad9607c2b68d6d11b0a03ec71f56d18afe38ec2b98e4501ca00f420680790de64b94b6792031c65364e08c8d92ad9f03f471f56cd848e391ab65c15502b6053471356b989065ae2b49c1e10d7e16fcb4984f2ad93497471640118022004c0a2871f046101ae03580f901c55b1e13b82daad8b38fcb61c5031c815b060e382a30fed5afe04882a90f514e4e15082a71c664e4c71856bd88961afc28184f0ad57074c0e796aaad77098471856b982a6389aa6dcd2929b54ea621f93a91c855ade92d8e2cad6b1d5471d546f812251bab59ce3123b638a2b58c1c503865aaeb558e2687f3159422092b925b60fe40098060ad5f39040ba8e34a75310e471e8e3f01364ea2384c55d0e12052e000800b02955ab60a88e3502da3902b55d1fd1c515aa62b2839f08820ff2b53c325068646fab52c285198d5a8e1a180a9037d5a868ad840b1c3140361bd900cad3f2c64611c34d15912ea65d48c2306922f925f1cbe3187a0d246105103a2062e9c1a98bf0a2070d441a68b94972f2ea41a8834d172d262e4c59102ad3b467c5f152d381da4b4aa10c33b28410d161a286a4944f26c40938a26a26712f48995477a8ee37aa79bcf37085238fab4dc319049d5a6602f83dc826f015409b569780ba04dab4ac3af07b91c2615787088e17072c2ba92910e6e05143858188ad2309049c08298a9d3110c9274d5d8c820c346ae43f780220fdaa32c6812b661a0aa10d1f703b20cbaa07c3bb084a5a2c31f4a79937e049c53c44a583b612940d04dcf840608825c9c34d06a22e4a277c4ef1b9e038a850c1752c3930d608e819c9867)))) (q (q (ReplayFast.packedGroup 6 0x17840048e43002638a40118029004a024404988c71c6238f422784ad01c64ec42e0945a846b08e471780091c86004c7148de11c76009407082350122024c7188e3d057e12b472384f30b821594a2d88c6846b08e471794db1c4e019486e87a925b608d472382bf251a38c211acde11c7643742b28234847308e42c182b51c661da4a6d8e27058238dc0e882ba847b004c7148de11c76125425690af1c7901860118029004a039407184491c7d002601780091c5e4a5471b80091c5e5ab4719876929b6389c0e9802f047a0aec9494009a9b6389c00482ff06ea38da004c0611c66378471d835b1c8e15942b694db1c4e074c24190dd02021eac00492d086eb38ac0308e331bc238ec1ad8e470aca15b426180131c52536c71390dd0202009471a838723b60dd471894c7012215f40768d7b1b0915f60e984832b5e490a2b6cde11c76536c713810105660adc7188e3705fe1c7c9e64399a6e638da1adc18d1c56018471982b926d2536c71381d31bc238ec24190dd0202490c968815b2c3e0bfc6c2914f1c6d0186a6d8e2703a6378471d848321ba040400d876900c236141ad8e47031a4b54921435b8ed2536c71381d31bc238ec24190dd06af159400640618ed2536c71381d31bc238ec24190dd001a15947238061031b024404988451c610186a6d8e2721ba074c6f08e3b09060404a749242801b36b400683fc8027378471d94db1c4e019486e808f039615b4717857d1c660d6c3b485590026390c241843f0e261ebcb0583fc80270d5c71b80290afa38cc0308023004a004c72381811bc238ec018801b0d7e063421c87eb1c7906360098e4706ae38dc35f80290afa38cc0308023004a1da41cc80e329b6389c0e5808f00ca43740809333250e0ddc18b818d092a4ec21abc57d1c6615b471794db1c4e0bfc1ab457d8026391c0118029004a0ae41cc96cf01c50e6600993031c8d0d6e0098e47260638cc3b494db1c4e072c86e808f00ca20cc38987910ada38bc1ad8e3505fe38dc03080131c8e0604018801b004600a401288411c8615f41cc8de11c76536c7138483039600c435384d9092a125c2128e3c8afb378471d94db1c4e00940c080131c8e38cc030835b0ada38bc17f8e371c6a210472184830ed2072c86e808f00ca20cc389879126664a1c080857d0d4e136424b88458b7e38f22bec02506ee16fc18b857c908300a4011803100361afc1798377070654bc9a883349067536c713856d1c5e0d6c17f8e371c6601840098e470302378471d80310036008c0148025087e10e47218e3d0d7e1fae2df839986ee54bc4bb435b9c6601842b68e2f1bc238eca6d8e2706ae38dc1ad93a91b0a20cc715435b9c660d5c71b87690026391ca6d8e270396023c6f08e3b21ba04049688483048e390a1abc0610ed2004c723856d1c5e536c71381cb011e378471d806521ba008c01480250fd64ccc97a91eb06ae1ee41cc84831c62390c91e80e30b7e38f41d2841d092a4ec4353835b06f638aa3f5d4db1c4e008c0148025086e038c71f80fb1b0a3e6c71540618ed2004c723856d1c5e536c71381cb1bc238ec86e8101004a038416282bf1c6e38c417f83192d360d5c0c6843f092a390c2fd84f2802715b471794db1c4e072c6f08e3b21ba1594220801300c238cc3b4953905fe5adc71b4061802603846f08e3b0ada38bca6d8e270396040401282b3056e38c471b81f906320bfc8ab88451c8639043a192871c7e22d40c640139bc238ec2b68e2f0aca536c7138101004600a4012801301ca1da43d580e31c7e38cc17f8449088a38dc71a8e431c7a0e1c9f288408027378471d84410ada38bc2b294db1c4e072c047806521ba4bd4389926b0f5e54e43f58e332a4201846c28013000a0ff409f92628fd7536c713856d1c5e54e471a82ff1c6e378471d844103964374047806525ea1fac2b28025070e0dd435385f0aa73378471d844129b6389c0e590dd011e15b4717856525411eae6f08e3b29b6389c08080230052009407280e31c7e11242228e430f5638f22b6c56d0b0700bc11e456d805e4a5471b85831c8a15cc2b6953886af536c713808f00ca0c641ab8e2aaa73378471d8e470882536c71381cb011e019486e8101006200bcb568e330ed24a4cb08933301c238c49438319031a12549514583a9b637840c0858f0b060b0c11c4583aa7222f42c1863902415b6641d8e3ead6f0adc15e8e331c621da4a375083a9b6389c0118029004a420c07e8e37271a0bfc7174de19bc2111c71f422f80f2001411756af838a38aa0a5c14b25411c7e38f8d9cad5b0ad411c569b8e524b6c0fc82ff045d5a4e0128150ac1b05a494455218ed215944898e2d0e9a38faa6dc0252d5950be0e09393878236120e0c1c11c7d4dce1d58e34a47b10dc22a845708a238ec7218e3d092e48f29b4c0230052009407280e32607112c71f50dd853a00bc94993028afb437471e457b8af615f29a8c6bf2d2611cc27953039c5e008c977ce3f257b0abc723802508964e4a95dc6bb2a4149ce36086330b8549c60198402a2af0abc2418565285d1c261598708a29f0b1407c93389b5f0ae4977483d9c6207cc398c2ab049511be7128e2e871b49ac6ce4025804a38fa180ce35257639020f1c43f08de38ea012c0251b0a070671a90a11c8100960128e2f00ce07040f18e450602) (q (ReplayFast.packedGroup 6 0x8472285770449008e71f802300f3390c22496c508c1008e71f806d03823614011840d001a391cb5582a5074a10e40498769038236140318009004a1ea495c80792d720ff203cc2a50ed207046c280631b121bcc00480250ab24d8c71681e326a9008e21c80931c7e01bc03687690382361403c8e45001a391c15280230dc21c342ac803d26c638b2011c1c11b0a002401281d503a638dc7138023029a1bcc0aa935680f301b40e08d85004a0084071844b1c8e156c15296ab252d01b671f8e33216601b422e8e3e80db38ec03c806d01b238bc71f81c11b0a38ac076843701c2036c06a80630012009400693ab088a4af47238e431c7a072404987a925725ae499d40d9a7121a8c34f961125fa0a6203cce3b1c7e01b403c843701c2036c06a8e4503823614012800d07e24eac2228e4705ba390c71e833f01b200fc01e8e391c5a152c14390970b61036612f83f1045e38bc06c8e2d0e1220a471840d9a88a0a3406c422f874a08bc1fe87a7258247e4b08883c845f002401296b881b3097ca2281f50e86086496085310b621cc4a4c827b1c6101e603c8e2f01b24e9472385651c7642cc71f40d980f238bc2ac806d1c8a036487682dd1c8e0acc2b28e3b0b560f7c03d40d980da01e471782d501b238fa0c6c2190e7e1bea0a5c5e11f1903662ac8025001a391c2b28e3b088e20ec01693d680f31564712406d80da1564237806d004200942ae855f1c8e38ec15c93dc80db38d403c806d01b24ce2036c1c11b0a01bc717806d0782389c00480251c6e07440f1927480f3063472380210b1e07046c28025046a01e47178587055e08bc9c780e31c624e4c15b8091228a38dc96d928b0de608e49ab81552d26389c0e882ff2da2052a11cc1c11b0a103c71c8ceb2da244447214079804207046c28025271a08e471d92fd1c5a0f0403c4239856a008401296d8846b08d4237407983823614206803d086e00240128d1300f238f4379844f0f4a390cb5c83fa846b063472381c11b0a0094157822f271e38c49c9914525161bcc11a8e3b0882082211ac1c11b0a5b540e08d8500f200fc9b5422f855e00840e08d85004a038421b942f04125b6471d4209881a001a0c6c0210319078eb658e2a831b00940098e3e8293014499a40c18566082205cc2a50f5101862908554801b003407d8d8500c238cc7228e35017238bc1508e2b0ed2002401280c10ab215c471d8e410cfe16c40a48007081638e42a58e2d03ea08c494586f32d964d520a4c00903c6390c00783eb1c4d03061808e448173033442c400d8896391401280b900c238cc1508e451c6a38ac3b4844b00120094720867f08c216bc28185590ae2390c71d81e3039200342418e2702da053205cce2f058615cc85f40b5875a255a030c44b01fa1172011c2c12c2238c40118e3b0aee49c411d40298bba0a6a011d2e50046480cb644023887a1e7c1d2841b215e0d1c3db87a50b1e38cc71285590be20ff426886510ba2184c9079232802f0724995401381fa36ba007ce2b1b0a056c00780131c660e6405c80c300de38bc06c80c9086e33a417f87411c5a0b741418287238e117a007c017004a003c15c93aa802f00240158019005a026c0108e3d1c8a10e471d8571287d004e0ad80b901820024012806f1c5e3e6c00b8e3726ae0bcc37c83790e6e5b4c27a8012801f38ac6c28e33004638bc0148e3706f63614007815b0172030c2c0925b1c8a38b42b9935904825aea014c437004a1afc496402382b602e406080c3001200947cd8e3705e60de400984f52da6091c39b85592b9d004e35f843709e1003e16182c51c5e3e6c71b400999d2378471d80131c52047408f8009088210fc21c8e471c8638f471f85bb0c7e1ae4b6188528013004c71494db1c4e43740808023005200940048e43045e003c0308e47031a115c0718e3f277203ec7158e331b0a056c17e40619bc238ec11c8e2f0aca0024721800f00c208bca6d8e2721ba5abc006400f845e08e47178de11c76536c71390dd046a02d411e8e470aca003c71b82bd1c62451471f874b0f5e4cecb548e3d238238e205ac0e1045e08e471780091c86378471d94db1c4e040405a87691c7e38cc84182b9056605247238e310e4215941c6423d845e08e471794db1c4e437408082c5057e38dc71881d105fe4e7211ac22f047238bc0048e43002638a4a6d8e2721ba04042568e3d012608d411e8e47058a38dc0e89382847b004c71480091c8612b471e8495045e08e47178de11c7615949a5423581c208bc0048e4329b6389c08080b50ed238fc719908302921c6c3dc823c845f08e471780091c86378471d80251c8208bc3b480611c7e38cc070850321060ae415984eb1c8e38c42b28d9d282608f2117d4db1c4e5abc11c8e2f1bc238ec1178e37046a0adc15e82c51c6638c4723809103f21594a264235846a063415d8e46846b08e4717822f1c6e378471d80091c8608d41ad437584be0b6a1adc2391c5e004c71494db1c4e019486e802f28de089c71881f5065a460c8ed8e2d25ce097c1bc87611c6508d62ac85652d9908be6f08e3b29b6389c11c8e2f00ca437408082ff046a391c0c687a9253e4b5c96d815506ea0fb44c6822f06b638b21bad0dd04724a84717435ba5c2361211ac235047238bc6f08e3b21ba159495082bb9bc238ec11c8e2f0aca) (ReplayFast.packedGroup 6 0x28fc5188a58a1e34814b4b4a3186a628c2876c0e72275186e1a68689106a49b4966861b265d3d963469178947f0d341a48a3e9df33be46e38f64a1bb173c5824f879e2640640ab8f86a17f1bd403a4be3a2062f8a85dc1192dbd068e0d184b68d5f0d4c35750b386a6205a5ecc64d0c8e2f625f3c9170cb22f9a37ec1c30df942c62e9955e95ef149c57b50af8baa53723c8c1c30f21428e0f096bc909f0cec4274bf38b9e2fca841c0912cb13d0e1a08f42920f03744834d9d8c5a367263fc0fd18fd419636a90a2a0bf05c498e505581fa43f2827c5272cb940a60739626a04711148324e43805a390a38fc6cd0e3d1c462ed87109f370234b1041a583ae06927cbc0f71ae93d7e1b495269e4b0cf49b04e9d8d1656b2746c5d327c510ce2ea84329ceb19749674e478bae491a3e0c5d70f81241e1b289069c8b12eca754e4380325432291c5232a39066627381988b4312f4a5d459b8b42166a637cc5b18de13346334e418b86172422a8f249c7f088411182012c95092e256824a8f5f016c92246fd81d207b21fec1cb2c7108b603386fd07fa08b493146fd8f5e1bf403a4c3382de30ca71ec2632c7538ee02c96949c730cb406580cd24623bdc08896a29c6f076493b4e35ad4245ca6cec6330c760fea160c2c1047d164e28c85931b3912661e8927e884f11a441b950f0fc6109c24c4e33a73e19aa718c6492a8d38be28c80db0b22518c0984e2d899a51b2715c77b0605147640387f127da553c27b44ab8c7a18d4a4684ab20110f4e28c851d07a538a61cb82c71b59389e2f193ec9c3f164c2eb86668fd3178c3f44df78cba5074a2f93b728f936766ce92069bc317443054daf8daa12fc1a090f1048d36b69598664893711a4a00950b093536ae2e986e49b4b190c6d54d9da8c614e22cac5190b2a159a6c4c51524a605e26c2c217216122964528de89a2740a47cb815b1bed33a6046806301ce51e263fc44b08c130a65d180e309ce591a5d1c4e50bf251ea57bc5f30ea6172c2ee8f3e949f17242e1898d857e18023f4c7e90c1524d62f18230925b02449744911ad16060a47ec3630be63ff247ad0031eda056c6e848cb8a8e16aa45ac5190261216691c8302908b193433340618bb6018240ec68d05d62072378c6890de114ee3d086910fda1dd429d48418bae085c9c8453b8c4a14ea41ec5170c2e24442e2483b82da4902419c59f0b3a31fa3f5c4f3032e0dda3dbc15b1b191eae0e281ec8f4f056c49a479182ba57d23b4c127149d1d2e2b996008e3f197c27085fd0d81068e0ce81a303b612c2389c7130e3e2c1239fc09d04c62252398c18323d91c8616090d28e3f4dd438983c915e91c4e68893748e1b1b54809414984ee05221fec43f09060ff2384c65f0d891bee9ea86c48dc30d241a98c288b0711142124427884e4c1a2c0c43b253115f60dd8055037115b602d80570379137e372861d0a71129e19d82570336009ca53446f80aa52ca1fdc18308050fae5d08ba2878323f42e44399873216442cc8af487332bdc2cf8b38871b137c899435b82e230ca1abc32d1a1d0c062ee825706760a62179c3632b3104c61e8813085770d0c0dc428d8ba25092012c0251d3a39d41308e9085071a8c1ca424b83b6565a123c6d506820e5211ece1f1c461aa46fe423986820ce40ce42358a4e14842d342318b9e164428c860b11ea14e2117c0fd23a1082eb1f90228413177c2aa41e38bc257aa0eac34303260cd413f81b481b30cf406c41c18eea174c3484189863a207c125931b0311036e23383d108f103667af95c31d1a54d2064d1fd036902e62ee82570b9101e60aa8133128101be07880b880db0d041cb4025804a42ec133905e804b09b4131905480471a54827402183b206d2006c60108a21722001c0f504f24bda000c0031c5e000400696e12db9003e25e96a280130c2c186867f02f1000e006800101924bba000c001038201e400680ff000638f400496b48007536c71381c1087a10ec0014009a9b6389c0e08441087e38fc001c00f1c8d0006a6d8e2703823614a7494db1c4e5abc01180011c5e000c00680e503823614031806d24c5000e0068009004a0244049808f1c6238f47148207065a4c3c8c191ab094e5a8a000d4db1c4e07046c294e929b6389c0e08d8500de0de400086f90e6e38ac0e292d28003003407281c11b0a01d40108001000501be01194db1c4e01bcb57800380f238cca6d8e27001a039406781c11b0a018c3fb87a924c6000c37992db000a4d5c11883ed0ab25b5a03cd6cf001901be048808f2d65008ea6d8e27001a03940e08d851c6e0744715815b004649d4717402383823614011806d807a38b40ff800d019a4a4a011d4db1c4e38dc0e881c11b0a018c00680e50046002401281e324c5008ea6d8e271c6e082c71782ff113d003671f800d25da38ea006c00d00435ac4715400d801200940a98e3f00da008471782a1038236143b48e27004615640378e47001a082421f800e80df01b40108e2f1c4e38fc150876908820d5c24180788047389c03680211c5e0a840e08d850ed2018c0118e470aca11041ab88c7044e4a843fb8005027e232a011ce271c7e01b40108e2f03823614006855f081a231c6d29269001f003c72140219c7e093403780251c7e4aa471e8021004638ea010ce3f00de009422380e3005a))) (q (ReplayFast.packedGroup 6 0x199a530c0f708b91ad615e83d50d6a1a6435085dd2c6a191432f865b239a1af4b218a6914c229745328a5b07a2298a534c3250372048c5348b611892541c5d64a69ac860c945348c6918a231ac7d0967c94d3590c1ea832514c629a46298b632a0e2eba534c46907a2290a531d16922b2125c7f54a43a77e31da35ac2bd07aa1ad412e820f041a1afc2f992bb0c82298a35ac34704860c9412a86b50c821b2c35296a71486296c1fa92cd241d1ad61ea86b50c5a170c35f85f314c7590c2d38d791a16360c6b7849718d23e8462846b584aa0d1c1218a630d6a1d4c1928a69188e31345fb8c431896312423482e70c9247aa534c3250ba220d496683f517fe2fe45fe8e9d1805298e19286a52d4e489c5328a5f0b9e524a526c33b2671288e12b94fd01711c2697c9330864b0c943448afa864b29a4365864119fa4ecc9ee84c309ba3a942ed83251ffa17849f2884f0e12298c526868f14460b3c27b95690c1d4f9619e886ca77320448584ea59d4a4f7467e84dd14ba0f5422c8a652772296a752ccfd27ba13749d9833d097a065c22c8ea51af94f8e7fe85b706653a962478ea51aad4f7667e8a6927661b2c2d08a0c84630f4411853cb8be63e34af58cf98eaa59ba534ccf914d24f62192c5db0c861adc35f8f8d2bd6128c1924cf9891a29a667c85210bb633f426e86cd09764f345348d9b0c6a12c47f3c5af1329360662b95b718ed33e667c93dc9ab722ac96795f90069356625d93ca9aa312ec26e86390c6612c42dd881299f31c2467e86cd09ba4f3418696430b4e357a2d0cfe70b4216e47ae471d91561c72534c709061a4ecc1b58cfd0d1e35645348e170eea36049f18d5b091a12ec98594af02a633e452f84831aa21d548d88471096136069d98621231a048c17b4a699ab233f49d993e31b0229a47ae8fe7091a16fc40953e399fa137422c8d56a417181c1be4d81a76633f46e98a689ae70b3c54b4d678be6579a409c4dd24150c9619286a486d30da42fd86c287030e043cc90b08e131c2440984dd19fb1a2c5784813a76646b4409830908b2123c6be481390262be467e8af283c7090c0f14cfd8c2a199441687f52aa21c22636c6cf0cbe17cc3614813a7664f742c78ee32ad646b2384d3b306c61b3c384881318da4f5467e4c6da92e1a2c636859718d533f69d983630d9e525c3638709261252b48fe8339129a09042468d811ace34b46b98cfd09060bfc5d84813a766204c1b1949727bb12349ecc4591af9204e9d983630d9e1b1c2f094970c2a1a3c34593d5102631b29ead48d0c6a12ecaf053cd8be63e0a9e5c4dd253d4ee61e88d6ca76f177435253b38d1a2b123cdc79b09f94ea629385f30b8a1a4c7c153a58b563b8a8ddc68b23754e7e19681a0a56351442d192b11bc1364e6c9814ca73b149c2ee85cb1e7e52829c9c6d506820e6a9c8c4f71bc24e3626185e128f54e262ee85c49bbf518c6ef5383892a10929bac0b103694dce17294c8a16b0d2485a9196a6e306e480881b4a6d7173c6ec513b85ca44ea9b4c3430bbe25c29b1c6cd2afd12662ea84988ddb1bb490353618baa1464aec53598cba1a129abc52726ab17cca2d43d38a360f4a9a8c5190b2214e29a5c63d259e4d1e12d8334a6770174ab353398bba095c7cc83330c6218ec0f086a526a63b1a995ce1b2bb645d245ec6490c9a2af22c4c63b0c6e18f42c4958b11794c762e185c9057e58d276fc5f31dbd4c6e6d493c1292d11f623e82f70c42189c9e55303897611d2075cea701d6437a6b5c82f25f5345668a859d1ad5345668a8af89cdf098473752fd86da51ec1bb52f7881245ca97ac68d0ba2478a72dc08d0126396a977c63f25d312a422783ba865f0cec1974bd98c962f6296ac2cf14094b0e96184eaa5a718fc967c473259d4b4625f82baa59f11c401a52c389e61b3436152c183fe0144b089293058657ac9d952bd954e0b3c57352b380a2088a950c5d10c1e1784aa894c6822b04546ca4a3f8a4228fc527529f8d9a143a94ccd952d2e15527ddc68b2cf93d6605c84511d8d3d4602b8222984b1a243468c249e9b175470a41d1abe2522403a41cd8bba14bc12a85c4839707340e581c503a23eea0e6cf4d038607347ac4f4d9ea23d32799c33b04ae4e5266fc0991e6530d60ec832b186903be0778063054a11049314a31889611723b3c7671462292a664ccc919bd319626484c518c94a5ea048664a50f0d8c93fc339065d49d6344903ea27304b40da5121a272448484952718a5a108c2e548d391a6000287fd1890c0e43fa935d56106dd491e92381b4a4d306d40df84bd246101d601d80ed02ba01d2923d4470349491634f86930a293a26048808d1d11490e367836300d948f612b95ea9bcb4dc495646f78dee379291cd2072bd21042913c3431439483e2e8883490b321641bf52038b5e1c428f5c5cf11d9455e0ed81a0a29f489c7a95145a5f20fc289dc64d22c930166098c049dc3105476dc5f30ea513e63f8879503d248ec96184f885d70d24175919f1dc24f64412882f02ae072408191ff0f021e7495291971db60df439a8091053e4d1c07882fd098e07b2888d29b23fd440e04a8290a1fb0b141b943718d461a5c22383709383270453e4a59848659e2520c5cf0ba2302a51fc5f70ea51d9e5188a4085a7173c83b41f181e20b4c3b381f09463) (q (ReplayFast.packedGroup 6 0x206252dd63d202d290e01186fb00421b124d4d3bd052523f692081b88d371a6c601449bad161cc220bce8501c603dc396431983b206e2179caed05e60c6452d8417235a0c2424788fd27490bce18c8a5b06c6105ca4b8ffd0cb6190419c8cdf09c60bcc28685f327c64e9427f909685e70c6452d8363082e525c2718cdf09865a3c8d683091ffa0bcc32d8641067225c425f952b1352038c07a94492cae048ca45811108ea548c17182f70ed61dcc3ed87cf093611fc7d08c68882f2bb420b84590b62345424691868a1b14340cf82ef2a45105e57c8a431a2a105a532d065175a138c57b4a438632296c66f836306721b3c63b8c5f18d2119c32583970cd234544128a430f921f740918a65289212fc0018caf0935337e26e93d4975b12fc5d648ab91564d2a63ac8ab19bd31c645592d298d722ac96747af91561eba633c8ab24d5318e4558e4098c322ac71b4c5b915636ba614c8ab185114a6455852898a722ac9544c5191563a6a009c8ab0025313e4559688989b22acb414c4b91563c02277c8ab09dd311e4559646988b22acb284c43915654ea613c8ab2b993006455953c97fb22ac792436191560d8240cc8ab10312fee455952e97f322aca994bf791564e3a5d8c8ab24ed2d964558d2895ef22ac9d540e39156038a01ac8ab0069298e45591a094b72bb456b8a0d14b62ec457a85cf064a298c41b86e50f9e1fd490c94c3064a0f449fc8b652cc2130c57b4a6394b6190418c86cb17622bd42e785dd27ca359c1cc8aeb07a2298ca878c669763296c18c833d2c3225c42e683252afa2a5a5d7c71d1d8d23962e888e4975b1b3428a458d8eaa16325b2cc4b01b631825b1cef310252d862e893068973163c9f6404b809612d218ccaed15ea0c6425c84dd09860c942e786e50f96201c3f88aeb15ef036c27b8c5c89732bb418c8ac514b62bd457b8c450b9e0c943d087c3106a4b34a4b834707a24eb42328627063e060425c841523252bde19285cf0dca1f2c06d8aea94b7296c5764a67a75a18646ec4a5b94b6299c534c5cf064a313437287cb01b6318a533c3250b3a173c42286e50f962eb406d8bb094b731242e88c77064a296a531c3d10b9e40ac3f8881109ee56146f04a5f8916585252ec3472bbd296ea498c5e90031db41678fa88ff30d2445c469b8b3a2ffa20bc5cf064a21142e7962514d10ef604e81b486332bac57685d106320ef420b87f907a21a6c635935110021f3c06d8c5a8d371a6c3fcc5d106320ef420b818118d20c948dc84c3298e0e64b3544178cb61904b3085271a1e076c932863e877b27c4b21841716c50c6618c862f0c6a18e431e83bd0d961ad43fc96610be63b6c57b939d0306114c73a47f995d62bb42e8831908ca2bd41e887f918d6501c9a843bd877a27c62d887ac91db42bca1447adacd2413c8e48af6877b0c94b218a5b2c8617441de8d0a8d6b18d41dd92e922d90ef618c85d108ca2ff41e8832527590c6618c869f077a1ad42938edb23921eb235acaeb15da2bd41e885d10d6a31ac9a888010f9e481c62d46b595ea1a6e1e885d12a1d0ef618c869b0d2a1a7c1de865f0a4e17cc76d86c3239259b21dec3252c86296cb2183190ba2342c2d3964307aa2ff41e88a5f14ce12fc22c915e86330c6435a865b2a6e0ef23d6c6410cb617cca5096671ff90ef621283bd0c82503a35ac31923921eb46268c490b3a173c53486490d6a312a3d6c3192392105c35ac5b12cd1158e19f839a882f0c946bc96430ba20c9474e85d12b222ff218cc6b506360c6436584170ac6311c6218b610ba61c4c3d6456386361b2c20b83251af2158c57687f98ba20f443d6c32529bd158e2e8865b18a62d942b18c27064a20dc3fa87ad13e2414462f956518e11eb61929595176517c62d591b48b2717e4a634563864a55f220bc641064a17742e486a50a2e0d0c20b8c4717ee310c6248c4b188a11a42e782e70caa23b220bc41718d231447d08562882f174419284170b262fe462a8c4f241e0b9c23693048b270f442b1ca5f14cd105e1928bff18a631d462f846905ce46da18cc6b506360c943d69643063231345b08c4b0ba638c218cc31b07aa0c9418c8d788637149c2f985ca8633174419296430b4e2ff474e86a7064a11a41e890cd14c63fac8ac84170b260c6418d91410d7e172c8b585170a5a0aac3fc8d3722aa158c2f896288b270f446018c010b262fea3d6c3250bba3b6c2e396430f5a296e6268c49189619242e786668f5b0c946bc85d10b4e590c1ea8325175e3a741e890cd14c63fac35f91410632360a35ac6b51d4a1eb432086cb0cb63ff49b685fb0b6e16f412e86a50c7e0d0c1718a5b14ba299252fc32527f129761928a5f14ba299c907846721ad1eb635a8ea5064a33f43d68c4d16c2312462586491c3d1eb635a8cfd0f5a3a9632f85f32a4a3b6a3d6c5d1064a590c5fe87ad1d3b315c62a8e318c92199a3d6c3d11c6117c63d685f09c630c949fc91e7042e2d9a6c1cfbb180133f62ee8edb2c8633f45b1cc4d1892312c2e78b6299fb177476d832519fa35e66348c5118d63e849fc4cfd8bba3b6c6bc85d10b4e590c1ea8cfd17f935e61929227068638c45334cfd8bba3b6c1928cfd1a17315c5b18c5499fb17741e88d6f14c61a9435985c30a2e47940984bfd8ba22ebeb218c7718ea2d8e3248a69864a) (ReplayFast.packedGroup 6 0x303c60f84991811277e4f0940113bd40766e98197115618fa5aec5d30b9e2d723cdc1e90f35327e3728a67193d406e40386910f2a1e248f9413187a251ac0984ee7871a038a52dcbcf07d61bb44c547b78f6e40941368a5a9b673b9c6d98da697df14bc5f7437186e210126fecdfd227d329e1f6911c97d7329c9894b9f973e0d4c1a88bea973f2e2c1a68b9e97df1c745f7809921ad36f66de901d203538ae0cb84bd08e2108c25b4cbb81c2527223bc7a129564eb43f6847698330334067860097df1c742de85b301a6516a1f5c3eb18312e8632986ad1c5621221f5c3eb06a62e845f74cb78d124ca264fc6890d1632da642d18725ee456a611cc85193e32ea5e7cbcf13d7308c4f554638b3a23b264fc3c9079a327a642c3cb079a3212a2fc5d10b9e327a8a3c5a322f14076205901c9bfb37f4205914698371a2c3468c1aa64f4c9c66d41a38846068a3f4c64f0fd1516e29690d723d218020adcdf5204e056c7ca4b6f8ba617442e78b6ea8a3113ca3d5447a7164d22a1fcf8f22120bfc846469b87aa1a6aa1dc5150a1e03f477cc44908b93b9e77c815d02b63b9a79bc3df287a3e32736cf371e510f6e01883da8047008c93483968f6f393c3db8e6ca85f50bc5795431a2b6386420791869b8f1154a3d4db39b8e36caa17c4cd15f550a6b08874b2bd54d663699358a24750a42ae855f224550a6844855b2129003600685c4a6571d542b88f8c857f0afc12e525fa1ae472c006852d23d1435e2e285c701361c7234dc3a90d35427e8fc9295072d399e5998b1521ae2d026ebc0e701da399a637cc6f1bad426e45e866698e733241ca4c6fa136102c84f4461a5be116c92f846098cb4a3c58c4bb5976a31bc6328c72807700ec01c800087530ea499554258892143a137c0fd04dd485690a9130a297446c8a58deea1ff43fc8c354139a364c24a6353e3a7c64452a07cab3027e2c32a04c5a511e14f8e6f8840b223914e63d087ed079a14e431193ac86bb0e6c1ca93a3056e0d7291cc3c924714f7625e8da4a7ab4bc45c847fb86a64ab226fc665104a209c3fd84dea4fb12ec38c44fd8ba2378427e84f70c26581c15281c924f94efe04c809505314ef68028dd0a767084c96453aba00a0d6414d535b88da5342942c4ad03b64a124f6d2131bfe06fa3b4d35b0ed227b29d2c5d90792299a62cc2f318b14dd60a891fd2602032c9ba4e1f8d9a387a42bc36310ad4e7e19f888897cf192c5f34e3d81ce38f27a5c6371e954e3e36a95c4a6db07649cf4a5f897e297a511c33b1445396e0478e5a845b10fc11643c187821712931c06324c520263448808a6a31b44a32470b82161c2a627c095189d3d7e06e8f5e9bef16946fb534b881a58b20eac2ef03a91cfe163873ea68303c4b6040af8bba02ba8f1c68d23c533662ed8cd880e317740384c43aa62310a858c3c92aa621846614f4b8c7a3d2cb0148e9905e1e7441586eb059e23a48585339897e51240889636a60b524c55a52ff867a06fa84bc0cb212d4b4e349869705250b860cb9068850b0a1417052cfa7820e52664c17d19925b7a95bd57915354aa63268ab4a4ef165cb29526f8892112c97e526b8c9619345ea52518c0e3252664c17f021e05f2617d49b19912ea6326864917c12e5e97894c1172918c65cb8ba88b1318c42c44c0d985e0d246064f579b3e3d5a89bd137052530163318c049e97137461a8d9a8a1b076c28643a987523d2c70552159bde103488d51eb8c8e1ab28f3d40b155d47961a88afa94cf468453351cd97360f5a8dcc76b0eee48228dbd40b1581468630f8478834712ec0d14585a8223ec40ab94948a5314a42c2516d82e60e528b5c3431b4945a6a1e8d370d81457eaf5807b0bf21092863c05700b606fa85cc51f28be0eb4a8d500da18e403485c4b718ba617445b851598d1622e28aac4bf0daa48527bcc5df1ef145062cb8a1a9b1f03349a043898b46363a1c1c383071143f60ec90fca26f52dc14b42038c76080c2a850d79eea2c82853c467099a1f648538123027605da866c4bb0d4942be00d80b09993332466a5097868212f40c890178afa02c4b1b420f841e171a7f5c17b02fa3ea602791c29f4318e42584f6f8682511a7a8c0cb2aa9292e3468a4a9e4b0eb4a8c4f019f1e056c6f74ef385263d4414b4e9d803602ac9344e9b83c2038a720c5d12cc938de26d8421096131e62668f6f18f2201a718c68924a131e630192fe98ef0cecae94c059a2a301262ec311226d316e0ab926e98af36a47c84bff8846170a5dacc6f0992134462e4bb3827e57925c4c4c924d929a609f84d1243d20ce36a806c8d371a6c63b8a6918ad1a6e34d859d1066316c34dcbb30d3620cc1a98325180a4adc3018c9490670bcc1928c79176a20cc718469b864a2ffc5c4869b1c63173c4224c5b8b9e4a3a602cc5b0c9a30143324c5b864a50c45d94c49a78e316c832483385e620cc63c4c05904a0c946248806973b17d42fb80e28dc330143708b9c97d300f42f246e1980a1b845f44c138bea50ec2268752980b30141a48c13176916362c687529c3f138c2874daf868e5502126c0cd0499360eb1186fa989317442e78c489af3063c61343ef87de0e52694c0ff1801342e75391250852444a42bc857180133f691891ab09c6366a657c311073531a68d5963698bf13842718c0386ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec46c84a6786864f72519d4250a2922ae21788250cca1854aa2442f8f9246821e0d0af01cd0e3625f8341202d078e4a7929881cf12fc99c8c6881b3526c0f18061077e03640738c65004e0e3460e83c125f6191c41287c9085e2edc4308bba8adf1a2c3468b90871b198c6dc94290b5e07c6290953926a903661c680e70cc612f445580d903e245aa06cc0e703c60e3406c8061077e526c2b783eb00c20efc6dc949b2852547445e94c29157039c0f184bd00c20efc2ed949b0c860d0435286cf17b219941e08a33176e402c5dc456f87d64a3c1e0cbc3146619aa06cc4bd0a420184b428643067a065c715933b17f622ac80e80d8871b148403085db03c6039ca4d864322aa0e34533856f06860f04886824314d915be0f1856f14cf078c2ed80e70c86526c19e8027221a529c9478ac0871b176c073864322aa299c1a1910d00e2090cb428061071a078ca4d8a6d955a2aaca398ac094cf190c07381e30bb65a14030838d0adf0fac555868d2609078e0f1806129360efc3268a6c83c7299c2b781e301ce0d0c9ee866303e1078e0738a67097a526c326866500c20efc01385df0c8647c40f14a67aa9e299a537c663062529b633288250f9228ccaa34a67a93619343328061077e529c9478a6c83c720943c08a6703c629b65198b0a94cf28cc563456f8ade177c32180e706864434a4d864d0cca0184013915505ca0dbc27a8663061a54cc9d58c9720c237a45fa8be9203115be33185db1b720184533856f0b5d299e5338061077e529ca4d864d0cca209c41287c9193d299e2ed80e70c86526c326968500c20e341df94a72985078ea0681e306390e368aa84bf067a065c715927d26762fe4455838d18cd07c66dc942903e21b5a525d155097e1b541a08363235a490c188943b22da512400180f5250e0b7431b952a946720ac37588250f7e464a1f5c5d30ba22d1a073c0e7293619ac41287c900c20efc1f5932b146617448bc8a670d1a2e322b7c71f0be6197c76d88132871039e3318db90b5e039c5e7856f0c9a526c3328061265620943e483bf0c8629bca5b8a6d0c9a199c9478a4a94db1744535920714d929be030932b077e176c290949b0c8613041e091f114dd0fae6dc942900c20efc33185af29360faa5e7d49b0cc636e42d78061240a55241df85db0a42039c32186d50ade0cfc99590cd05e20f049778a6f848630743268665104a199c3e487810ba22f3c4308a6e979f321c18e8c068adf526c3268665104a198c6dc85af00c20efca1483eb87d654742b74a7d8ba2184a52dc0f9053519863468ad48adf1f24403928f0c3e11e453e43eb8ba2174c5124313a85207c6a8e85ae83470a8c1bd81f081cf15bc3318c6525ee0184995836f04be0efc6dc9685293614c45ec90f1061a50a433288250f920c4c885848d0346014c02c80e686272f3c90383ea81cf0c4c83090851e26055402381f51bd23a7c10c80e7217d068e902954907ae31ac0d1456fa5ee0184632932b0cc60dbc1df8db90a42190caa4920505e23214330856f061a3e3452d91c122115556351829aa5ef018463292f7265702bc02c8300a5ef36e4290953d26564bdc9aa5077854e41da632c0611b7254f4a14951d077e526c33588250f92529c632554faa7a36e4a14951c98cb299c632554795fa21845805541aaee2a7aa9ecdb90cc616ba8d0d1a1100d54ee1368ebea327464c6f0814b882a052aa9cc57123923e32a9acb9d17fd54ce417879d104a1e045608ad523e62ba2330c661117d433636a90cc86271244189549b8b1e36e29d4c3a905e532162ed85212935226e04a8e73113516b61ea85ad190a0bca974d3a925d20c6aa97c5f32bd5549eb4294eaaa4b112c22486c6aa47092c926458d8a4e1632a90c58f209e5902a8ec5210bb6197c2f9858caa1b378454c543d87be50f42e3550789fe05e2a7ed1c90b060ea46024f659eca518aa75c5fb0bf2038a7b2cb6f1ec9518e5648acf28c62b1a9c8d6111ee14a8e3f8881127210a1602b8284a253174464c46bd89c218cc35e8833000644a400f92a296d3174c2e88b688bff1b3c1b285fea5ef17ccb08967925ed53a62e885cf185543762e890dca96f197c2ee85f3296e3b6aa6fc6cf0cbe17742f98edb279a1b0c227836709d552dea5b91f0a553192c95454dd8c72170aa6dc5d1176d4d861e89360a987199433388250d1a187c3e4847915914b5696a8a0aa977054c0bc54b7894651eaa59c367033934a63678d29072d52b62c78710a957174c2e88b72a94f174c2e88a98920f241c96c45398b3e14e2a44c6cd0be659e49e6936304a25222a50d2f7209d4bbe32f85dd0a4e4f349778edaa93b174caba549b917e15523fec7fd0dc9360606392889847308c6c054958b92170c2fd92d8a8bb457c1d7807a924f5174493548989c60db2108c4bd0c6a3884319910d09ba19cc6ad85b9042151e6afd86c0a8df09748df80dd01c217ec96186c8a8d716fc36154658b8a171c2968424a2674f046d486c4834306840ec81db0d8942fe39d90be9eab139c8994eeb883e36ee2fc85c29b2f365c7758dbb02b23d5277dc8d31df522fe9b388be8d731ae4afd85c2a8b7380c179540187920f345384bffa1ae026438e8bff00694ca622b8a4ea5ef149c2f9865f1e7e4ea42e287212a4944fe2cb8be098131a2c34686151836) (ReplayFast.packedGroup 6 0x1b028b6c44b298d45662258600a21f176c83051098d2a4e9a881d089087e4242791cf23264a0a5a341c5a50d052a8e1678aa2a1f3270c16789c68a3b174428e45258bbe149410d8554a17f1fa455244358f861bac21a826d0c2142f62ed85c2a15f176c8aa50978d1641fe2628b60895312a427550618a42003280ecd4920994066266900aa02f367492b854ea01713dc85e93c898c711346314cdb8d121a2c66d4fa1a5f2497a6d6c5dd084636b435e4a5d830229721e0c3c100513e0e3448623a75a188c9f54f658c9e3c2e3288b2091a71334328907f24d91986344866080030004469826d1e153bae4e583d113993b0e10b89c29d3b4b1c47e4e818d261a841cd4595879a1652713c65109a232da29cc5cf0a711ffe344935e8b2b0fb432a9207243a1f3426187ff0b2a1b0229ec6891c4d11de23b861d0c3e501c29e4ddf8c3a187c19294e10b3e377a71ccca307a23302141c695050538de27280e28b2b17842ca4e2d84aa1af270bc099012a0a5a6f4d6790b9217d41dd4d5f8132440a604cc1d0a62198c2d8859d061a357c6044daf83260cd26d6d3290b8535e61a193d28d7b12f428586bc9ab718d471b4cb5a4f60e5262fcc4f0f5d2fe65fc8f329813173c8bc48c398120b544614c4f80664d3a1b0ccb506c1307609082132bf930269e39065106635649218c5e95ef4bcca8595de89fb20b43fa882b0dd620943df8ded09f9184e3098bfc878320849e9438d871a0f048d54a8584420482541ce810aca3b0a515d6752c22413a422c51929a1184e12d8c4289b71784af340af815e036426f8a70815f036426f85d1015e2bdc42294931472136c70b86ef150a469441687f510561bac309858f24ee13dc32f904f0be6130c6d786c88c271a345238613059e0b1c2498a2a908b036426f8a7e815f2bdc26f80d9147229fc93581210ba2461454686cd2bba291c0579277179e4f346428a2b09ba0d1c8ac8a82815f137c06c88450cca1a2c4158a830dd63d2c05791991455136e8c28a8c84230d1cb3840af860202bc7cc8e110926084400d81d9033e59347ac84db08423e825e7cd672911137e507859d0baa137c1e88a1095ef048450544df89be185c30a93ea94cb1a243724a4b85ca1a249164a3f8a622f3a4f8c6cd2ab10b4e2ed82d291db14b4775422d83a608b2464c3431d39230e9e38a648e7b1a349fc46bd9772356a34dd39d0ea50b4e0708a3e84d309a416946998ca238b22d6ce3926d9084607a8c4e82433074073c0e704220d8c2d6812105ae0d9c46194ea8b5b084460e812101b21a64476834101ce505c1b185ad0e7a0d9ca754121983a039c10881210d9e1a6c1b38f830bba2324b2f8c268d37307436780d90d32039c108836302420e1c1b283670cc616a44618c270bba1a6c57b91308d3749cc22291308243036460e869911da039c108869b0682198ca0b83630e7a300406c81210d7a537c2d4473d86823d0c054869f2cae107e0df8111246104861a08663282e1b3c06c85dd1e860a6c60080ab083e113c22985c30c7218ec316852d0e3a47c41ee81af03660e6c090831102da05a4a2d441f815617740e683410cc6505c367947b24e618d431b862b083e47c401a83dd035e06cc1cd94fd024205a418846bdab8e1384315947a8d37307410880d90d3223b407385ad86ca12f42ee8f4323e21e343158c28863f4aa46ec43158c6a19ca108c0e70cc6307406c869911da1b3c03682d505ae31a410885f3118653ac45e8315181243746ec43159eaa18d461442118bba1b3c03682d7068237a436186c70c5618cc32f8b8d0b8617142d491c90496113c13c81b508be0e5487c869a81cf084407380d916de307434c85f3063e0d8c18a431f81ce30742f980d90bc22dbc34c88ed0d9e01b416388bd1b59084606c8c1d0d3223b425e80e70bc217cc108834706c622f46c8866522ca209441581230f021bac39e950d0302210418f8ace842303642fd84bd06821a64367806d05ba03d40dd81971ec9039e3318c1d01b21a64476821101ce0d8c5b789f1062b22f46bc8b6f1836199a073c3410d9e01b436186c726de4e2c31584eb1496039c35e910c8423036460e869904220d8c7b242118cc6307406c869911da08443678b6f00da1b0c363938b0cbe4d242d48e25062a0c446d48d5f221e4c1218ac6cf0d86197c31986c7062a402c0b98d1b0b59402e25e83411ede06e4001824b0b95084625e909706821b3c9e384dd10264c2c9e686c70a1618d431b862b04de0b041b28e3704224e4c20b812f06213b9ea5c947a8d331b3c33196432a42197c2f985272c221b0c97485c50d32599a476c8ed183a036486e8ee722f21a34a314ee7867e1b3c74fc363193d38ae2e7853a9bd3230c19f86cf0d8e13842718c27072d327e12b884f129923b664f94f9153223b454d4d9185ca0b9c5554d79a9f2199c3458a9e993f036450c4c9786c60ce4643c6cf072d32162f99362983b307406c86631a29307660e8c85161623b458c4c85983a036459e4c698bba124c1808f43012a02ac5fc83611eb218ec38e81931f31319e9e384bf1c6e3b9a632c0b91eb2109262cc5d5100d307606c90dd251d2fe612b8a23273231dc2288d7897d3177412b8ec728422e740064bd98b3a2a8a5e7c3d1079631625ddd68b28592ee604b809b09692e361a0886c94db)) (q (ReplayFast.packedGroup 6 0x331c69196a504fe0a3c840907d2206420a087d08d08023f1c0d4810f210e3c9c691908f02c6176c1ea4401a006043c843809d1e4e12fc27a874903d6060437e81bb0e6a1a5c952908d08021eae77c850e88033c9c3a485032b92561c8488167075a3db4844810b0801043e8518f2703d6423c0878f6d20be0efc27a874903d6374484690030f561cd496b90290e9f4bb446b410fa11e3c9c27a874903d6043c0b3933f2122202c6e89003039207b439a92d70e9e40a2851c0e920050d6e1ad908e9f4f0b948dc94109e4f116484647498e92400a71ed3172111179e2f3909498bf4fa462f4ceba4823db23a4c7491ba2055447ac1eb01111d3e0878b99210e00e403988d70eaa49048458fa71f8d1d26039815d1e0e1d3c47a470f8f223f1a0f5c1eb2119110679391fe883705ac7b641eb81ee03ec73c8dd10e9243b4220909501f6374407b8e7901fa420437986f50f3e1c040f58ceb21221c3c98b9087081e424c2b8895707be0e7484584290876106a387cdd12112235c20690930e1e4c9a675d08f0a0611620f5d08f0e92110484a80fb1ba2400c07b8e7901fa420407290a31c7a3c1c8a8924d211607ac8488ceb210e10a4575524d81ca03f484080f71cf2400c07d8dd1088242543a490a31c7a3c1c3aa915083d7400c22090952146039407d8dd10e921be439b86f300c6005c0f580fd0596420271ec6f90e6e1bd438086f300c6349414a964f03da07ac71e82c920fa16fc98380172115428e0e481c72122428c8425151a1121be439b87490882425407d8dd100c6400c07b8e7901fa420407280cb22a2440c85193a121094546379808d26824214851909107ee3db40b392c68e9303ec6e8900301964b0a220c0fb1ba203dc73c80392006039492687492122454446b844100ee055447a815d26863c1a220d151211211043a4909101fa420415280fb1ba2018c07b8e79011a400c07286f3264a1fdc0e18fc6a2a31d24848924d210e03f484082a501f6374403180f71cf200e480193370eaa422c21e842925563f1c99290ec8e93400c0e480f71cf203ec6e8844301ca03f484082a5249a421c031915125ae032c99588d7265246c43aa908b0e92097c92a533781f6033c06581551d9223d2995cdd1200640a4961c15525854c9637a87010de6493484380fd21020a9407d8dd100c603dc73c8039011a400c072932526821fdc84281c51eda0284214908b095a069471e832d20f94c96220843d211250ac845524da62e422422080fd21020a9407d8dd100c603dc73c8039011a400c07280cb264a454496b926300ea055492688f4a65302346e8806326661c048409327a786412a992d003038607147e391fd1ed94b0e47a815d249b4b1c78350d38d96196ca6390d30d8521062c8884088eb49546bb84748caf195c1a885e328cd3d760cb82571eb938b62ee834305364de40558e2c8f330df43cc860ea46b197434051e5976231d49614601aa4e180289bd2f9226d3d765268f5c94471a342e8920f0d224b3451151b3868e1b1436184c30bc248d41bd860e95ef1a54b514a238eea2bda427c33f0bba095c63b8a23109e49342288c19239644da8b4c5df04ae4182857c643215d40ee34494f4a0732cc458f84cd0d122d845824fb581da44aa4a5c94b17391c3e2a583d48e0b47945574245895a57ea10ac705085610ec04980e9052a1c3c0f58215048a0b348d94fa7874210a42c0941b01413a6e2248e9a9f473e8c7da84091f39383e0aa813f1c1e19fc7b38efb22d21d6c706903902ba3cc27b3c4032b4e00c40a78fb29c1f055470784032b4e00c40a78fb49c1f055477d875b1ece40ec79a815d1c1d3bee7d3867f1f4900060008efa836f02440db5309803200b41eb52f7a6de0e5a979c4bf27a54bbe0f08bb0837b4cdc0de519b8d22466c333522fa45e4bca341c65d0d05449e013932b00c125e6329830312f2205a460c2e506a2449a1a9c353176507a60f488c0a5d3147c2d2865d2a36496c07082c323da507227cc12709f24aa63b687c905ee189ca72528f8426526a632cc4f18c9210642093b8a29322e48a491b28b1b1774b3c96110b1942deae090b695472a8c5714d81803236022c4c21d043600d20a1c103028515ee5fd83368ae718fc8f0811d18a108fe161823f0af615cc2c4527d8aca1104a26524380d2024c21c87a89f0f05546ff8f671f0d380e369806c97ef1a5c34982db26322fdc14c474b8b4a598a390c74b0e41333ea379674985f490c6178cce993f50c41128e028ffb173c3fe4bf986761b3c1b18bf9193d49ee7cc863b01710b4e03d82d325b1471e233828ca023084c8f149678ba646cca4e821312cd126e24d91ec851f015c8089649051e471a93bc57126111e96195926487ef4a6c3d28483087e0fdc2005273aab6478292fcca1177a0d446155243985e4c9a8b4c14f02a2006c065960c85c30b842794183830645a290ec2510531434654e82cf15b9432e6ee90d10816432a8e0c5f30b191c867fe8721298d40c6070937c9b8b40c481c840b1b893d86b0e961487b7006c1ed4ef5a85a1092751cab9027e2c7252dd21314b602221fdd4311c6a19d41fd49c7856e3ff24e1c9c32b3e271a160c2c12c023ff2750cef51b8605647b04d879d46361c2058ea0a3433c5c6cc840b1e2927ce4f98a0307da27ea8c9cd1b2612) (q (ReplayFast.packedGroup 6 0xe3436684dd06ce105c985813910ae03f49c981730d761cbc25d8341261604e41c6885701ee06ec09a84af09ba354407e850b19be1b3432080b70c7e0074a2b4135a61604e41c688571ab225541b283410d9a13741b3841701fa4e4c0b995c90ec6354407d850b06f212ec25887352916124409a93151026546433f801d006e298c2a9871307323e2481987a71c0d0e3609c84dd19be1b3425d80e1019e037c98584452a4a112c1c6804a827312ec26e86cd19be235c09c84730962255419f93b70c5604144098c290b7e0b5c98580f7272904e626e88c312aa574446b819110ea0d9419f86cd19be23d420b8c27272605cc09c83110d9a12ec32083c091eb12ec6ad926e88e718d423994b30d89235e36684bb2c0618bc40548758d9a20cca928c26901f53ac5d7480b867e4eda3f5cdc9242d1eee2298dc68f73169491a47918d16201a3c5d2f927751d3e9e083968e931b4432d8d828e6b196c248472f89223562395c3ed1c1d1ca692489ad0e1f0f2457747038d8a42ec31f44eda54e15421dcc3b924aa08921dcc22509da0ee237ecd9d0aa90ee61dc85548dcf176437246e3a2464482300ca91042e2aea2f3d5a91679162e76189d48b034c0447e4575973a579a2b3c33924c1146e43a944e888329840dd441b83c21faa1c6d2fd071a106631a8c66880312bc3c543fd8c863de21fbc5210172086c10e819b084600d21f8c51f0a9e1e3c6fb43ef94023aa465e43a187e6146c2b3435badbe05ea14bc0ab052d0aae9708a5a8547177c147d2bf2c2637dc02f935c851317746dd4215897a3d720ebd2411b5256042594117842a0a240eb9397022d0856a018215059e0a2408b8a9d234a20943e482cf1532036c54d4289954608560eb811705b60c346a08b6f22f107ae25f80ae83af045c1868bd905b616745518d410b3a4fd455d411785b64af41109501061a415a087c621101d041626e8813058a366a05bc3410736008c184813480ef1b3c73440698d421a4c1f78e8080ab42b42af9176809b400c846908f016e045c84387350392100484580551e0e1d24082804d00ee39e407484290d3a0fdc38186ff0e021314952801700d247fc03190891eda374422381d7021d01de082908f016e045c39a81c90802422c02a8f0703d64224405924300ee4a9415588d680ef02dc02a8f07022e421c02487350392100484587491016490c95c92d700ed013602680b70802422c08b90870742015478380490e6a10ec0e4874903d64224405924300d24ae496b87b908320f2403bc0772be60a3c6e841eb83d64bb2034c0b70802422c39a843b0392024c034880b26650416026908f0802422c08b908707421cd402a8f070e923f1c24b95f10e521cbc95287bb0b0210a41e48e790f223744671851329fe3db4968844107f9013602a8f07022e421c02487350802422c3a4804d1f8e041424b8215025501368478117210e1cd40e484012116015478387491a46116427a83f71cf20d6c07680f11ba242040268d3902c60a24151435b8e920154783840121161cd40e48117210e116427a83f71cf2423c1ad8f6d19c60fc21fbc42912fd0fc627a80b70802422c39a843b0392024c3a48dd100c63ed21adc45909ea01547838117210e012462d42ab99c60d6c37e42a3835a1b9a10ac58b2be102de0f58215016e3744147964521110a3e1478734816f01cc08b81eb0e9e045c039908f016e0a7402a8f07210e012439a874903d601dc37c87370556422422391b1005a038c15181770836123a155c74900aa3c1c02480b700ee1bcc14e8401211610ec0f5872b07ee15647b682a30bce112c8ac860105e50a8e200908b03ae57dc3874215816e01547838117210e0124200908b0e9208547b682a31ba20aac84488d70dc50aae14e81eb088e46c42028aef005a103c8c09093210a15c41589094854708547b682a32102423c0b5807c854707ac151829f054a421483e90950132020210ac4012116015478391ff0556374410a88f4855715d437c805500ea3c1a08bc73500aa3c1c08b8f6d055647fc2ba86f924a601d46e842ab890638f208bd253198e3f1c08b84012116494c6e880630e6a10ec0e480930e923ed427a8458822f045c0eb809700aa07ac14e80e30896425415282b105564204842907d07e20cb498783410006491a663cdd100aa3c1c200908b0e6a125c0e847358e6a423a47ad0051cf11cd639a9090901703a407693bd1cf11cd639a850321191cd60f591d121191c6e2ba91fe851f0a3c47a440188024232387c0551e0e075c38790028dc74e6c03b441b8836400a220c1eb238a4744aeb4215838a0154783810300ca03a402080930e9207ac69291ff08821c6c952857509ea1c0439a869d0852421c02983d723a20e7484882150dc51bf68ff8f6c88371d2427a850303da07248484401888a07ac22e435b890633ac147c4830836423a087c16b1d910156847908d03d64bb48468055021e43c4843410f9e4e400c281909103d6417c6e880ed21121d24205803f00ee1bcc1fb8f6d02ce4c0202ad08d00aa421c0878e792006069c7e381c31e4e13d43a481eb06b6374401f80ed03da1cd496b874f00ed01560878e792006069c7e381c303620154793908d262e0a3c9298dd0851f13d43a48d2301da07b439a873725ae0a3c82582492102423c69c8162851f) (ReplayFast.packedGroup 6 0x197433b9017242921d63448841939e27348e38006901b123c42089d3139e203443a85a51dc61ffc4ed487593a6273c40689d72032276ca09800708b20fb48b948418ba2272a409c5d12a8520364ec89cb01b2084c2e8954313b120262688bf28cab5014a084115ad0a04521d0c65507410a5e1a182968ff30474a2b47a58bba48723b1c3c91ee91d2e1a188888ac3037c2b04735809633f2397c119029d1c1628f874a8dd30d0c9f946b983b21e92286c50d22ad194604c889a8c5f18cc35c40238682008a30dc599231d16862c88fba83e307c482742738ba609ca2b0c0e124dd146e2938bee893b3e3408b44738da2118e24596150a1e2fac8e18feb003620321a9c30909163122192c5a52a95057e2e99146816f02dc0aa848f27f62c44173868d16d2533ca498adb162e1b4c0af40b782aa123c9fd8b11062e02dc22c912d06221b4c3658adb2d3e1e6a05bd3fb0d1a0b9c5888afd016e2c5c0aa848f02bf2acc09f83531632196c89984591f6502de325949308c6175450884c51626299c587400795de001c56280b708e6272205bcaef064a2bb423380b715ea538c57540b782be2bcc5768aef000e2b141738a0d0b4202dc57d942f093a2b5c1a68698893b194423386d306820c241ca839b11a60d1c2e68809214e145c07c8359255e155205bca0d0b420c9436580b715ae0d0418491b507362bac2c782c7093902de0af8af315de283405b84bd15d6425c57840b786f216843658007158a28348b58a97016e174cb398aae82bf001c5628a0d0b420c9436884bf02be2bec32d82f322d62a5c28d9051155e1fe456b451b941a16840af8afb05e61b4425f916b152e174c0038ac5064a27249e8812715d9057e0af89c9000e2b145778473a7f62bb20afca0d0b42297c852848b155e130c0af847306820d0c56b80b728d111ce52f90a5089212fc220415f955e001c56285a1030247f440f8feb0f120c24426901515ad001e50685a1067a001c4e4815f0a3612fc52f90a5089211ca28dc15f15f62bcc577851b285e1944a36451b82be001c4e48a0d067a16841a3870515ae0676184819c86ab1164897415f8b42190450686cb15d60bcc19e8aef064a176c9f2897115e241fc5794007941a0cf42d0861b12e2001c2ed82f2800f2bbc5578659027e0b941928afb15da049c233944f28c2146c3e387230ef21f5426a862902be05849158307091203b41aa8561000d186e577832515e6186ca178b6115d5186e579861b155e2bbc2d094970986486c576461b95de2abc09f82e5068e48acaf2877b15f61e5c1b1923b15ad17c6af582432321168657c85a10426036460245a1a3ce2be22cacd67266a54ba269c64d29de0d4410984d289bb4ba4151925489a7526c37444b1a0a24d42248c2ed1de511ce2208197031e4e1a20cc2e528fe405493a92090886072448944178a4202e40cd8c5087e317ccb3a8d6704a2434a1e0c5e124790e3616d90f687074c6c7c543458cfe19742ed8c1307e10c9e32e85a52172154a0fec68b1b55075e2e79128833b1b4c1ca41998d161a443c4861b265e401c26981fd125904e63218fae822b0fdc8934105859e2ba205bcd7315ad009678d867f1e81000601280010b3e47ba025c04b0d9a13749e6404b820a356402580b72b65012e08284dd261612ecb1180b7009617c432d94970d9a176ca4183270df5012e0ce810509ba4c2c08a84bb096a16d4025895524523564a4b962301c603dcb0180fb09163544320865b1b26004c1a385e1016e04e479981990b1e19fc4a089c2833306d47d682f3033236cc2cc9617151506660da89b1137a26fc42089b48273041426e930b2c46196c05b86cd0df50416985962312aa0674985872f009602dc08286352c0647f409c410592aa4c2c39784bb0096045405b84dd0d9a1b1408280e301f60db4a578153294904e6186817701f653aa09aca831db1045626e84bb088a112c5b1404ba61606742258135026635642458115033a04d4985846f0976137405b8c3f0d9a44648788d952c4603f403080af009616fc2d39643184616d41488d6f068904560ce8135261611bc25d80b71e9635644aa86cd0332004c79981d70c5e18d4ae581330916045409c41d79aa204d47a581d70c82196c31f41d78d9a12ec0ce84dd096216d409a930b08de25540cc80131e6602dc6a88c3f2532045a0cec4dd016e354436694c710261b1c31a960323b657ac9c48116826b1b3425d81350c6a18ac32d960303524d3405b86cd0976176c9db8116826b1b3426e86c5016e168485481348273018408b4135902628c498540b78272137466f86cd0976356405b8135298e3b9c3638367033a00bc8c195eb071a124209ac4dd0d9a4f3409a84dd1aa202dc25d8cdf0196012c6ac85b50782075c2458fe683af356424884bb09ba4c2c09a80b719be075c1e086430196012c2da8d5101f6525c4ca81330706163c4a089bf137227244dd83ed247226da1e0c4dd016e12ec66f81350196012c98585b501f6356409c86cd05e60e340eb813309221cd43209497070625044de89bb137216544df438d891608840578a1c826b13741c686cd0976446205bd30b09ba1b3405b88331b361b1c15c80fd083102de1a0930b1ab20e3409c84dd12aa1b341b3885706ca105c07e939302e602dca638310816f35644aa83650682)))) (q (q (ReplayFast.packedGroup 6 0x1c8c3bc87d51022522c0b0922b060e121c244942701da071c156843f1f3e1d843d4934b079a0fe4306414f960a088454c82171ed101161a0814906121b4c02293c123fa1d6c0a781510b0236a43a781b50062142c06e80df0d3e525c001842520b5011609d814906120de40f38387053e01147b48429242608f2022c37902920c2409d8387008a4f7c11e404584be3e0406680a91c9e10a47b4925b1ee20a848a98037008a088c1ec8f9e8853393c7c0821325c64e44148429f827605240f383871f020de41108fb31ed210a407b8e4f25ba4b8c14f8f712c223dda214c13b02923ecc1108f6903ce0d1c18493f710e610a46c7845f13363a6c2258699298e179a214c13b029208847b48f63070e3e0407886d306f212fc8328a3303c22ec49bf8f7683cf04ec70181e704de3eca0f3ce030276052418482d703ce08f44448ce71dca049c58941e79c060b5c09e813b02920c244448873047a484c0f38ce71c9e3e7c7b7944907a210a458787eb162108f60a483091112368c09d948b284e1c4c7cf413d827605241848873027a22243698641101612f425f8ab715662ae426292372a9904f611086011ed2053c00d93748277052418493f7111221cc369813f15762ac409e82210276033406580cf189a25dc55c84bf20ca230c20d939e8277052409e8e050612222409d93df262a368a09ec87302920c24444813d047a586449a423d897e1b4c519938f20ca21cc0a48309111204fc09d8341019a03f407b80fb072e1edc0dd8a911186106a09ec14910e60c24444813f15622aec09d8ea312ee380c09e80f905ae1804812413d829221cc1848889027e2aec5588ea312ee04f43698379047a345c472423d956222240ab931f139a386422f95250892112c11e8ac0939b079c6738f2b07a22aca49ac13f02761804812900119ce055c49a49778baa0d1c439869915823b8c32d83630b1e2aac9f092a2926b08847728f05027e1802439c149061222245868127156a2bfca0887730f9e1ca23fdc5d10a791956033962a8c2326cc0938a348a0b149c2b891c90b850e4e282925728610d6e1a08149061212fc9c781b92c3a49046d1420b82aa04fc0bfc3ed1ece3e949808f3082f7381498a41498da647540bd820b02fe05242c794110ee21dac37591a7255a1fec1a385e30c1618442e985d1058e2d4c1c9417b829205fc1ad817b26b2495c32a8aaf189204cc8be8ab48cab4d641ad9257041605fc32a8ca7155d195636983bf02fe47543208bd3201624d42648bd517a2151c5c68a368417474c9ac81490caa0d6c92b817b10e605fc65389fb225a3c740419301041521ce5778889027e3e449808f1c82f705ec439931308b644b2439c35b06b205ec8e98e8122120e44a5f92df24c251c20bdc35b029231240bd81331e3905ee369817b08e62fac35189d88cab474c560435b8da647549ac835b0b55159e81c8b3c86bf45ec8b3840b1c450d6e9ac835f06b60214030435b8da6474c9ac835f0d0a18cc1ad92af0722159c1cd435f800e4f8cad3912c86b73a042aa417fa6b205fc59993591642474c9ac814902fe0d6c4ed8c7d225a3c74ad38fa927c50d6e9ac83bf02fe474c733417f82924d64320817f0b9a17446418bbf16e20cfc8668655192505fe624814926b2474c0bf8a4b147505fe6688be527fe32fa0bdc6d30d0a18cc9ac91d529aa143c20386a318e627643a689ce829321cc091935923a627e40a4835b151d05260a4868913f225dc439812326b20d6c5438a730ba24d7a0a4c9f902461b4c342863723a631240bd817f23fa144c23986a309760a0c8848a6d139a0d7c19a814906020b724fcc87326b229e4624897723a627e450189db13fd27e60938cbf1622276e266912d21c644d24bbc87326b232ac091935910e6049c540835b13f121ce4398977161927661ac839a939b474c369910702f525de4bb89cd10e628424e6c873024631241ad8b11099a2734a078a0092ef21cc8e98b1890e7049c439812323a6276c1ad8a1e90e725dc091812718921b4c342863323a62224439817b08e61a8c25d8283221229b40ee82b7196a46047ac82dc92ef049c4bb8a1302462762500cc57226925de091812712ee27661ad888892ef406450b435b86821b4c342863723a606741cd817b06b60adc8fe81dd003644e4988897686b71b4c1ad839493af167489f49d58ae2274e39394c6939f15542d549c78572271a4e5cdb3111127268a5800693872a641678ad8887340dc21c903c82b33d6c6df81591ddd26fe1ea88890e2651da312c3cd24f10f1e34883c70eea18924ded2f1159926d65a78c1d16a126b6266868918f253c24bfc5212712418460c913692ab0d0c34f94e680df0724221806e925b486441394c1251e19922ffce410aa7036426ed21929690c9e28f85a50bfe13742a983272a924a4a47ed1bd23c61a4416382130f12417414946b189921ac247ac51f064d235e0938a10879747bc1e583cd14d5234e1058889901a22244ea44198d12201c42387950dca1dec1a8903b06fe0b4420c488990ea22244ed880d13aa272c2ea89cd1dd63e0a444c8890d96190440689d5139617544e68eeb135e543c23b89d10b1612f444dc343276d222640689d51812276243ac59f000d210625f916a901b272c406887513b6012c4e8868b108121d643a89ca8cef) (q (ReplayFast.packedGroup 6 0x401a191c08f01224b3419189391332401c4904323a59a1f6c047809301223d4c24f832312550ed605980bb017a02fc047893b12be26940ccc993159a17440cc438f823a1cbc36586930156064c0ebc51b0171069e0478093011a26644c78f091c12477a08ec11d04fe1cbc365885320461a4c05480ab0c82069c2858197032212bc35e90d723c2252c33686710cde231c8c38599071d069e0eb872f0d96047413f80710426069c05480ab012602347788433076a25b42c58f08876b023c1da893f124a265c4c2834d2b550ed60d291c904fe1b2c42986930c8202441da88c70cba149c6f496790ae617d42fb83ff13121cf21ffc6cb0cfa19e41ff92c102ee1cf21dac2130c9e023c04885e7076a13344988c89123510ce054808b031e15d44638433127e24c41da894288673bc421987fd135510ce3fe808f121e25d46478996876b024c046851908660f444b7880912e5075e39786cb023a09fc03888530d2602a4055825f0c8202cc05d80bd017e022c047893b134a075c4ce83b513260664566818f0aea231c4048980876b24ec04780910a16065c25786bd21ae2b348f085e10c8a2f5a08ec72f0d961a4c045811d047b02a40558215031e064c12b84930aea0a7c28d8fa0823b1cbc3a79023034e02a40558e3b023a00c42968423076a46ac0d2823d0b7e1d8480285ab0ec70ea40034761a44619ec33c90051312234a11ed31925a50476045872f0d96214c811869301560474969823d0d7a40c4212423d815208f40e681910842252c8e5411d8d9606bc05583430c82095412885c1006a523c8d7811d0c7e19bc7ab914c8e9f02ac82080608e7b484c24790cb176a4362397c1af0c82226a394c4310d490a36b0c828c8bcf261448f895912de0f4439e455b9cfe3b5c2b28ec0851b0d5414643718d5223dc1678942851b156c2f386d1011a024419e828d214a130c394872f123a24641b8865d0f721a04492858f079a391a397d0a509861b4404680911e921e0c3c287d7018a1f043978937127e24bc499917f0f72231a397c08d01221c3a394c08f0126024446d88e111ce236446a8f490cb21e1c64487e311ee370402588ea8e4723543298c8886e30cf448c891f011e0234463837107da3afc0d68fee8ab7122c2f3828d867a22cc39181271e76156c490891f1232012c233892b0d120a3448d4723811a024442f885b10ba1c3e7a486e18f0a12ae062827286ab0d5446684ab0dc2220a255c045091612ac3708854895712ac3e88775290a21dc370c3410bcf10c44b844ab824e1ca4924895889433d641b0c5dd04ae0d82242c7c129e61d621aac4ab090a23341aa84a10bce21942f3809312de1fac480460d891e01122f3c093011e37043f087c30fbe1f2c046954d1e12218a250c4a112f5156e7d58f4889430d544348973289e1f443ba948512110d56184835512f625144b984a1235a24847a487830f96554c4ad44a192e625144bd89990ec6256a1aac3090da6023c04984a10fca1e247a4855b235a13a41aa896f0bce48921aac4c506120d522adc4a10fbe1f5c3e5891d123e246423484c529c245fc4928683118d128604780931b8246544b744858956023c04989a31326260423684850862127ca5f87e5159a1e247a44485930211b40478093093e1f943c48f49159a1214486865b235a523418484c3282a21aa242c9a5121a2604329869f011e024c23684d109421f7c3e587d7090a252458883ed240e4bac46383bf257e2672255c4ab119a1904369855b08622e34445455b8ab61b4c3208431297e2e34306889310fe221c3b1887a8c1b12f444145e78e1e25622adc6d30c82156c2188b8d10f1156e369864108622e347a487850f8637b443f4135918e023404881350c1a39dc73d85bf0ab63a0a09ac8c70bce02340488e910b7e04d2306c08d0aba157c76285bf1d11179e049808d21aa39f22c5c7c527b512ae2c584ab12523d243c287c31bda25a2255c6cf06720d8c255888f032e570c6e9946b0665162e43886410d9e0d042b4c43110d9121e3458dd888bf198c08b4449a32e20a4aea44299c5a094405484e71c6d0fe61a184bd1c5a431c35e43d98132026c06980d520b50e3e1b786e122150d6e4938ea084a700641294307a67a0a6a14fc0330479094e015968503cd08f62ee852f047908162ee8223040a08f612a817e841700d45fd825283cf1a7c11193be82ff17142b485c882c348b41738ad2829f235c2c54149922e2f9c669413d87a20e3a09dd6111c4a0a4a05bc68b26b501160a4830910e60114508888911ae04cca2793fb0f8e1ddc5038a09027e0b9491583391dca0d1c0bf404582921b4c02287b9061221cc09d80b7027a2c5205bc123027605240a78ac910e60c24444835b016d053e0a4814f0246463409d8b0f15660b944398309111205841a3836314d22c620b0c34102920c24701816102ff47f4397833082c301f46d8414f82921b4c02287b902762c544398309027b2224a07817f000d04ee43981490612222409d944f008a532417287cb1b22188401386e7152104ee36980450f720524184888910e62ac45838afd024e082c003404586820524184888910e6011409d93c123fa1cbc1988ac727f62bf209dc13d02920114439813b06120de47b190dd029e097c1728b05115a22bc32c888915fa119c09394611dca) (ReplayFast.packedGroup 6 0x524433c9049071d02ce02a8459011a3b4a02ac45901660154005805d05b6002c0079491011a3a641b88eb0816716e4005805d0c8206b40d790230d4a16e42e085bf0e123cfc05986790cfa19bc9b287550dc6231a059d0ff0cf644b202ac05d011a002c00780210b7e015467680b3099a239c74689368167250c74688f680ab002c2dc85bf1e7e19040d681af20461a948c486790cde462c9b288c707be015202ec0b30b7e02cc005805d023e04d615982d8823f047c811808f011a399473186071ca9047e047808d2046397c047808d0cfe395a02ec0b30b8216e4005808f011a39747fd87091fb6181c7fc808f1fee19fc7f14021811e0234048893b134a2b3447786e1200d003e007802100ba531c2df80b39f36023c04883b480bb0084007800b00ba02cc7fe8091011e3f347cd85b50b761c247dc8fcb06f6236c48a80bf8ba63852059c00f0016008402e86bf0122023c7ea80b308621712059c08f0122149c29788c707be3f3c2b28fdd1f850176a9b865b0c8216fc7fe81e1095258c2010c00f0496525c91481d906d9003e365800b0c82003c010805d0016023c04980911fa20af40598431041d02ce049808f01223f44005805d237e083479f8fc90be63f847f988c70d96196c320808f0126060c33f8fed0abe3fd202ec00b001e023c04980911ffa01747e88fe50b6e16f43848fbd1fb20dec453405d8016003c3658641004306b40d78728801f196c3208093011a02447458e5b001e525c7fe8d0f0b6e16f498e400f8d96196c046809301223a2c72d8641237e58c410683571d9659840c188671d76393424188b680171904049808d012202cc0078021026a01747458e5b0016525ca6392310d72047c95d400b847602cc02e8e5b011a024c0488e8b0042002c7578cdd18c1002e049805d011a02cc0058ecf001e008409a81a71d95002e059808d012601740108e5b21fa3abc11d800f034a393409a8ecb04be09fc2418ebb0f1e3ad405f800b185e177c95f40bf811a024c048898d1d15002e046809301223a2c00580bf0ab215fc2b88e7d1d9a0bfc29b82371ce24b6c97387651d2e07bc735423b801e0084059805d026a164c046809301c2396c0d28e4d1d96523c757823b08aa0ffc75d423b8126023476581a71d9d017609a8021001e02cc320808d00ba038406f953708a211341b9832304760694932886f0b8218fc32e8281118e0904195855a80bb04d4010800f0166190402e8f9b064610cc32d94970d723bd2219cf9b011a024487e8e87012202347cd81a51c923a3c8e48e8907ff120c13f4323826a0084a63836f011a02cc0488e93026a531c7478021001e069c743423b826a531c010800f0166023c0468e611cca069c72c405d8b7e04d4a638021001e02cc8e48425006208ec0d2923105020cac191805d12750c8e19187ef09ed0cae13f808d034e3b142418e50850302347598ead1c96120c4c0898f099225ea11dc135298e008400780b3011e02347308e65034e0dbc72c41a78d5209fc4d284c5133104d600780b3011e0234048813503b6078472d8e530b7e3ff42744135801e0084059959723ba190472d91ab24ca343c017863f09d6023404980e108ae114c29381a7118d008600780b30c8208ec010865b2a6e3bd412b828106563e6a010c13501660ffc01095bf1e650ffe059800f04760a06180802718ee16ec632423b81660234049809104ae3a2a0d3c6df047639f209ac00f016604d20cac05b040904d6180829f004e354a007c0b3068612f4a5e83430c82003c08ec6cb0ad1003e25e80b30686003c0dd405d97262692007c5dd032a12f4059808b034e033c7a8800f0c7219cc08e85c107fd003e0d38f51019e033432084bd0bba0654059834301160a043398423023a0ffc12a85bf006a003c02d805d07f2018421985dd07be5a442d5813488671974a198e7487ff0d0c14c9315037d047633984230bba12f41a18641037e04bc35e830704aa07348e5811d05310a061a180b30322177479184bd0116024c04680910c6a18f42578e8b1d5e3b2c12a8c6b04fe0ffc1408e9c87ff1904049808d1c9a120c3988eba84ff24dc4c7834d123d069e04580b3097a09fc1a181a7050304bc0df427f8bba06540c883430a3609fc01a830704aa073497c894b001909fe2ee81950a36064401995351b59069e0ca84bd01660d0c0df93150bba0a6c3d282de823b19743d740b38686190405986cb0ad210cc08e808f012209fc0d3895b1e9a24820d3c08f01261a2c0d38dc084ff023c04889531e9a24720d3c7e50f121f8c7a4950912350476219808f0126047449289971e921e1c3f18dc112e9047608e808f0126069c13f806108b2410c7f841a7811e02441da807a8333162c6f640bd9f32095c177833306d6203a05dcf49122902ce12f80b3017602f405f808f0502069c21983ff127606644af43ff811e024c046809106461ef478483ff1261069e4d281a712d910ce08e808f012249ec12b83b5a0463f4a140c11d097a0ed41a18641011e024c0488ff11fa60a0413c85bf10da3f6c7fd86071fc619ec7fc43b5a046116c3a8438f811e024449889150ba2385208ec72f0d261b2c08e838f0322065405480ab0a36170c2e4825518ea1af21c7c72f0d96097c0478093011a02441c783b506461ef4784893112da0ffe48d895b229e))) (q (ReplayFast.packedGroup 6 0x61408096df19fe415467d41b79a9a350c68282c503b24f9c8ed8d30834f188430a825f0606050c0d281a71a9633dc6a18d05035b05b43f941a784be0ad40d682d9034e099c92e8d1c834b348469590551a5d01be00581c901d201d437a87012c9e1bcc94d889d00821d141bc92d704be018c22181b700de33a414e82af05620df48de87970d161854310877b03a20c0c0a181a5035a34b46938cf302da4f020d6c1a7035a34c416c8d3a835b081c8c191f91a09069e6a182d91ac906960268d4f1a66341c1039182833335048de41838016072407480750dea1c04b27889d00821d146ab818324c6110c74641839aae0b248de82b11d19056e18392b2809f484c19f807d25c23a0414d4037867e1b4c44888f10c6600dc1cd82d7009e4abcb318398809f23c401b889102b643cc02280070732177c027415b867e1b4c967815b111226fc9b4807882b70cfc36992cf072a0d1c1cd803711e246d40c1815b1111060e712804d0aba22242c88d130306159a0adcabd16822c84599813f1766133431387d8809f116433b4037867e1b4c0cc92cf1f2a097c1bc839b204e0b5c0e2815b24264a247558037009e3c840ab873282b71b4c19f8199259e056c4444199a1e6224431986370da646d419f839b072a0b5c16a8199119e2fa20ccd1b52746116c89841839c260b148b492de82970e141b386cf1016177416b8253180253ac9c485c70c66514208fc5af2cc502fe0cf82390cb602fc08f8a1d0d9e18ac25e93b6823f02fc0908213023e12f43228669104a1db40a5940b0175052e09086cf0c6e49fc13b8396823f18ac05f81210d9e1a941438396817f02fc367865f0c56048410982210bb621b48a0862b0d9e047c322814b0305047e08f86c683071b3c2f08e2882974b241f540bf8cb61b3c32f862b017e2cfa08fc5db1f1a128c35240bf957e2a9c1728d851676176c4368a1c81774bc451740b3842654f2049cabf0123165c55e408f86c61b1c0098c96811b17440308db9077e163c4b5814b27d901761b183410d9e2fe412b894d18ee02a419981db29d5003e2c7949c80170174412800b011e227c32686650b1e16742cb88c70a4e02347878091293613b42ca88d1001e227c02e8091011a023c423947f0bc248f444c4091811a002c007889f00ba209432686650b2e231c2ce808f108e23cc6b395e7298a26aa046c00b113e0174412864d0cca1674049800b001e227c046809104e6154c3ac408f8166228c02e88250ef2002c007808f0c9a575433282290b1e23448278597118d023e02e88250016023c05d8664811f02440478df90426002ca4d859d121d02ce02e8825001602cc97d808f0122003c005864717ae01743ca8607264502ce02e88250016003c47c92fb108e51fc3ca86072b79024e8d2898481170454253405d8116254c045805d0126023c3ee8dc10f02003c1bc895b1e92246c10a887e80bb2374046805d001d022e3ab800b001e023404880b3011602fc06c827311e502fe3b687570426047c05f408b8126023c3ee81831b821e0404582130331022e0078379001603640578997042a022a0ccc7810eda53047a48877121e009c47c41838eda002c4ba80d904265304480411f811a024499640b38f7e02cc459400f8016003c32680bb8c962412007c00b001e19a2059c093011a175480f408b9e922492007c00f104a002c60e87bf012602340458f0912c9022e05d88250f7e1e047a4808b004e02ca045c825023e1db4045912707ee084ca8f84a6823f1e047a48878823b095c4bf40bfa982235205dc00b183a02ec47988d501b220943b694b48177174c0058c1d104a1d5c046809104ea084c05d80bf0eae174c048808d04ea084c3c08f49001630743b680af01b20d0425e890f124a50440cb9510817f002c4cb85db0a42526c2aa8973077e22aa05dc791104902ce6f6891a801f23ec005808d012202cc46d800f0ba624fc2a9875904ea084c06c40b391f6002c059893f0aa61e0c05d8931022a17fc49c40b3801623ec326808f0126137c2ce8665104a1e043ee80bb042a24e424f846d126d003e04680910909002e43888cd06aa0a3400788bb001622cc345808f012637043f188370166174446e40b38bb222ba02ac2cf0cad008609388c0801f003c19e8641023a002c453802111ee237434481988043024c04680910042174c139875d0f8a3c24781896c8043023404884aa801f0084007800b01260234048836f00aa02cc46c892b11f20d448618eaf059e439c159933080ab023c48a8943127623ec40f8789109a1abc49b4021811e00842618055017e245447d881f264242ca05fc00b0042130c02a80bf023e228a05fc08f01221c8c46c405d81221d5c13940558016003c02e4021801e002c02e809100aa008400780b3122a0dbc47c8351219102ce005800f00420244059808f017d047e1a6811e8167023c04888db11b21c8c47b4021801e002c01080b3030623bc26688e68307002c00780210166060c56684cd123d060e010808f01220c843c287c3023e37b4498411f811e02441908785018a023413940b3811e0234048894311ee02cc4954021801e002c13f88d1099a0082059c6e1064101760468091128623dc387892a80ab003c02e800b0b7e3cfc02a80b3023e53ec46383df1189047e0d685b90c8206bc35285c10e12) (q (ReplayFast.packedGroup 6 0xe3218ac3410d9e32ba183c4bd06820c1c27384e5062a0e6436785dd0f1a4d34a758c010d850e661ad8a84862b0d6c18a85dd15090e3e12581b90246527a18ac3070d9e0d6c18a806d0d7e12f40258b8d0c5a170c125939f15090c5616b8a84860f0d6c1c7831507322a1406588810682177461380a9060e0fe21ccc31511021b3c6008c470d8e18d47aa94ea862b108418a8ba2871f0d6c1c6c0af042630741c2d54306eb502c1b9c5d117790d6e1ad80d886e350a42d7865f23810d6e36786430bb62e341098813141d0d5e95d8f8c86ab198c62e434fa9824bc45c5434d825233921a5c35b11110cae55e8ae516422b44109825f29821dac96687770cb21122191c5df0a42095c4ca807a847751fc80a844306a20b943ce87750dde0df41bf94c1241203c40e4823a8643332c4c38cc50096334480a835112c251fc221837d01e207241528262861f0cf4a4142bd8a420af217ec65b0d96531c37d82fd2a4d0c0e19e861285ff169432e935085fb03dc79942e98a423b1c4be90d285b313143e942d58cb655b48da42cd89da4cd2164c5d316890af619d864304ae3d6405c94cb1de90ad60938272856717446ec42b1a5c251042aa42a9843a0362146d19b0c2a188496541e38c86078a140d2052a920bc213fcfef1fd2102c6db400b8016106213bc00b061d09d6005927c84e7002c89540ef801603ba138c00b29ed099e00583d2845b002c11642658016498a131c00b09ad093e00592828483002c166423b8016244a11cc00b05f9051e0058146846f002c36c423380161fda00ac00b0029089e00582268453002c927420fa226152c8334105820a2aa2106d5eb0b61081e284882104c907be27091e48277379c09d40c58ba63a343d0808d0bc2031410985f083db1b9426e808c83a359dc59f41b7865a491a0d6c6830d26584a0d3cb5b2b062df20d2c1d903b6525a0ccc67f2295061632d84e3080e0c2c33f84b0830705b45948185165e1b2c003818309161ee4a098b1b0332550459583ed0719066659786cb10822852009c0131889060e0c28b2f0cb64d442d2818313a10616597865b20a227440c2816d16510616597832703072adc0038b1b05ca196409f8b0f08ce51843ea848907da2caa0b6cb0f0287001c1e685cf0b3e377c3114135808a4a72087c68f021d04aea6093d4820f033406788188187174458040ad86c65a3402ec36300ba359c42740a3859e259a04ed2f125922e4203acbbb084901be09392a880c7225439f826720ad005e0ae8017013a02b403781c901d201d437c873703da13d437a87012c9e2274020874506f2097c674829d059246f405180c3026a041c09582d91ff620ec8c44017815a01d437a87012c9e072407486f90e6e07b434e889d00821d1404e806f09ea1c54379929b00c610dc26584c723fe074400b814300c622740e480410e8a01d437986f50e2a1c0434e964f01d21be439b81ed015a005c21b809d00de13d40c1934921c9050e083934923123fec41d8fb682570b647db41079fbe441441d8f84802f002c3d087c30dce4864074804104da0b2408382f5002e0494174842d078a1b6204ec1c9113a01043a282cf0139041e095810710fa1b9a04ec1c901d201d437c873703da13d404e813588b2060a04ec04103921d1444e80750dea1c04b2780ad237a0de41ba809c8187072407480750df21cdc0f686f3253601043a291ff107e132c1a78ce8813b028c0e480e900ea1be439b81ed09ea1bcc94d80410e8a0de496b809d0246030c09a84cb23fe06140da8f4f1f7e05b45284135868e4a6c0318ce92d7e0d3c8068fcb028620ec7b940a38016072407480750df21cdc0f686f3278a01043a280a32be20d2c26392628187002c03a86f90e6e072407481ed00821d141bc86f300c6027409180c3055a19544a38017099604d40cc816d107606d452841998b7e43ea09ac5bf1ef9030e0e480e900ea1be439b81ed0de64a6c09a843f099647fc06191a31f8a47f47b54135839203a403a86f90e6e07b427a86f3253601043a2812319d20d3c0a18135030b06148fe8f80830b20ec22c8f7e826b02740da8f4f1f7e05b44d940c3a1ee3dec41d8fd6815b01bc0e480e900ea1bcc3cf92e500821d141bc92d7113a097c031868b03a2030c0568135030a0b6c6828199034a16fc6a3843b083a0e741d296e31a8906664a391fd19ed061612f81990d1a34c415496bf049e10fc0f981f9030a35120ccc68d04be415469d82a92d7e093c21f81f303f235c40c2d02d034904d634692e504be35fc6a680fd026a34fc154824f276a07e46974135826a35fa061c00b0d16074403780750df21cdc0e480e903da1bcc94d889d04be01043a28063018609b413182c924c6005c26591ff030a069c0d68199040234348c18d68835b34d469e8d03035a33d20d3cd1f1a3234040d68cf0833308042df8d63230634220c2cd611a6616fc6aa40c380de072403a86f50e02593c44e80410e8a0de412f80c30306066482a8d60818707240748075113a01043a2837d0f2e1f5c3bd87950f921d5c34581d100de1bd4380869d2c9e1c5437987e725164a6c1bc825f034e06dc0c280c31aca41546b4418580164a6c020810323fe20fc095899f240e0f149a240c38016188430f86150d161a2412f8305251a09c411987410186136424483ed07e6) (ReplayFast.packedGroup 6 0x2af433186490126199208fd2f105ea28bc171808a8183575485a9077244102cea05856f21364a5c164408f83ce030404786cd0c8a18ac059811f0332137c057821311c62e5a059c1e7018202cc047804b0c8a2dbcaa18669104a1f244138b6f03da1b943458c912162001a0f6c59d042e12647198b6b16da2d1c29a84670d163c620f3c0c1011e1b340f3884103d70364073c21301cd079e060865f0c8a18dc06c821301ce0364109808b2816450494b8a2e81cf502c1f595428167196c0598b16816f0cf488640b381ce02dc32f814b0166077e964828d0ba62d22073c08f016e012c32f864501ce008c08f953d0426079c33288250eda077c345809c83cf54f42cb832a83bf199433388250eda17441a740b78cb602dc58b4199897e226a05bcc091625023e060808f016e191456d8c0903be197c65c8669104a1db46048bc919025044091882d0fea209c58885970ba2390478693e1033232c20efc0c1016e191433488250eda036410994c129b6550a0a5c5970b46315205bc0c11812052c05b85d10c8a121c0608c09029619143348825016e17449f081df198630546e98a7e83bf0304604814b0c8a19a441280b70f92554c003419990461ddc1729605032b20b43fa84f7098620ac37588250eda13f453e94c1033246641638213231a38b45ac40b7811e191432f866910461ddc412876d177a327464c8963191630ac1a6941108ce1bb4a608199024a02dc6488dd3181601fc9108195103902de05b84c50efa099a0a5c0c10c8a19a441287c903be11e41df814a83bf036410994811049066605794b51471065629995d482ff1db43e48479286e53020a5c65b0cbe480a08fc6330c6e384435d8ec68183030408f865b157e2c2409cc5d103d9047e345868d0cb62cb45698dd31439039e32d8b168183030432d8b3a8183196c32f8b3f16462c5c7178b08815b06641d4407fa7c2302a031c89500c639bc74a4023804601fc09c808f03d6086c367833f060e02b484f81f0815b008c03f86630b5e0c1c05680c10bbe3eb432185210e222654a2e828106ad030601186cf00fe023c33185af027207ac19f8307072e0b5c060945d0e21023e047821301cd023e073808f2582047c2c7904f0711047e056866b104a1db4978940b1555039e03f8023060e537ca9e40bfa00a0214b25408f804601fc32180bf011e0b5c07380c10295023e03f802302720c1c26080230d9e01fc19f80bf0bbe385c04783070a42047c60080a908b234a208fc5f911da51e414440bf80fe1b3c19f83970cc6123403f808f0d9e1b141c680ad004604e432183070cc613ac14180d103be0c440bc80bf173603643218545129e162205fc08f060e1b3c331802300fe04e414183110d8a0e3427581df02f20344292807f05ae023c05680230c860c1c29094df2a7a0aa44a780c1006a2eec03d408f80fe008c331865f0c66023c2d7961a811f008c03f86330cbe02fc2a5808f0cc60e24246811f045e461a08fc02300fe1b3c319865f017e023c042838906aa047c3638c7f230d047e1c38cc8811f008c03f85df0cc60dc4011807f0bbe18cc32f80bf067e023c2e1961b0436481462840bf8cc6047a056c0ad00ff01fc0118643060e1b3c06c80bf0bb61484a4a86b517764784a37915e820f35dc9398475284502fe367807f0046036405f810706d20d8ca46830700da47d416e41078046036405f86cf0c860c1c2ed84c1202502fe03f86cf06c61b0ca4691ad0046190c19c83070cc642bc271850d2012480431e82ef0bb6206ca8981530e1a541c188407f80461b3c31b80d900fe05fc19c83632012041c97b801b017d05fe011830702fe007c0ca915e82ff008c06c8633060e176c92a933502fd01fe01190af00fd065601180d9060e1b3c96c8201057e0d942ed8194820f4cd4943407f80fe008c32f83072a7a4954483915e811f1aec643407f8046176c31b86632012548c1b88cd880471b3c0fe802306ce01b4065808f060e2a1422d81210182313c1439699189e537c102943d0b5601449d44023950a07f41a083070d9e01fc2ee810706ca008c319934d0d76170c129858318a61114613801f015238fc7a14023820e0d8c1b285dd00fe07f41a083070ac20a7c0f38c2701c6048418a8d530152008a0f3c01903ce1e3203fc07f020d0e3636284570d85041e0fe83070d9e1774083806d184e17e447686c3032b18bc363407f83fa1b3c083807f032a033c44d94eb0c5618b41cc419583fa0654055810700fe0c1c34f831507190e66360844f05110e3614f8398832b07f4183838d036a04846278194873323b401a438d860e0d8c91883159c0a0482103c341083e58da083c341012e00ac00c809503ce06ea03fc1fd184e300405480ff03fa0d04367839b0cc60c540b7807f024238fc0df408f83fa0d0418386cf278e2a141c6808f2ba213846138c9718060e5a047c1fd150a0e3446193c7060e1b3c281808f020e081c3628561188d081e0fe93c7150a230c281838d060e1b3c047915d015612fc315820702410e3625f80cb01be0bce22e89f083fb1b3c0fe833f1d3e0c1c60e838d0cc6590c057821318360dd48bc41fd871a30745d482f30cd2209c2cd8399060e30743318bdd03fa26d21ccc71725910d6e61382d706b50e361838c6d06c658bc3d6435b89c6311a183c35b060e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c5978a650aa62ada128cb29153e28540138b2d01b2084c58092f5159507462f085e303a1092e2eb88848187030c00540d781ae041a122c7950fe20dfc1a38351165e13eca4b409381262c42117d1171be6102c88f421b9b320846b0e8f1a840b514c17b4093861232c465294091966024c80c8b2e840314e400341f189be294c0f6c02909be2a340f681f106a249420f8d5bd09be1e74344888d160907b626f864d0cca209c3448fff160907ae17b81df8ed61db48d3879524161ab20dec597037a20a4a9f8ba10ef6181c92541bd87ea1dfc3c48607109a47aa0cac45921d106460ba921282971034003412b8256052a0afc117150a54020a5c6430c8216c40a587131add052e32183d48257190c3208d14823f0f4423b411d897e0c3a084c2f90c0a53ba083c8070d22211c11d40e78676009c08e40d78d221dd440388470ef2193c28c80d728fe50441a88fb1202a4ddc81d81090bde17b40ab8481047102f645c957b293902de8b1823a80171bc400540b38ba24044046409d813a586450840af8916222204ec09d162502a609f8382813b0de454d822105b60b3c10b9056812f04cc83183cb1dfd02562ee83f081271a9c3698641061246b4049868b0d1a303c5228b8d0bb611641ea8c071ada28fc60840938cb61b4c16a858f1622147457e4029812a025c014809d2a7a084c049940b145d024e04b953d0426198ca0582e7012650d204ec09d0052023c17682bd015d0276290808f0bb65a143218097013a01ec5378db909da153ca2c8213077e105c5fd88bd0c7e119433488250f9211e40a581de813b025c12b85db0a42198ca9e85af0599025e04793cb012b00a426f8a39005207b4a05409185da4d1a014c0290122023c0118663022e025401186630626045a04ac5db0a42190c19e87111b7213b41018cd91aee4cd486b94cb0bf250e2048c33d0046198c12f85dd004e085412b8d6700fe3ccc14c93810b5259041868c4f21823aac02682a703f215346fa8051040901fe19e8095015202ac05e8193031e203a014c0b70686302404e926b0bba024403f850b097a2ee40598c09004602740478669104a1db404b842301ce59d4083811f04260a6401480a90156408ca7583dd006a3d541ef944b213a4c349d4411f98120e12083c5dd0a161b242e290d70c720a5c7aa928081cf177428584bd0b7e094412a86c917fe0db40ec857c812f177425e8bb9004612d433981910c721bec2e194eb012e527a03fcc09012212f404e926b0cd220943b6807f293e048cb5180b6812f048c57b407f813a02cc604809124d619a4412876d09ca139c25e808f00fe17cc04b8bb10d863a9434b838e812f17ccb3a9679063649c4122846a80ff0274059809109ca139c25e807f01ce53ac04b809501363884b2b8efc80ff026403f80e281cf02cc604809d012249ac33488250eda12f405b83430bba0e3c2e340b7813a08ba03fcc0924d619a4412876d04a22dbca4f807f27c2048c5ca8c1f159a3044491948503290276048808f016607acb4285210c8612f41a18a670552036410d86bd18e21acc17895eb1f1a092c4a781bc8123039c048809d01b20a7c949821303e202dc083811f0cd619a4a568619077e467208fc8250eda209c1a78e410255041e4a88bcb283102de04e80d90426550a04ecc09183602dc2c7809d1bb21eb45d4409d804653a405b858f013a2094083409d816e163c04885dd013a1e5c4138107a33e1eb44eb409d9812027205bc0911812306c01185dd063e19ac412882f0f3a53a404ec3730f020d0c1ba821323e62902048c6630046045c04e858f29361eb4109940b01210276335809d104a1f243b685db0a4202cc5888acd137a1a341098555077e2184003815f16f9027633588230eee20ac37588270046027456d81df020e599405b85d31692193489d92212baa011c1538268820f46645ba409d8cd620943e4876d0bb614840118107000e02742aa83bf0dda22ac23c847f0c32174c3be8b4d16ae0bac5ad409d84260272083c8250f9221841df8061011e190c290810681cf023c2fd80e7023e57ac12c946e823f008c2fd845f01cf03842ee825128c903061fa8acc816f46645aa402986864de421480288167008c07380b3016e1b3425f889b179e45ac33185a71ab902de36684bf00462f3c8b596408167039c0258023011e02ccad88007023e199441280c1040202dc1088b7f0b9e269a108c023009656c433286cd29b223a461b42018046012c059811f2b621994366820081831b340258ba511d22d3205bc04b016e008cad88665104a1db404e8531105e1e7441187770f0244ec094821116ae03045ad421180961b344748ade8167084434580b316d23762059c2110d16376412980230ba602cc2c785a30b2e52845b340b396de190c2e6821104a6012c0478665104a1f2443083bf00c2084c9398ccf0165084612980230c961934a9688bd16962e3c64285d3059e0842129c68b04a64dac325864d29b22d2a129c0e7016e49ac5b78dd8816f190c2ed80b6845f008c22f4201811e2b6c4748b7483fb1b7400a411f8b46001a073c11f015f039c05741e79a1601e44db411f823e008c3318bcf03ce590c96481ed842602ba0f3c11f09be28e208fc11f03ce008c5e793b32a79079e0118bcf0711047e0118bcf2a7a084c08f8775105e) (ReplayFast.packedGroup 6 0x12c32d80ff0a06366c2d6874b034219fc6dc83d50235068609994c70522196c2de829f026f2504444411b8266001c47f93c11396044e2cf8a18814f122c06780590642012c32d944123f6007c21285dd04a23b6c03085ab26a1027604e8ada80b3016477191d3008a068434f86a30526357c0408185014e09fc2708406814f016402291d31abe06847718081030a1a7c3518293097e144c13a865b014e044c09b8ffd04ce054c08c811b0b7a07c2133cd5f03421a7c25f851300b209d402291d31dc602040538113001104de77191d3008a0a740044113a3a6144c32d81370226099a14ed1d30cb642ec133c00704ce0c1a13fc0e31762566a040c4bf0a26196c07b846f0a02366ca638081001109d6368871f0f720f5453081a3800e3b8c02585051c6901660d084bf0d3e141c0d1848b000e144c32d86d1232602b402c8d7507aa48142ab80cb04e9068e0d084ff2cc106860d096190916484c368822913e2144427081a300b20f5490285df0aae09d60a9867f00f222220d1c007015a3b24099865b03461c14389888911ae249c77741a380c2068a114c50301ee070e8b6845c8347001c2d591930751068636881991abe012c32d929f09c613840d186d10386068400341c782a600220e1c33b1ebd068e07180f72c29068636881a11f2e14520d0c1351abe196c94f84e105e23b8c02287210da2012c0d0900502aa138c2c791d304be13d471a8c6f2bda03dc8f280e3038e059413f8dc52196070c0fc86f7053a03c40d18dfd058a0d7c13a8efb1c1a45bc83a843d0451071e025802104fe37148658a0b0dee07e40e1868b01e20dec6fe82c506be09d479887251c19068e0e381a286431a7caaa431fa826475c4ea412b8096008203ac12b00e90c6e09591cc833304ac0cc431582562eea189c12b12210c46095889a861f04ac381423f825608fa183c12b07f50bde095927285e304ac24d42eb8256317a16ac12b276d0b360958b8c859304ac45f42bf825650b215ec12b22190aa60959154853f04ac6c9428d82561eba144c12b0e610a1e0958718850704aca65427382562e6a135c12b2a2509a6095963484cf04ac13542638256253a12cc12b1dd1058e095816284ab04ac410425382564d9a128c12b23e1091609591e083f704ac35241f1825618fa0f2d5bb1625067606c8182831304ac3aa8727076e15ac194831a802b242c00a4183981201be077800700de060c0f88a388307055401481e515b624f45d38c3d05ca060c672882510460494094876d0f021f243bb819d17c62fc4a9f8843192a2fd415781fb03a606220cec1831046469c4128c3d0d1206745ae88068313062443084d1078609da0c4c189274a30aa0f2c1e508bd0856221827283cb00a42ee834303ca2f8c0c18825104620bc3b68781234e1e745cb837d04260b1c149824307ea2e5405b8c2083cb00a40c18825104620bc8d3819d179202dc65e419d8f92085466d802104ae177423492c519422ef492f883d1e3101be07780290306208c3bb88250eda06740f2806f1792161456d41e5830620bc41191a713d202dc4f7406f8052060c0378824833b00a41f741839e725a72077ca8501de3074011856681df04acae380ee82db04acae340ef82560cfc60e8023000e17748668021151a191c53b8f3d14e1024e4448f57114900860108adf01de024c0aa860d04a1024e0778251030606740b68092833b27dc0c1c889163628541a08251033a0c245808007079203bc36995530f9a1f243da87f10c3611640c183d5240a1a0cb6f8cd724ae3e3c27b84832235060e0778459222503be1288a1506a622245878b01000e0f24ac482e5156d035e022830a8187116488d402182da0082054c5cf00ab1a2406b4021956e030c55b8b2904a60de4010954105b62c0422c8d49027100860038b0f164e0944597802102aa177c580828f0ba20f24595847d085e166409487b10fe22044122841108264a846f081e501dd008605486a70306097c02a84f5004107a62cc800680ab01541318bc680ab01540f4888904aa060c054835104b22004a42425984a21b4465887b9068a1a0a02ac183015209646598055178d096612c8ab684c7060c2e98889024e02a4344944284b3222409380a9290a1dac3b691a70f2a4ffca3f85e3064109560c182171112001c3128b0e834f0b941a8876e8307060c0d381e9815209645ed41a7830602a44448259178e07a45e8418383062ddc0548183169a0d44172888924561de4a308b74830704ac12886d103322852054c12b04a22cbc365865b02da222450a818301522dfc0cc8b1309f23352054c183111209445978379253a069c1288007165e285476f848f2c322ddc0548b80834f04ac12886cb142a2d340cc82548307097c1288183034d02a632d86cb232616641f6872b0151096612c888906a21e6a12cc35113222c444fe9373290a049c3b5876d1f4e469c3ca947f202a0df41bf82af0392110c0788262834f2cbc1288379034e411a12ac2510d96196c5e389e709f22f6a010cb2f0d1200842e988b9001652a4ad289e680432d345ba89e100422df20d3c3790b1e550416d830b1a82413480785d3034d094e0c1825184a22cb41298ab715be19342a9884904aa134c8b1947f0476181c9c2425580522cba129cb2d18122ca2128cb2d183a094459485d3165a)) (q (ReplayFast.packedGroup 6 0x5c003865b0da2000404080ad014e464a040d2e100c10006004848b298e005c00380130da20884000867f24ee452c0398dff04363a14029c14f012d0006004848b2636531c32d8d9b002e001c009804b236a4d44a4695d1070e014c05691fb00020074a37405388aa0bc2000c1330442001c909814100023e8c4d88a29027e288200cc0072916098ca8c8b992c1e02b200bc0190096005c004848b291647640998503298e112c32d8d9b0a0e0cf408e84410d7216cc0f84019802e00242458503298e196c36881330896140c6cd85070032044402986a10881014e15490a908b900660998d9b009604341038d82802f196c0048503298e112c00b80190a0e08a40df833d148500669e38c4701ee512200bc0090916012c00b80af00421a2c2e994430f462aca00bc0090916004c0258a270102084c00b925913bd005e32d8013002e00242818d9b298e014c2458a2700320204109804b00424f043458db31b2e18244584081802600242458017010636e404040838012122c00c865b0a06366c00b93c1000e22242cf8db28103278c5bc8b1326e62d3a00cc017236a428400440178012140ca63848b0cfe49dc00b801880a7112c07e885720a90066003961d015e468200bc65b0012140c33f8d9b0916020c00b83d70012122c33f85030cb6366c00d88892dbe01e200bc0830cb6094c85d81368013196c368804523a63b8c00b801900620ec41d9805324a6020425f85012d2e0c3c00440819dc6005c029813524a6006432d82730062387c0a981792d2e04742a383d480a704d40258a5f002600843458ee30b1e011450280bd141500660408017026a474c022809d14be06141eb80530031027600b8ee30cb6027427180b502a6507c08c83db0a8207c205ac017026a494cac38178813b005c9298ee323a6011432d8d9b0e920dac9029587038d020600b8ee3016a0eb44e94017a3a6005c06b402da8062ab4571959315c9005e77180171ffa02742f985aa802f039477180130da2005c01686bf0ae2143c2d5869f077100b62238ee30cb61b44a6380e32325005e07291d30756001c0168017008a004c02580210d161bdc328808121a22a648e392b6810300b437b80171dc6474c022865b01f603dc040929f01fe044c865826120dd044e089840b2196098483a41139b9a09846ee40fb8dee03ec6e6826d1b1903ee75c840b2a7641d2072c02d1dc6474c0228185080e297c02c872700620c7ca5d40e383120bc2016d1d3005a470c61980fb200a006c04f81b501ca387c07140e58a02070a071c013008a005c025865b0da24a7c51991e5140a0b6c739409f8096196c0d2964d0e6a4bfc0cf402dac2a12fc016409d802e0182016c02d000d01d60b78dfe805b2844ac78a0e802f3b8c009865b1aee4954110854b002e027c02c826b2606585200bc0131dc60884003804505b6152c2a486d10f7249543a682250dee005c4b892d4802f3b8c3a68013008a088416d80070a96495436887b9044a1bdc6bb93f10096196c351929f09c6054c00b91d90519005e0bc8da321f1004e00980171dc600b47fe94c724ba01d4627872726ae16aa03ac09d005a531c28080130da2369413e95ea805b0274009804b0cb61b4422580e30a0200b42ef8da504b209f403a807a805b004c7028c4f0096196c01691d905d500b6009801723a63b8c07184e31c0a054c01680450011038e00b8ee301c659842d540e3802e02748e9865b1b360eac022962305f9027604e801700263b8c04f8c4f0e4e255ca6340af91ae26ba04fc6d10f72504a04ec017005a0164009805f002e3b8c2a582230096196c17b40599c6a001a016c013002e474c771825f0096196c36884f5258201443a69615080e491425f851305ee088c3dc854323264b8404292af017e078c0aa81691e6603940668045094a434c85485bf229a072c8558067055a3b447a08041013e0e2c37f84390465005e009848b25c2004c24586d100b2141c12a8d79002e0ff4245813326360c2c4a0880c802f122c00980590a0e1b4412a8d790266140c05794c70896001c1ea802d0cfe117407e8563013a50046c38dbd234237ac00b822e805b0164245800701c647bc2cf848b0266196c2818d9b278200b2071c48b0266004c02c8503015e001c0718da71e5a102c79a40e38226001a057d4c728264c5c8d892770af2586c62740598916004c3688059097e0d0c12a93d2814f0c9c17f4059891604cc1a5848b263500b66d980ae802700b42458059002603d407e80f905ae033c06580a70f1e1d548f68ec92916038c25f96a281c7122cada867f03cd029e016800700b2004c24580fd01f2032c05692051732054c1a5402d80b2004c07e80f9019e032c5d692450032504c3c781a28033001c02580210d1638d490290f102a605e46d189b71372471c4dd401380b2271c009804505bd004e02c801309fe164c34f86a3277e271c32d8c472632038a009c0190da2035406f84e10026144200cc0070916029c00c802d1b0247b41eb845d0159029e4e3865b01c60d6c98c40598cb61b4402c82910642029c07f94c70236112c288411b9abe01641908291014e0bcc13f40ff8096138c0f740a7814e01145e780a71dc60114066805906420a44025865b0da216ac2ef825921a616f40308281240a0b22053c0a70916032c02c83210522) (q (ReplayFast.packedGroup 6 0x23c36140f583e2046c0f588b881e7366414f8f16814b08dc37f404b8ba2014c9d6401f803e012c0c4806d89160112025c0af003f048c036816d0daa12fc1a081b903ee512428880f720ca01a40c880b1003a006c00f804b06a619fc0a9845d2362427c4e5844b0b0e07a444481271629012e25f806d024651241a081b90daa12fc28880f702da02c400e964904de1174419844b2306012a036c123097e0d040dc94490daa057c06680cf01ea01b4052800108350296091944902be1b5407a806d014a03cc06780cd0516140c25f8341037205b420d808f192e1afc18d82f11a1e09a4857820d2751057e09184bf068206e4a2481db046a4f1c5b2816d2286012c63084e11b69012e0b690af041a34540af937b009508d625f83410516140c52f89ed037249041a541db82460a2c28184bf068206e4a248247107606440ed8a5f0695076e1a08123097e06e4a24816d0daa0d041cb82dd03b64e2c15482d1050e09dc0b682dd0572000c2e582cd02da0a149bd90af046a057c025c04b20e10b46047952a851751249c780f70daa12fc3d54069873607ec07a828b00d10b360f48d150a3e08920abcf8f02ae4082165d12f092e3f8a164cabd0b222aea0efd41106a2077a0e5c445270504560e58113098a0452162c3152705001e2088006856b0f9c00342b387ca001a156c3e9000d0a961f18006853f102c003429d8812001a14cc40f000d0a4e1e7800685230fb4003428d892a1302143c49509e500862598020850712d40104281896e008213fc421004109f6211802084ef12b40104275894600820cbc197004109b6238802084d712f4010426789760082073c5db01cd08be19e822e8493019413b41f783b24bda0c6c5cf2b3901de2f9865f00ed00f601e824904c207dc0c6425986a22ad2129c393000d094618993d68467057ca51422f85de36ba114c33b0921008e0118b3a83a3008c0e84149804605220b0c02302c108960118b3e8437008c71c4215804652aa103c02328bd07c60118c2483df008c95e41ed8046489a0f5c0231315079e01194ec8397008c66641c7804626820e1c023195906f60118c16834b008c61c41a380462f020d0c02316e5067e0118c8c833b008c616418b8046326a0c4c023143906160118a748307008c5444179804628b20b7c023175505a60118bcc82b7008c59a415980462d0a0a7c023170504de0118b5e826b008c5c2412180462f7a08dc023188104660118ca2822b008c669411380463382088c023198104360118b50820b008c52b40fd8046292207dc02315a503c60118b0881df008c5bd40e580462c8a071c023154d03660118ae681af008c55f40bb804628f205bc023162d02d60118a7a815b0cb4a4840a78a16008204fc0f1054a085204ed005010a056a040d4c1017501c6a6092f1168901be0f88f5901720eec19d80b904ae0a0a014cc9f000d008e0148023033a084c8db4023830601bc0388115030601c40378023004213244c1923c80e3008c8c285d3135a2a72037c06f181200a459e8acf0c8e1a341598b0480df036410995430ba2502c558406b867a15b40c5402380d601bc0118d91000e06742d1821305ea4b243ba8d6b158101be0358c0900de02040b6807116610206037806b0046048410980ef01022ac42e8809d15810206964858f064501be0358c09010201bc01194a7143e0276503855314c902060358023181202045988aa115722cdc3268689125a36aa040cc09215e01ba038c02700d6008c50f8647141e148476385e12562001a035c09d010201ac2ed809f0686009c06c8213014e12fc14380711eae090c0568b0b14462b52056c0ad08f62aaa056c6472982077c964409f80d6281c2a988490052027c50f40a780d62ae42a9884900522cdc04fc00b09a61814a3f4081810202765568007033a168c9d9408180d6198c18682db01022a442e982cf1a824c12040c2db0aa600a40408aa9020a174c6a086e48103154c424879705ca0d44269901528fe0204a94837f05a24adc16584430392225c15a406b9812198c5988abb022e0b946048ae303da193412f834303321b3459e806b06a259040ef81bd0a4e0bd4567821304ae1774149878b0531025e166802081072e7c60640818c8e07ac8b2406ba5f6208c8d380b7105d014e1e480068097060c6114019a31a008200bc68909922e2441a86192ae5004e0c9825703ae02e42e382970a4e5822004c07f060100060048007002e006402580ad00960064004800109c2138c00b848b0026346c3938ec90066007ca45821f064a2224389892702b1012e00084e109c600242458d810096271c035404b8012122c9098019000213fc2718017000e004c02580830cfe4b8404080891bfe018c0668f1b012e01840294097a42627b40da833d1ded020600480830cfe00242459213002e004c8fd8dff1e36006c0408a26810700242459213003200042708017000e004c02592e1012e020c8fd8dff0036007c04f8425036a289c7368a24812f002424581408107020c04b840921de41b41368eb6812f440483d826d1da9020e75e90f504da41ca040c09f03690066004848b0002481499f95c9002e51041a5400180020f54004848b0002510498d801700325744099834a8033002432d80010916510498d94c7002e4d441858541003204da000c0090916) (ReplayFast.packedGroup 6 0x8c12580910d261a7c35085dd2366288c0bc406f95b6026434680210dca486497880170166008c04882170bba04da00bc09900421a3437287cb002e2b6c56e868d01b602cc01140178312003c04c80210d1a20dc3fa95510042005c007809905ce1a3441a92cd0f421bac3e1808f245a048c03781812bbe0d1c36485e10c1e0dec472406f850610541de8f0880bb21d4311400f82b6003c03781ed0d9a017416a400f801e01be0ad809900f601bc098407b803e04ac18b865f0be61c7c6428527068e48bc12182c50b95003e0ad80d90042045c07180990d1a478c1098db900f6003a04cc0fb00260622048c68b07a202444b58ee10449022e290808b013202e204ed131029637ba04dc0f31e29026613e8bfa80ff36847a2814b1e5d01ee03785e1062e57ac36680f7011e42a407f86c080df42bc0c4401380fe176c009405d80de008c010805500f6099c345805d030901ee02a818280bb015441a87db00ba089463d93610169017634a869f1db64f3420a84c300ba09d2037c0d900aa02ec02a802100de01ec29086950d3e06140bc8139059e187c04780b5013602640bf87f081371b0436285e1068e1e6204cd551030501ee02a807b0d1a026203dc06f0a425a1402a828d00f6066c89380b904fa162203dc05501f901be13380d903ce026c0478267004201ec34580550d221dd407e852100de558c893407b8042099c345808f0d2a01ec3628347117201540bc407b80aa099c3458521098646ec20a807b1f1a090c2f081790d3e028a04dc2670d16008402a86a30d3e041434891e30f3a1e2404d8179216a02ea04dd1e3042647cc05d40998166061202ec7070169015600b80218ba203c200bc0b7097e09ac078801702b61a2c2134017802e12fc1358021031613140cf40218ba21a54261808f0d8a0d1c25f826b0d161a7c00986a30042015426281a511fa2b3202ac26b0d161a7c00986a3037a23f456e40218d161a443ba8835259a008426281a5018226f40a782612379008656e92b501dd005e25f811504d5004e00b80130552008405b815902b60154078401381b201742e980d7002607bc81d801702b101de167879d0ebe01da048c3d10b4101fe02e8023042e175c078811f016d01de295919080c30b3c8a4405d8026038a02ac4c900a655ba021c46d05b100c61e883c68043065c00b826b0042026c06380d101a603547218113055213ba010c01700620aa419e826b0042024400981bb0afa02c4ae08bfc806309ac00b803104fe044c140845729b900c61358021067a02442be8bfd17f600d419a80a71ea24bba00bc33d002e065c135809103f60084018809b0afa0172018c26b032e0cf408982810d6e3e4a010c26d04fa0a0200bc013042a1a2c00b801300aa008411280230a32590c1194021802601540304017802e325c00980770486010c20a81e70d16015441a80990bc216f403f802101b2028c01840998d16170c28b809c804300840864077808610540f3868b00aa172428b809d1069005e00982db2b720cf404782bd0d9e0d8c00b948c80c316bc101404380c2079c3458055067a1a4441b88350eea1f8c24f818101220ccc19a8fdd05c618ec02185c50bf24e0c11280770046146404e4077875e5452030c01303ce1a2c04791bb106e130c3f1948d093e060403080770a5a170c2f0809924aa12e42a840998026045a03bc1e7067a46ec261868b106e1f8c24f8181011e026403b832917f61b1434a857c813b0894a6880d680ef0cf415e801303ce1a2c41b87e3093e060419895b92376130c03081cf011e523412d80990486015418b80770d2a1b042f085bd00fe027401a8101030e4a4405580e5098a133c0e3814f0482259a055c1a5232a2b7204ec68b097213b203fc68b106a0894011884501ad01de0fd9353093901860478055067a096c2df85c10d921b041948695057e4e0c0e5815300ee15b436d933b00c216a49d44077a3d2098c0dc4055802601dc02a811680bb0c0c01a86b7014d0156b3a85f31db6023c67c403182720682010c16f018a068a00bc38d1389004e009802704be0cf42ee8d670012095c03f9643027616a49f4805d061a01348608eab054e07e42a6809d1be9004e00b816d0042063c0c98013015a06642ee8e432b7e4d4c0af40139c22005c0108197030205b401887df109217740098c77082a17846e0811115b651fc0b44031a432005c171802102da52c42ee8e43047a0c02010c33d0042095c1994021802e12fc15d8123067a15f4010834702da41a4177805480430d1c0108017097e0cf406f831900624e0c93d40318062048c19e8017097e15f402ac149002e009c103816d1c86008c7cc8baf05c617841028111043611f2010c017097e0cf40dd8017097e05b472180ab00aa029c010826d0415015600b816d097e293200bc01704d6065c19e825724f60c44199809b04fe0d8436b401782b2009c01185cf002e1a2419e85dd04ae3e641ec833303a218ec1a384a10d62015200bc15b02b206043448027040e005c63b85e103b5005e013820702b206041a3801683b71aac41a419184ae08bc2ee860b14fa1784163815f852e2eba090c2cb2249044e0cb826b0505015608981a500aa04820a9c0df019e035463141318046081cb2182250a32007c0788153025602dc234813082a7089429e815881ef)))) (q (q (ReplayFast.packedGroup 6 0x2c54233804b160d025e007800d00ba44b424582db21be4344aab8087154a0b3c5724087801e0a4480c911b2826013a039cc31009d01b6006912d00ba05ac0b88d7b261a3e3c78d9021056e50fc418405d9112006e00d805d1bdd006e0aa8dff23f6022478d801b019605340ab405da04201cc0aa815d1e024c0478d404f801e2c2c5928b1900a6481c3e687ed0f6a1f0c375804f167a176c29085d1085a01bc20a8b410b8619742d292bf21723eb4276935d047d013e006800f00a62ba42ea80ad1682149c43a804f085a466400385e1082a2aa41f08ec70d35013e2e788750c1501162e885cf1779010e007800d06761b2c32d82570bba0da44d4401f81522aca006c00f0da6013c006801f0086176c04b868b02722bf2021c04f1565007e0278a10801b013c586800f001a013c5598309111204fc02280af06822c4c2e7801f1622010c135858100ba08840f28a9b19e2540a02ec00f003e013c588800d0612222455980430bba02ca022c00f009e003458985cf15660c24444801f162251d45648b0d1422011402e804300d90176022804f1626173c11081e519de22c2022c00f001a013c1848889281e284458985cf28ea2b243ad817b18d2079467888b0803f003c027800d0612011433f801f010e0f5402e816d02661c4c58988751e59021e007801f008a003433f830900ba0cfc0b685df055602ac099901702c601fa02ec00f009e2da400f80011632292c559404f809e0174093800f001a0c24444404f801e0034184804f024e2222036c00f0da6025c34f833f032e06e2027d443001e173c2e88045001a19fc184804f05ca535c1df806d0e2227d2036c00f001a011433f85d10b9e013c17294d7077e4dcc388967a809f003c00680450cfe2ef46dc94d30e210036006804f015e021c027800d0266029c0348f170522286a034d5a71e35013e0538069009e2c8459281e90a7a174457f404f809e029c034800d143e406450d404f801e02d4036804f016102d60068a0681634ffc58840a780d202c42e780a702862c643ff8b0c814f003c05885cf00d2013c05a8661016e003405a80a7009e04cc78d40b580d2003450f800f009e02c42e78689016a02de0368b1d11be2c4205ac00f009e02c4a04800d026602d468883d51e2902d60078889001a04cc19c804f0da64b3ca078edc8163003ca04800d1431013e00f804e814f003c053806d2c3a0034099801f0162026cad384470cba0bc2058c00f014e01142838069049a0f54b11837707fa58ca053c00f00d21b4c22d8cb508c20cfca238390812315040f14069a35a00340348091014e050c52340a780d20244006868d0286029c2e88a70812300345084069801e46d42c7806901621a3404885d128120034539800f010e5024a0980010522030a058d1ad001a2822053c00f00d246d42c78091801e196c0534087801a284a034c00f0002013e0068a16806f0f54048400d801e0d04369839b001a0a140278459001e00341a086d307360a1401b804f801e0d0403692f2806f003c1a086d3073600341428085008a0de46f790211d4e00e43d38f8f006e1834007403782ce0322006c00f008a00340b6848f001e013c006816d08b20d04369839b05ae1ba41ca82b7006e09e403481af036605dc0ee9181217647dc0438cb50cb61eec4e44087a40a5b7a01bc00f009e00340b6845906821b4c1cd82d70dd20e5405b80b1010e09eca4c80b3035600dc1ea90411f1a2d940904037801e0d04369839b001a09ec059804f02da116416b86e9072a0adc4e48037016a49dc3aa8752810f00341a08086816306fc0da8177036e2552027c00f06821b4c1cd800d05ae0e54022804f20be40148e780b1037e23241968954801b003c3698341072a0e6c15b920d001e00341ea83410da60e6c13780918e26444a006c00f0da60d041ca839b24ce0adca0480912a92481405c95c90e5a06fc0da92692ae21a7c8c191ad0a82003205cc00f06821b4c1cd8395056e0b74a049205275e02dc62583d7208202e48d68c19217902e600783410da60d7432d82728123003ca04800f06821b4c1cd938b04de024205ac9c9016a0f7c09040b7801e006c3698341072a04bcb6f8176816b346c74d89c88167003c3698096816340145f640ad8b2222d2055c2a3001d029e9f6938d260d028e14c829d1c1502668ba829f1c35024620289c880f7065caf14009867a54c42ee800904ae0c04634823d0665008e007865d0b4a1a0c85c95fe8043003c340865d04a5004e6f89115053e4472007c189001e004c03d81590046007c010815b0ffe039203dc1f100420582011c0230311017630f862127f90156688805c8047004c010800f0046044456d800b02d1008e01080fb001e015406b81eb0046002c07a8134804705bc08d8653033a1a3434887a11c621e243e185e10bc60fd411282430a4e57ac2e58023082a0f442164055801e07ac07d868d004201540b7811b0ca61a4471887890bc2178c1fa8a590449015600781eb01f6015403d81a306860154511407b868600840058a230231005e90395e900dd003e0c480f1002e026400780210682039404786cf016e1a3441a92cd08ce48fc84b8b61024609ac26181b914ba1b12037c29103d2001a00bc0f1002e003c0379097038501be03780990d1a008400782e7002e1e84375808f0166) (q (ReplayFast.packedGroup 6 0x6e000801301d6006c00080ff02761172009c03f002e004c280801f028636a40104013802602b4025803321c200dc1488aa5059e02a201bc01302dd00ce0098017015a012cad3803302de436a019c0170096569c88f8033006d007e00b850102c1004e02581050026401400f803f01ae03bc05285ab0c66177c158815f04ce0c84957874d0196033c1438406803f01240428359014a039431982090b55004e025806f002e569c00985ab11961504090804b002e569c009803f01ae01bc2d588411f2e152c465810505360cec05c801e80df03bc01f404982960122025c0d3014a035c01f404981f20214802814e807f116400b4039809e13345994037820a013a019c4c309a2099c01b402b806600ac00e8302806f035c287402f805e00ac00e871d04b61712012c08302722f0a010c17d11a5007e0a4910a800b028c04c4003804a005c0b98075006e475c002803f003e008406a803900b2000c4ab872701ed00fe0028037004a005c0b9800121e2000a01cd1d70122509a002c025002e05cc00240378262005c01b8ab928221dcc3e78b11004a05cc0b280751c3241147d9847f0526179201bc131004a005c0b98005003e05940aa80751afa38648228fb301da00fc0fd81b103523b447fb803921da042c37986f50df24a6c9e287010e1620e401b95ee807f005c0b9904501da05947d98d7d02aa06cc0d5826b1da23fdc01c90ed02161bcc37a86f925361c043858839006f0284983842b28a900b6583806f15fd001600b802500ea1a4c010800501660f5401b4005800a005c01280750d260084465915a800b176c3894003802e009403a8059009e00b4444800502ca04c406b8021080e475c69b80b3000500b601680378e26456a016c155002e01d402c80f529163cda002c04f002e009403a801f006e0594010802d0007005c03a80590b5615642b885770006380481791611f3a42640e280ed055e17a4113800504c9000e00b80751f6600fc6e18dd51c3a071415785e90092089cb2d80e91bc6362c056800304be20a46ed404983e607d46a98dca807f00fc82290ab2312071407682af0bd20992016c01700ea01640b683df005a04b40978523149e054c02c402da3ae100a00fc017012e036c8c380d9009e007c0128017012e01d40168e19053211fc3e487f1299a012a016c0ab00922ae2007c5d116050006000800e801b00340164083801a020a049c00d012502f605e800e823b04740074171801a0ba4007410f821e003a0b7c00d21a105b63dc800e82d70034aab4169801a270a0b3c8f5001d058e258800e82c311cc007415f88c6003a04ac00f001a02520aec325001d056e00695be82b30a3c00741578e0a003a0a7c00d17ed0536974800e829700348184149801a3d5a0a1cf61001d0506341800e8277003465d4139801a2e7a09bd413001d04d600687688263297c007412ba6d2003a093c00d1b3d04860069144823f00343b3411b9bee003a08cc00d17c5045e0068630822b0034a014111801a2952086c00d2c110426b0c800e820b474c0074101801a390a07fc00d2b8103f600689ea81f7566400740f7a98e003a07ad2bf001d03ce771800e81e3429400740ef8d0e003a075c48b001d03968ea800e81c71a0400740db8cf6003a06cc6cb001d035e368800e81ab19d400740d38cba003a068c00d155903260068ae2818f003445440c5801a2b6a061c00d15b103060068c2a8177003450540b9801a0dba05bc00d06d902d60068c3a8167169400740b1801a2e9a056c00d05b502ae0068ae08153003457240a78cfe003a052c685001d02760068a94812f19f40074087801a2e1a03fc00d158501ce006830a80db003485b405d821249d2026c2c1001d012e0068add156a012632981de804b003c02480251e89012600b804b00923c440268f29053236844ae8f40809b012c0248f11001a40c43c7404b8b1e005c797807f053a3d04b438f288093005c0248f29053236847a081750281012679286071e8d007e00f8b11002e0034185800f14be284200fc00d15b6007c0068adb0092012c3ff800b1789012e2e88bb7001e00342e985cd15b61a9c00b83510212084cb098db90cfe45341b780e7153501260068adb17920d4434c8ca8806f003401b4041801a2b7201bc30b002d008e00696c68037003c25f86d10a2200341b7833d1976570425f81e125de006c11782ed0ff2563200dc00d06de32ec19e82e0802f003c006801b002e446c2298455298e32ec0394017802e006c06792af1bde084c1f0809d053e27241079078803701b400b80490046101488d801b1392152c04e401b80ba44b403680490046101488d804d00ce006c0b58171200a00dc7c78f1b1d4e03ac81090df020601040e282a10096021c15282b30471012e896805d02d63e3c81081c502e23c6c8028ea70082005c028806d0046013400d81f3043e097c418838b0456012c5904087849e0ab4124404980da0134033801700ba44b483c8c4f0442444c8f6825f223627241cf816b02e240140288f8f1e363a9c81082230206012414a81f3014901b6007801700ba44b40ff848b25264a5406e80e105863ff42788072806f003416d825f200a01b47534017806e355c00b808d15fd005e0078037035a025c2ef805d225a122c0258b1116660a4400b911b077e1bf2025cd57010e) (ReplayFast.packedGroup 6 0x82014c09d03825302012c017067a006400682130d12034401282211522176c2e98dcf00c10096559801f00320034109868900662aec86e803115610086109865300ba031401080aa80471a443ba94c1140d007e00b8019001a084c03280050046039c2ed85210e2235dc66c8dcf09da314499a802f221e1784a8280dd00560cdc20082450c8a529c7188cb70052133400f4023802e003400282211c0a177412b806d021a3ccc1148057065e54140eb4021867600b40cb81810992212c9e74017803200341098689002e1a448f1877529822aaa00bc019001a084c2e785d1002e011402e80c0802f00842e88025001a084c00b8023069d00860128013003200341098689000a08846bb925527e2008401a85d300e21dac01191a701a6147c276821f03fe14a42f095a30d5900d634891e30eea530403888b9010d008634485cd100e211c0a68020804b049c00c40238ed6469c00c92ad000a02e40118f0b0d59008e3b591a700324ab434487750d221db43ca8851001a1784301860521d60df401195eb016900869568f65164200e4919401380320034109801d000a058c0698645006a004c25f8267004200dc040876b234e48cc95680768043004c01a801d02c618dc069800d000a039c0104013806a007406b8019001a084c0028013004a0cec16a402582c6191407580370079004e0b180d704aa034c0958343189e06fcb4c8013004900f606b80810ed6469c9f79232806f047c0b180d3022e178c07e812b023208c409c4035801a084c01b803501021dd400c8689294e1a4201ac005003a00dc006816301a6495401a93351aee0884322801901e200f494282d2807b03c42618131006a084c01e812324220becb2b876b234e3f0486b403d826212fc9b84037806e003400e822102c6034c92a8035266a001409d8e132bd500de006801d02c6034c92a8035266a087c9f882210c6603ac06b8c430af6595435086a323fa45c46c4854e8053281c01480ba806b014402f80248067005c006402da40200b402d8057036900b60808035025a075200bc21d0bbe03d49ae811a801b003443a8db9006600b400c8017001a1a241648b39255a195c01b8846806700b42ac803300321a2455d90dd020d00ce00e80d302c6005c032947d02ba055c34980ad01c611640b3954900c6584494a8dfb218a065401e906a805b36e406440178032005c43a800c802f36e4020400d803a00b40b1863701a600646dc800d068e049c00f80330bc601042e78e2700f6005a020c0c906a22aea019cabd06a202a2006cdb9003a00b40b180d3003243740198109001a567c85f4033a1ba001432280d300321a2434888071c62211c03985e304760442016cdb900660b9402080190ca600b4002868921ba002c5328807106a1dec42392cd0bba01249368e31060a178403780690c5220f4121831d00fd01261a38009029101060208db916dd0106019801914ca002c90c94c11b720452019c0191b7201cc344804527d900b60028019017636e4503800b0b9e159a00cc005009d00560fa8014800b00040028019005a2c7c5989097160900b634585cf04022c4481a8b0c800b00cc00c8001000a010405584c52ade014c0614005803a000400c803308d21a2c079806308b201242ef8159026e001443087cd0f961ed4720802c8093000406c808f294e4eb43d080530dd62c0c0b491b3237900ce00c800116222c3484b8afc803303cc00e80630002116400c801b2a924c241ea808f1b72017c10f808b06350066079801d0092023c09b875500660bc4144801900fa30d4752407d826e00cc8f683b70eaa0a0434f8a2a80f3038406f80b701f501de2688b2080e701cc2f185e1157a034435380770c0202b411080b902922a44167905880ef034c2c640738bc61a242f0807317c202c4af38601169e174c51c833d0d221dd4a8f807680e7178443a807280eb178c55e40738b9e1a2403986010a7501ce353806d839a177419d825718ee01b4779406f89020102034c49318ee3b1c12b815b0c765082032c1550039004e03a801280c705d4009405981b6004a025c0d5002501260b98012807f029c009403b84d60c4201bc609100d00ce2fe845301ed00a60d395a123520be4a7781c900ca027a012c0eb005100867cc8e1104ae38140ec8e44803b01cc009401b802601640538762802f281c1a880ba8027004c00e801b02a2588c00b401d81d600fa00dc03f002603ac444801301d6006c099801d004a3b7406b8141000200840198a3507aa3c546888aba806704fc0208351009d0086012801301d6006c09980011e26008407f8088804b004c075801b015d008600d8078803b004c075801b015e004c075801b0266084400980eb003604cc00e8f1300023bb409d84051e2e3b7404d8d991282005c07689f30a063e5c78f803b0906010459089e51f4e0ad4116401d8026006c0758133000200740348001002603ac00d801d02663b741088d991e2e026c00b85031f2e3c7c4a08eed1bae120c21f89f3008227940a38fa6803b270430883510269006e25f801301d6000406b801b2c3a401403e808928824b848fd89ed1bfe3a140da80cd01fe5a8c00e833d250a09746858063004a3e1c4ee401b802e006c00980eb111200040278503114a240c049801f0d5204742688d130b6a044a00fc2590081))) (q (ReplayFast.packedGroup 5 0x740068005000e002c0078011157602cc55e92ad234e483c55840119566013c344858f0a62173c0398e310c2e34449f5400f809e1a24109858f024e0dec00780731576173c40a400f809e1a242c780b3157a178c893949d1521002e002800d003a001c02782130b1e002c55e85e31bca0e040938a91001e449c55d400f9566013c344858f26c22ac2005c005001a0074003804f0d12084c0598abb0c02173c503937700130d1c0048126800f013c34481550b1e0b94329835100160dfc8298de510b21e543cb879300ce1db43bd87b3234e50447d8947f008e074c08185eb002a004424084830c520e8c003400b86a20b9434481550b1e22e400585cf001e006400d8ba124121814867401b8b9e0d440fa801b0c0a51141be87430f2a1cec3b68219008e504200dc1c906a2194c3569517108e212413896810eda1dec26a874728221c6c7d8401986a2178c1d392ad00ce07d442388490eda1dec40294111f62011c081821903fa1ce41d09110801f173c1a882e528d2205c4bc921f0c0a211c424806703ea07143b688052822011c081821903fa1ce494d928b028a0e84b3f400d801a003c027805d001e013c344800d0052097c05d80c5000a163c00980c323c601fc01380c907a2316409e881110061dd4a4381290c1614fc0c685eb22a5003e006800500b200fc00780bb0026478c03f833d00321a2c30e826b021e07ec2ed80c88033478c03f80c3018e163c014802701923164408819080271744061400f8002003400280130036285c000800f0031006e00d8013001a0014507803f0b1e174400f94c100461dc430e86eb021e37841e08a18803f478c504401b8026001400f802100f2004c1a18001001a001402c804b069e2b1c00c876b0eda173486e92cd0f2a07ec8f980b3232e152c22c8251048602fc00d402180b2163c2e8801727b64fb43fa85e12aa203da00fc013001a001400f8019803240fa00fc02721b9006602c80178d1600ea009c00d000a00fc056801329821dd490c8a05294e599434891e304d6347c549819700d5004e01f858f002d0036002803f0b1e0034056801301a22a4400bd55d0179004e027800d000a1a242c780d11522004ca4e80b300e900360068005007e1a24345861d0d1a013c4508aab021e010c55d821d01150036002858f001a013c00981710bc24fb42e88ab0801b00142c7800d002738ac55d400d800a02cc2c78abd0ff62ac2002c0190d120034109801f000a008c2e785d300262aec0198a9080270064344800d0426001401185cf003e017401480330191001600f80170026006400682130d120074002802500ba00a40198c4f09b6) (q (ReplayFast.packedGroup 4 0x17442e78001003a00341098005009600fc0598013009a2c1c4568459008642ac001807904a207d4023812522e60ad40fe4009800e0024007800100220004002803f0b1e11646be800a802302b4002858f02d6116480e400f801e0014006821300b2163c02181710bc200449f6401380b2004c0468afc801f0034109800500b2003c5088ab30686004c02185dd20362b22009c0171421003e0068213000a016400780430021003e007800d0426004c00a834315622b1c2ee901a802b015450c4013801a084c021400f801a084c0078043000a016402a80118d161a3401d8a08801f2aec50c834300862b3c346834920361a7c5114009800e00340028009001e004c00880c9018603142c783d11bc240ac40840118b1e182c40893e100fe009c05d400f8bc2003c2e781710191003e2f080f7098600040558213008601fc34693068013000405580050b1e02742e9800900174fb498385e1098603da004c001000a00fc9ec4007801a00142c7804f0d12001c0628009022a027405985d30152178c0618053086a1e82004c04f01a2194c0068213000a002c06485cf001238c4002800d0426013c06480090176031402c85e1018601a40cc83d107aa02e422c913c8013002405d400b8b1e02cc054800b224e049a005c0c30ba21fa2003c04f0d12) (ReplayFast.packedGroup 0 0x1c00494a7000a000404a85aa8003001c00494a70ba6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36900 : (runProg 6 (evenMask 217) (s36900,get4 s36900 0) p36900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h100 h102 h106 h107 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36900 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R (R Z7407 u44 44) u80 80),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4893,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),(R Z5527 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2876 u120 120),(R Z6858 u40 40),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4080 u14 14) u102 102),(R Z7578 u28 28),(R Z188 u84 84)⟩,⟨Z1112,(R (R Z5024 u14 14) u107 107),Z1112,Z1112⟩,⟨Z2202,(R (R Z5711 u102 102) u106 106),Z2202,Z2202⟩,⟨Z3118,Z6969,Z3118,Z3118⟩⟩,⟨⟨Z387,(R (R Z4331 u91 91) u106 106),(R Z7725 u40 40),Z387⟩,⟨Z1361,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1361,Z1361⟩,⟨Z2482,Z6239,Z2482,Z2482⟩,⟨Z3373,Z7089,Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4595 u107 107),(R (R Z7833 u40 40) u44 44),Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z6691 u44 44),Z2659,Z2659⟩,⟨Z3591,(R Z7244 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R (R (R Z7448 u28 28) u40 40) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4922 u14 14) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),Z5576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2944 57),(R Z6879 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4132 u20 20) u84 84) u91 91),Z7615,(R Z269 u14 14)⟩,⟨(R u7 Z1135 7),(R (R Z5066 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2321,(R Z5742 u102 102),Z2321,Z2321⟩,⟨(R u126 Z3208 126),(R Z6993 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,Z4391,(R Z7752 u28 28),Z436⟩,⟨(R Z1471 u30 30),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6407,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7135 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z649,Z4665,Z649,Z649⟩,⟨(R u1 Z1666 1),(R (R Z5433 u91 91) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,(R Z6743 u40 40),Z2680,Z2680⟩,⟨Z3627,Z7270,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R Z7476 u80 80),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R Z4966 u14 14),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1996 7),Z5652,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6897 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4166 u20 20) u84 84),(R Z7650 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5788 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R Z3258 u125 125),Z7019,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z512,Z4450,Z7774,Z512⟩,⟨(R u126 Z1542 126),(R (R Z5186 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2589,(R Z6495 u28 28),Z2589,Z2589⟩,⟨Z3498,(R (R Z7163 u40 40) u44 44),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z4750 u14 14),Z705,Z705⟩,⟨Z1713,(R (R Z5462 u91 91) u102 102),Z1713,Z1713⟩,⟨(R u117 Z2764 117),(R Z6787 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3674,Z7314,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u100 100),(R Z7522 u28 28),Z88⟩,⟨Z1077,(R (R Z4994 u14 14) u100 100),Z1077,Z1077⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5675 u100 100) u107 107),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6929,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4215 u106 106),(R (R Z7693 u28 28) u44 44),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5120 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2435,Z5852,Z2435,Z2435⟩,⟨Z3322,Z7047,Z3322,Z3322⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4528 u102 102),(R Z7811 u40 40),(R (R Z570 u28 28) u44 44)⟩,⟨Z1582,(R (R Z5247 u100 100) u102 102),Z1582,Z1582⟩,⟨Z2629,(R Z6567 u28 28),Z2629,Z2629⟩,⟨Z3545,(R (R Z7197 u40 40) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z4776,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5494 u91 91),Z1765,Z1765⟩,⟨Z2825,Z6833,Z2825,Z2825⟩,⟨Z3738,(R Z7356 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R Z7427 u80 80),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4907 u14 14) u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5534 u102 102),Z1821,Z1821⟩,⟨(R u56 Z2891 56),Z6863,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4088 u14 14) u107 107),(R Z7590 u28 28),(R (R Z192 u84 84) u100 100)⟩,⟨Z1116,(R Z5040 u14 14),Z1116,Z1116⟩,⟨(R Z2213 u44 44),(R (R Z5717 u102 102) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6975,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4339 u91 91),(R (R Z7736 u28 28) u40 40),(R u1 Z396 1)⟩,⟨Z1439,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1439,Z1439⟩,⟨Z2497,Z6271,Z2497,Z2497⟩,⟨Z3382,Z7101,Z3382,Z3382⟩⟩,⟨⟨(R Z621 u14 14),(R Z4602 u107 107),(R (R Z7845 u40 40) u44 44),(R Z621 u14 14)⟩,⟨Z1639,(R (R Z5419 u91 91) u100 100),Z1639,Z1639⟩,⟨Z2663,Z6725,Z2663,Z2663⟩,⟨Z3596,(R Z7249 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7452 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4928 u14 14) u107 107),Z917,Z917⟩,⟨Z1931,(R Z5597 u100 100),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u58 58),Z6885,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z287,(R (R Z4140 u20 20) u84 84),Z7622,Z287⟩,⟨(R u7 Z1143 7),(R (R Z5072 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2332,(R (R Z5755 u106 106) u107 107),Z2332,Z2332⟩,⟨Z3231,(R Z6998 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u26 Z460 26),Z4415,(R Z7756 u28 28),(R u26 Z460 26)⟩,⟨Z1484,(R (R Z5166 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z6427,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3445,(R Z7147 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z684,Z4688,Z684,Z684⟩,⟨(R u1 Z1675 1),(R Z5438 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6753,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3645,(R Z7278 u40 40),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R (R Z7483 u44 44) u80 80),(R u1 Z44 1)⟩,⟨Z1044,(R Z4977 u14 14),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R (R Z5657 u100 100) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4172 u20 20) u84 84),Z7657,(R u71 Z319 71)⟩,⟨Z1184,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1184,Z1184⟩,⟨Z2404,(R Z5796 u107 107),Z2404,Z2404⟩,⟨(R Z3263 u125 125),(R Z7023 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z519,(R Z4487 u100 100),(R Z7782 u40 40),Z519⟩,⟨Z1554,(R (R Z5212 u91 91) u106 106),Z1554,Z1554⟩,⟨Z2599,(R Z6515 u40 40),Z2599,Z2599⟩,⟨Z3505,(R Z7168 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4756 u20 20) u84 84) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R (R Z5467 u91 91) u106 106),Z1723,Z1723⟩,⟨(R (R u117 Z2770 117) u125 125),Z6800,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3708,Z7326,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4019,Z7533,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,(R (R Z5000 u14 14) u100 100),Z1083,Z1083⟩,⟨(R u57 Z2089 57),(R Z5681 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6939 u80 80),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4220 u107 107),(R Z7700 u40 40),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5126 u20 20) u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2448 u107 107),Z6030,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3333,Z7062,Z3333,Z3333⟩⟩,⟨⟨Z580,(R Z4547 u102 102),Z7815,Z580⟩,⟨Z1594,(R (R Z5258 u102 102) u106 106),Z1594,Z1594⟩,⟨Z2635,Z6599,Z2635,Z2635⟩,⟨Z3550,(R Z7211 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z777,(R Z4807 u91 91),Z777,Z777⟩,⟨Z1770,(R Z5509 u100 100),Z1770,Z1770⟩,⟨(R u56 Z2833 56),(R Z6839 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3754,(R Z7373 u44 44),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7437 u80 80),(R u1 Z16 1)⟩,⟨Z859,(R (R (R (R Z4911 u14 14) u20 20) u84 84) u106 106),Z859,Z859⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5545 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R Z6869 u40 40),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4116 u14 14),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1123,Z1123⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z5726 u102 102),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6980,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4348 u91 91),(R Z7741 u28 28),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5150 u20 20) u84 84) u106 106),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2504 u80 80),(R Z6326 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3388,(R Z7123 u40 40),Z3388,Z3388⟩⟩,⟨⟨Z629,Z4621,Z629,Z629⟩,⟨(R Z1653 u80 80),(R Z5423 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2667 56),Z6731,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3613,(R (R Z7253 u28 28) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R (R Z7464 u44 44) u80 80),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z4953 u14 14) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5615 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2953 121),Z6889,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7630,(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2342 u125 125),(R Z5762 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3235 u64 64),(R Z7004 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4427 u102 102),(R (R Z7761 u28 28) u40 40),(R Z487 u90 90)⟩,⟨(R Z1496 u125 125),(R (R Z5172 u20 20) u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2560,Z6451,Z2560,Z2560⟩,⟨Z3469,(R Z7154 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z695,(R Z4734 u14 14),Z695,Z695⟩,⟨(R u65 Z1694 65),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6760 u44 44),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3653,Z7282,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3931 u102 102),Z7506,(R u65 Z64 65)⟩,⟨(R u117 Z1053 117),(R (R Z4982 u14 14) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2019 71),(R (R Z5664 u100 100) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6916,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4187 u20 20) u84 84),(R Z7669 u44 44),(R u71 Z324 71)⟩,⟨(R u56 Z1202 56),(R (R Z5110 u20 20) u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2413,(R Z5810 u107 107),Z2413,Z2413⟩,⟨(R u126 Z3302 126),(R (R Z7027 u40 40) u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4510 u100 100),(R Z7798 u40 40),(R (R Z544 u91 91) u107 107)⟩,⟨Z1560,(R Z5220 u91 91),Z1560,Z1560⟩,⟨Z2608,(R Z6543 u28 28),Z2608,Z2608⟩,⟨Z3521,Z7179,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4760 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R (R Z5473 u91 91) u107 107),Z1729,Z1729⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6808 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3715,Z7337,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4051 u14 14) u20 20) u84 84),Z7544,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5006 u14 14) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5687 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3104,Z6953,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z342 7),Z4228,(R Z7708 u44 44),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2452 u107 107),Z6179,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3341,(R Z7075 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z587,(R (R Z4556 u106 106) u107 107),Z7821,Z587⟩,⟨(R Z1602 u91 91),(R Z5263 u102 102),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2645,(R Z6635 u40 40),Z2645,Z2645⟩,⟨Z3568,(R Z7223 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z783,(R Z4843 u100 100),Z783,Z783⟩,⟨Z1777,Z5515,Z1777,Z1777⟩,⟨(R Z2851 u53 53),(R (R Z6844 u28 28) u44 44),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3759,(R Z7383 u40 40),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R (R Z7444 u28 28) u80 80),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4915 u14 14) u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5558 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R (R Z6874 u40 40) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4123 u20 20) u84 84),(R Z7607 u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1127,Z1127⟩,⟨(R Z2316 u46 46),(R Z5732 u102 102),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3204 126),(R Z6987 u40 40),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4375 u100 100),(R Z7748 u28 28),(R u65 Z427 65)⟩,⟨Z1461,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6367,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z641,Z4647,Z641,Z641⟩,⟨(R Z1657 u80 80),(R Z5429 u91 91),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u56 Z2672 56),(R Z6738 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3617,Z7259,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R (R Z7470 u44 44) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4960 u14 14) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z5636,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R Z7639 u44 44),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2347 u125 125),(R Z5774 u106 106),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3254,(R Z7012 u44 44),Z3254,Z3254⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4439,(R Z7768 u28 28),(R (R Z492 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R Z5178 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2581 u58 58),Z6471,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3488,(R Z7159 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4741 u14 14) u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2755 117),(R Z6780 u80 80),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3663,(R Z7295 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3978 u20 20) u84 84),Z7513,(R u65 Z68 65)⟩,⟨(R u117 Z1062 117),(R Z4990 u14 14),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5671 u100 100) u106 106),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4199,(R Z7682 u44 44),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5116 u20 20) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2427,Z5821,Z2427,Z2427⟩,⟨Z3317,Z7036,Z3317,Z3317⟩⟩,⟨⟨Z548,(R (R Z4519 u102 102) u107 107),Z7806,Z548⟩,⟨Z1577,Z5229,Z1577,Z1577⟩,⟨Z2613,(R (R Z6555 u28 28) u44 44),Z2613,Z2613⟩,⟨Z3530,(R Z7193 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4766 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5480 u91 91) u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2792 62),Z6823,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3722,Z7347,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4067 u14 14),(R Z7553 u44 44),(R Z164 u20 20)⟩,⟨Z1105,(R (R Z5016 u14 14) u106 106),Z1105,Z1105⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5697 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3114,(R Z6961 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z366 71),(R Z4315 u91 91),(R Z7718 u40 40),(R u71 Z366 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6195 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3355,(R Z7080 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z594 u80 80),(R Z4584 u106 106),(R Z7828 u44 44),(R Z594 u80 80)⟩,⟨Z1606,(R Z5279 u107 107),Z1606,Z1606⟩,⟨Z2651,Z6666,Z2651,Z2651⟩,⟨Z3574,Z7235,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),(R Z4871 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R (R Z5522 u100 100) u106 106),Z1788,Z1788⟩,⟨(R u117 Z2865 117),Z6850,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3775,(R Z7390 u40 40),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R (R Z7413 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4897,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5530 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 Z2879 56),(R Z6859 u44 44),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4083 u14 14) u106 106),Z7582,(R Z189 u100 100)⟩,⟨Z1113,(R Z5030 u14 14),Z1113,Z1113⟩,⟨Z2207,(R (R Z5712 u102 102) u106 106),Z2207,Z2207⟩,⟨Z3119,Z6970,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4334 u91 91) u107 107),(R Z7727 u44 44),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5141 u20 20) u84 84) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2485,Z6247,Z2485,Z2485⟩,⟨Z3375,(R Z7090 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z611,(R Z4598 u107 107),(R Z7837 u44 44),Z611⟩,⟨Z1633,Z5296,Z1633,Z1633⟩,⟨Z2660,Z6702,Z2660,Z2660⟩,⟨Z3593,Z7245,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,(R (R (R Z7449 u28 28) u44 44) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4925 u14 14) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5580,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2945 57),(R Z6880 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,(R (R Z4135 u20 20) u84 84),(R Z7618 u40 40),Z270⟩,⟨(R u7 Z1137 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2323,(R Z5752 u102 102),Z2323,Z2323⟩,⟨(R u126 Z3209 126),(R Z6994 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,Z4397,(R Z7753 u28 28),Z440⟩,⟨(R Z1472 u30 30),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),(R Z6410 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3433,Z7139,Z3433,Z3433⟩⟩,⟨⟨Z650,Z4667,Z650,Z650⟩,⟨(R u1 Z1669 1),(R (R Z5434 u91 91) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2683 56),(R Z6744 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3632,(R Z7273 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7478 u80 80),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4967 u14 14) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6898,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4168 u20 20) u84 84),Z7654,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z5102 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2401,(R Z5790 u107 107),Z2401,Z2401⟩,⟨(R Z3259 u125 125),Z7020,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z514,Z4467,Z7776,Z514⟩,⟨(R u126 Z1546 126),(R (R Z5192 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2590,Z6499,Z2590,Z2590⟩,⟨Z3500,(R Z7164 u40 40),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4751 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1714,(R (R Z5463 u91 91) u102 102),Z1714,Z1714⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6788 u40 40) u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3675,Z7320,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4007 u102 102),(R Z7523 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4995 u14 14) u100 100),Z1079,Z1079⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5678 u100 100) u107 107),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3071,Z6930,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R Z4216 u106 106),(R Z7694 u28 28),(R u71 Z333 71)⟩,⟨Z1235,(R (R Z5121 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2437,Z5958,Z2437,Z2437⟩,⟨Z3323,(R Z7048 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z574,(R Z4529 u102 102),(R Z7812 u44 44),Z574⟩,⟨Z1583,(R (R Z5248 u100 100) u106 106),Z1583,Z1583⟩,⟨Z2630,Z6579,Z2630,Z2630⟩,⟨Z3546,(R (R Z7198 u44 44) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z754 u80 80),Z4778,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1766,(R Z5498 u91 91),Z1766,Z1766⟩,⟨(R u56 Z2830 56),(R Z6834 u40 40),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3739,(R (R Z7357 u28 28) u40 40),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z7428 u80 80),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4908 u14 14) u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5536 u102 102),Z1822,Z1822⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6864 u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨Z194,(R Z4095 u14 14),(R Z7591 u28 28),Z194⟩,⟨Z1118,(R Z5042 u14 14),Z1118,Z1118⟩,⟨Z2287,(R (R Z5719 u102 102) u107 107),Z2287,Z2287⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6976,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4342 u91 91),(R (R Z7737 u28 28) u44 44),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5147 u20 20) u84 84) u102 102),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2501,Z6286,Z2501,Z2501⟩,⟨Z3384,Z7107,Z3384,Z3384⟩⟩,⟨⟨(R Z623 u14 14),(R Z4614 u107 107),(R Z7848 u40 40),(R Z623 u14 14)⟩,⟨Z1641,(R (R Z5420 u91 91) u102 102),Z1641,Z1641⟩,⟨Z2664,(R Z6726 u40 40),Z2664,Z2664⟩,⟨Z3608,(R Z7250 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7455 u80 80),(R u65 Z29 65)⟩,⟨Z932,(R Z4931 u14 14),Z932,Z932⟩,⟨Z1934,(R Z5602 u102 102),Z1934,Z1934⟩,⟨(R u121 Z2949 121),(R Z6886 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R Z7623 u40 40) u44 44),Z290⟩,⟨(R u7 Z1145 7),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2334,(R (R Z5756 u106 106) u107 107),Z2334,Z2334⟩,⟨(R Z3232 u64 64),(R Z6999 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4419,(R Z7758 u28 28),(R Z462 u14 14)⟩,⟨Z1485,(R (R Z5167 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u121 Z2548 121),(R Z6431 u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3446,(R Z7148 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z685,Z4691,Z685,Z685⟩,⟨Z1680,(R Z5441 u91 91),Z1680,Z1680⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6754 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3647,(R Z7279 u44 44),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R Z4978 u14 14),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2013 71),(R (R Z5658 u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6908,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4182 u20 20) u84 84),(R Z7663 u44 44),(R u71 Z320 71)⟩,⟨(R u56 Z1191 56),(R (R Z5107 u20 20) u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2406,(R Z5797 u107 107),Z2406,Z2406⟩,⟨(R u126 Z3291 126),Z7024,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4488 u100 100),(R Z7783 u44 44),(R Z540 u91 91)⟩,⟨Z1555,(R (R Z5213 u91 91) u107 107),Z1555,Z1555⟩,⟨Z2602,(R Z6519 u44 44),Z2602,Z2602⟩,⟨Z3506,Z7170,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4757 u20 20) u84 84) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R (R Z5468 u91 91) u106 106),Z1724,Z1724⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6801 u40 40),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3710,Z7332,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R Z7534 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,(R (R (R Z5002 u14 14) u102 102) u106 106),Z1086,Z1086⟩,⟨(R u57 Z2091 57),(R Z5682 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6940 u80 80),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4223,Z7703,(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5127 u20 20) u84 84) u100 100) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2449 u107 107),Z6079,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3335,(R Z7071 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z581,(R Z4548 u102 102),Z7817,Z581⟩,⟨Z1595,(R (R Z5259 u102 102) u107 107),Z1595,Z1595⟩,⟨Z2642,(R Z6610 u40 40),Z2642,Z2642⟩,⟨Z3563,Z7216,Z3563,Z3563⟩⟩,⟨⟨(R Z779 u14 14),(R Z4812 u91 91),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1771,(R Z5510 u102 102),Z1771,Z1771⟩,⟨(R u56 Z2834 56),(R Z6840 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3756,Z7375,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R Z7438 u80 80),(R u1 Z17 1)⟩,⟨Z864,(R (R (R (R Z4912 u14 14) u20 20) u84 84) u107 107),Z864,Z864⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5550 u106 106),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6870 u44 44),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4119 u14 14),(R Z7595 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R Z5059 u20 20) u84 84),Z1124,Z1124⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5727 u102 102),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨(R u126 Z3201 126),Z6981,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4350 u91 91),(R (R Z7743 u28 28) u40 40),(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R Z2505 u80 80),(R Z6327 u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3390,(R Z7128 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z631,Z4623,Z631,Z631⟩,⟨Z1654,(R Z5424 u91 91),Z1654,Z1654⟩,⟨Z2668,(R Z6733 u80 80),Z2668,Z2668⟩,⟨Z3614,(R Z7254 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z7466 u80 80),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4955 u14 14) u91 91) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1949 u46 46),(R Z5616 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4151 u20 20) u84 84) u106 106),Z7631,(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2344 u125 125),(R Z5763 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3245,Z7006,Z3245,Z3245⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4431 u106 106),(R (R Z7762 u28 28) u40 40),(R (R Z489 u90 90) u106 106)⟩,⟨(R Z1497 u125 125),(R (R Z5173 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2567,(R Z6455 u28 28),Z2567,Z2567⟩,⟨Z3470,Z7155,Z3470,Z3470⟩⟩,⟨⟨Z696,(R (R Z4736 u14 14) u91 91),Z696,Z696⟩,⟨(R u65 Z1695 65),(R (R Z5448 u91 91) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2746 117),Z6762,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3654,(R (R Z7283 u40 40) u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3939 u107 107),(R Z7508 u44 44),(R u65 Z65 65)⟩,⟨Z1054,(R Z4985 u14 14),Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R (R Z5666 u100 100) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6920,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4188 u20 20) u84 84),(R Z7673 u40 40),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),(R (R Z5113 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2415,(R Z5816 u107 107),Z2415,Z2415⟩,⟨(R u126 Z3303 126),(R Z7028 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4515 u102 102) u106 106),(R Z7799 u44 44),(R (R Z545 u91 91) u107 107)⟩,⟨Z1566,(R Z5224 u102 102),Z1566,Z1566⟩,⟨Z2610,(R Z6546 u28 28),Z2610,Z2610⟩,⟨Z3522,Z7182,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4761 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5474 u91 91) u107 107),Z1735,Z1735⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6812,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3716,(R Z7338 u40 40),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4052 u14 14) u20 20) u84 84),(R Z7547 u40 40),Z141⟩,⟨(R Z1100 u30 30),(R (R Z5007 u14 14) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5692 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3105,(R Z6955 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z361 71),Z4231,Z7712,(R u71 Z361 71)⟩,⟨(R u26 Z1296 26),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2453 u107 107),Z6183,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3351,(R Z7076 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z588,(R Z4559 u106 106),(R (R Z7823 u40 40) u44 44),Z588⟩,⟨Z1603,(R Z5266 u102 102),Z1603,Z1603⟩,⟨Z2646,(R Z6639 u44 44),Z2646,Z2646⟩,⟨Z3569,Z7227,Z3569,Z3569⟩⟩,⟨⟨Z811,(R Z4848 u100 100),Z811,Z811⟩,⟨Z1779,Z5516,Z1779,Z1779⟩,⟨(R u117 Z2862 117),(R Z6845 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3760,(R Z7384 u44 44),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R (R Z7445 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z897,(R (R (R Z4916 u14 14) u20 20) u84 84),Z897,Z897⟩,⟨(R Z1894 u53 53),Z5560,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2941 57),(R Z6876 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4124 u20 20) u84 84),(R Z7608 u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1128,Z1128⟩,⟨(R Z2318 u46 46),(R Z5736 u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3205 126),(R Z6988 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4379 u102 102),(R (R Z7749 u28 28) u40 40),(R u65 Z428 65)⟩,⟨Z1464,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1464,Z1464⟩,⟨(R u57 Z2521 57),Z6379,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3424,(R (R Z7132 u28 28) u40 40),Z3424,Z3424⟩⟩,⟨⟨Z644,Z4648,Z644,Z644⟩,⟨(R Z1658 u80 80),(R Z5430 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2674,Z6740,Z2674,Z2674⟩,⟨Z3618,Z7265,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R Z7472 u80 80),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z4961 u14 14) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5638,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4159 u20 20) u84 84),Z7641,(R u7 Z307 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2377 126),(R Z5777 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩,⟨⟨Z493,Z4443,Z7770,Z493⟩,⟨(R u126 Z1535 126),(R (R Z5181 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2582 u58 58),(R Z6475 u40 40),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3489,Z7160,Z3489,Z3489⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4742 u14 14) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5456 u91 91) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2757 117),(R Z6782 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3670,(R Z7298 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,Z7516,(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4991 u14 14) u100 100) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5672 u100 100) u107 107),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z3045 121),Z6926,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R Z7690 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5117 u20 20) u84 84) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2429,Z5827,Z2429,Z2429⟩,⟨Z3318,Z7042,Z3318,Z3318⟩⟩,⟨⟨Z551,(R Z4523 u102 102),(R (R Z7808 u40 40) u44 44),Z551⟩,⟨Z1578,Z5239,Z1578,Z1578⟩,⟨Z2619,(R Z6559 u28 28),Z2619,Z2619⟩,⟨Z3531,(R Z7194 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4767 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5481 u91 91),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6824 u40 40),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3733,(R Z7348 u40 40),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4075 u14 14) u100 100),(R Z7559 u40 40),(R Z165 u20 20)⟩,⟨Z1106,(R (R Z5019 u14 14) u106 106),Z1106,Z1106⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5700 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3115,Z6964,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z367 71),(R Z4319 u91 91),(R Z7719 u44 44),(R u71 Z367 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5137 u20 20) u84 84) u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6215 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩,⟨⟨(R Z595 u80 80),(R Z4591 u107 107),(R Z7829 u44 44),(R Z595 u80 80)⟩,⟨Z1614,(R Z5283 u107 107),Z1614,Z1614⟩,⟨Z2652,Z6667,Z2652,Z2652⟩,⟨Z3575,Z7241,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z825 1),(R Z4875 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,(R (R Z5523 u100 100) u107 107),Z1790,Z1790⟩,⟨(R u117 Z2866 117),(R Z6851 u40 40),(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3776,(R Z7391 u40 40),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R Z7416 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4904 u14 14) u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5531 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u56 Z2882 56),Z6860,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4084 u14 14) u106 106),(R Z7588 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1114,(R Z5036 u14 14),Z1114,Z1114⟩,⟨(R Z2210 u44 44),(R (R Z5715 u102 102) u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3120,(R Z6972 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4335 u91 91) u107 107),(R Z7729 u44 44),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5142 u20 20) u84 84) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,Z6251,Z2488,Z2488⟩,⟨Z3376,(R Z7091 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z615,(R Z4599 u107 107),(R (R Z7843 u40 40) u44 44),Z615⟩,⟨Z1634,Z5312,Z1634,Z1634⟩,⟨Z2661,Z6713,Z2661,Z2661⟩,⟨Z3594,Z7247,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R (R Z7450 u28 28) u80 80),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R (R Z4926 u14 14) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1919 u102 102),Z5586,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),Z6881,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z284,(R (R Z4136 u20 20) u84 84),(R Z7619 u44 44),Z284⟩,⟨(R u7 Z1139 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2325,(R (R Z5753 u106 106) u107 107),Z2325,Z2325⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6995 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4399,(R (R Z7754 u28 28) u40 40),(R u26 Z450 26)⟩,⟨Z1475,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1475,Z1475⟩,⟨(R u121 Z2542 121),(R Z6411 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3441,Z7145,Z3441,Z3441⟩⟩,⟨⟨Z651,Z4671,Z651,Z651⟩,⟨(R u1 Z1672 1),(R Z5435 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z6745,Z2694,Z2694⟩,⟨Z3642,(R Z7274 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R (R (R Z7479 u40 40) u44 44) u80 80),(R u1 Z42 1)⟩,⟨Z1024,(R (R Z4969 u14 14) u106 106),Z1024,Z1024⟩,⟨(R u71 Z2007 71),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4170 u20 20) u84 84),(R Z7655 u40 40),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2402,(R Z5791 u107 107),Z2402,Z2402⟩,⟨(R Z3260 u125 125),Z7021,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z515,(R Z4483 u100 100),(R Z7777 u40 40),Z515⟩,⟨(R Z1547 u90 90),(R Z5208 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2596,Z6507,Z2596,Z2596⟩,⟨Z3501,(R Z7165 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4754 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1717,Z1717⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6789 u44 44) u80 80),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3677,Z7321,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u106 106),(R Z7525 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z4996 u14 14) u100 100),Z1080,Z1080⟩,⟨Z2083,(R (R Z5679 u100 100) u107 107),Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6931,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4218 u107 107),(R Z7696 u28 28),Z334⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5122 u20 20) u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2441,Z6006,Z2441,Z2441⟩,⟨Z3325,(R Z7049 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z575,(R Z4531 u102 102),(R Z7813 u44 44),Z575⟩,⟨Z1588,(R Z5252 u100 100),Z1588,Z1588⟩,⟨Z2632,(R Z6583 u40 40),Z2632,Z2632⟩,⟨Z3547,(R Z7200 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z768,(R (R Z4804 u91 91) u107 107),Z768,Z768⟩,⟨Z1767,(R Z5502 u91 91),Z1767,Z1767⟩,⟨(R u56 Z2831 56),(R Z6835 u44 44),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3741,Z7364,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R (R Z7430 u44 44) u80 80),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R (R Z4909 u14 14) u20 20) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5541 u102 102),Z1828,Z1828⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6865 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4100 u14 14),(R (R Z7592 u28 28) u40 40),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5046 u14 14),Z1119,Z1119⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R Z5723 u102 102) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6978 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4343 u91 91),(R Z7738 u28 28),(R u1 Z405 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2502 u80 80),Z6291,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3385,Z7112,Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4618 u107 107),Z7852,Z625⟩,⟨Z1643,(R (R Z5421 u91 91) u106 106),Z1643,Z1643⟩,⟨Z2665,(R Z6727 u44 44),Z2665,Z2665⟩,⟨Z3610,(R Z7251 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z7461 u80 80),(R u65 Z30 65)⟩,⟨Z935,(R Z4935 u14 14),Z935,Z935⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5606 u102 102),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),Z6887,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R (R (R Z4145 u20 20) u84 84) u102 102),(R Z7626 u40 40),Z294⟩,⟨(R u7 Z1146 7),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2336,(R (R Z5759 u106 106) u107 107),Z2336,Z2336⟩,⟨(R Z3233 u64 64),Z7002,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z467,(R Z4422 u100 100),(R (R (R Z7759 u28 28) u40 40) u44 44),Z467⟩,⟨Z1487,(R (R Z5170 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6435 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3447,Z7150,Z3447,Z3447⟩⟩,⟨⟨Z686,Z4706,Z686,Z686⟩,⟨(R u65 Z1689 65),(R (R (R Z5443 u91 91) u100 100) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6758,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3649,Z7280,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,Z7495,(R u65 Z62 65)⟩,⟨(R Z1047 u53 53),(R (R Z4979 u14 14) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2016 71),(R (R Z5661 u100 100) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4183 u20 20) u84 84),Z7665,(R u71 Z321 71)⟩,⟨Z1196,(R (R Z5108 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2407,(R Z5800 u107 107),Z2407,Z2407⟩,⟨(R u126 Z3293 126),Z7025,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4491 u100 100),(R (R Z7787 u40 40) u44 44),(R Z541 u107 107)⟩,⟨Z1557,(R Z5214 u91 91),Z1557,Z1557⟩,⟨Z2605,Z6531,Z2605,Z2605⟩,⟨Z3517,(R Z7173 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z5471 u91 91) u106 106),Z1726,Z1726⟩,⟨Z2772,(R Z6802 u44 44),Z2772,Z2772⟩,⟨Z3712,Z7334,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,(R Z7541 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R (R Z5003 u14 14) u102 102) u107 107),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5685 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3102,(R (R Z6942 u44 44) u80 80),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z339 7),Z4224,Z7706,(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2450 u107 107),Z6099,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3337,(R (R Z7072 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z582,(R Z4551 u102 102),(R Z7818 u40 40),Z582⟩,⟨(R Z1600 u91 91),(R Z5260 u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2643,(R Z6611 u40 40),Z2643,Z2643⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z780 u14 14),(R Z4828 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1773,(R Z5511 u106 106),Z1773,Z1773⟩,⟨Z2842,(R Z6842 u28 28),Z2842,Z2842⟩,⟨Z3757,Z7377,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R (R Z7439 u40 40) u80 80),(R u1 Z18 1)⟩,⟨(R u26 Z869 26),(R (R (R Z4913 u14 14) u20 20) u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1871,(R Z5553 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2938 57),Z6871,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4120 u14 14),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R Z5060 u20 20) u84 84),Z1125,Z1125⟩,⟨Z2295,(R Z5730 u102 102),Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R Z6982 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4371,(R (R Z7744 u28 28) u44 44),(R u65 Z422 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2506 u80 80),(R (R Z6330 u40 40) u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z632,Z4624,Z632,Z632⟩,⟨(R Z1655 u80 80),(R Z5425 u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩,⟨Z3615,(R Z7255 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7468 u80 80),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R (R Z4956 u14 14) u91 91) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5624 u107 107),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2956 121),(R Z6891 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7633 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2345 u125 125),(R Z5766 u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3246,Z7010,Z3246,Z3246⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4434 u107 107),(R (R Z7763 u28 28) u44 44),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z5176 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2570,Z6459,Z2570,Z2570⟩,⟨Z3471,Z7156,Z3471,Z3471⟩⟩,⟨⟨(R Z699 u80 80),(R Z4738 u14 14),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5453 u91 91) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),Z6773,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3656,(R Z7285 u40 40),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3975 u14 14),Z7510,(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),(R Z4986 u14 14),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),(R (R Z5667 u100 100) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6921,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4195 u91 91),(R Z7674 u44 44),(R u71 Z326 71)⟩,⟨Z1210,(R (R Z5114 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2418,Z5817,Z2418,Z2418⟩,⟨(R u126 Z3306 126),(R Z7029 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,(R (R Z4516 u102 102) u106 106),Z7801,Z546⟩,⟨Z1571,(R Z5225 u106 106),Z1571,Z1571⟩,⟨Z2611,(R Z6547 u28 28),Z2611,Z2611⟩,⟨Z3524,(R Z7191 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4762 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5475 u91 91) u107 107),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u62 Z2789 62),(R Z6813 u40 40),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3718,Z7342,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4056 u14 14),(R Z7548 u44 44),(R Z162 u20 20)⟩,⟨(R Z1101 u30 30),(R (R Z5010 u14 14) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5693 u100 100),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3106,Z6957,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z363 71),Z4232,(R Z7713 u40 40),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2454,Z6187,Z2454,Z2454⟩,⟨Z3352,(R (R Z7077 u40 40) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z592,(R Z4567 u106 106),(R Z7825 u40 40),Z592⟩,⟨(R Z1604 u91 91),(R Z5269 u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2647,(R Z6654 u40 40),Z2647,Z2647⟩,⟨Z3570,Z7232,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R Z4853 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5519,Z1782,Z1782⟩,⟨(R u117 Z2863 117),(R Z6846 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3762,Z7386,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R (R Z7446 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z909,(R (R (R Z4919 u14 14) u20 20) u84 84),Z909,Z909⟩,⟨(R Z1897 u53 53),Z5565,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2942 57),(R Z6877 u40 40),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7613 u40 40),Z247⟩,⟨Z1129,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1129,Z1129⟩,⟨(R Z2319 u46 46),(R Z5738 u102 102),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3206 126),Z6990,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4383 u106 106),(R (R Z7750 u28 28) u44 44),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5158 u20 20) u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2522 57),(R Z6383 u40 40),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3425,(R (R Z7133 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨Z646,Z4651,Z646,Z646⟩,⟨Z1659,(R (R Z5431 u91 91) u100 100),Z1659,Z1659⟩,⟨(R u56 Z2677 56),Z6741,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3619,(R Z7267 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R (R Z7474 u40 40) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4964 u14 14) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),Z5642,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4160 u20 20) u84 84),(R Z7646 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2384 126),(R Z5778 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3256,(R Z7017 u40 40),Z3256,Z3256⟩⟩,⟨⟨Z497,Z4445,(R Z7771 u40 40),Z497⟩,⟨(R u126 Z1536 126),(R (R Z5182 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2585 u58 58),(R Z6479 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3491,Z7161,Z3491,Z3491⟩⟩,⟨⟨Z703,(R Z4745 u14 14),Z703,Z703⟩,⟨(R u65 Z1704 65),(R (R Z5458 u91 91) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2758 117),(R (R Z6783 u28 28) u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3671,(R Z7301 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3995,(R Z7518 u44 44),(R u65 Z70 65)⟩,⟨Z1070,(R (R (R Z4992 u14 14) u100 100) u106 106),Z1070,Z1070⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5673 u100 100) u107 107),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z3046 121),(R Z6927 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4211 u102 102),(R Z7691 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2430,Z5837,Z2430,Z2430⟩,⟨Z3319,(R Z7043 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z557,(R Z4524 u102 102),(R Z7809 u40 40),Z557⟩,⟨Z1579,Z5241,Z1579,Z1579⟩,⟨Z2620,(R Z6562 u28 28),Z2620,Z2620⟩,⟨Z3533,(R Z7195 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z748 71),(R Z4773 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5482 u91 91),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6825 u44 44),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3735,(R Z7349 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4076 u14 14) u100 100),(R Z7568 u28 28),(R Z166 u20 20)⟩,⟨Z1107,(R (R Z5020 u14 14) u106 106),Z1107,Z1107⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5701 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3116,Z6965,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4322 u91 91) u100 100),Z7722,(R u71 Z370 71)⟩,⟨Z1355,(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),Z1355,Z1355⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6219 u44 44),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨(R Z597 u80 80),(R Z4592 u107 107),Z7830,(R Z597 u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5285,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R (R Z6675 u40 40) u44 44),Z2657,Z2657⟩,⟨Z3579,Z7242,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z828 1),Z4876,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R Z5524 u100 100),Z1791,Z1791⟩,⟨Z2868,(R Z6852 u44 44),Z2868,Z2868⟩,⟨Z3778,(R Z7404 u80 80),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R Z7417 u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4906 u14 14) u20 20) u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5532 u102 102) u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2885 56),Z6861,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4087 u14 14) u107 107),(R Z7589 u28 28),(R (R Z191 u84 84) u100 100)⟩,⟨Z1115,(R Z5037 u14 14),Z1115,Z1115⟩,⟨(R Z2212 u44 44),(R (R Z5716 u102 102) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3123,Z6973,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4336 u91 91) u107 107),(R Z7735 u28 28),(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2491,(R Z6255 u28 28),Z2491,Z2491⟩,⟨Z3378,(R Z7097 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z620 u14 14),(R Z4601 u107 107),(R (R Z7844 u40 40) u44 44),(R Z620 u14 14)⟩,⟨Z1637,(R Z5418 u91 91),Z1637,Z1637⟩,⟨Z2662,(R Z6721 u28 28),Z2662,Z2662⟩,⟨Z3595,(R Z7248 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R (R Z7451 u28 28) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4927 u14 14) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1930,(R Z5592 u100 100),Z1930,Z1930⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z285,(R (R Z4139 u20 20) u84 84),Z7620,Z285⟩,⟨(R u7 Z1141 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2330,(R (R Z5754 u106 106) u107 107),Z2330,Z2330⟩,⟨Z3211,(R (R Z6996 u28 28) u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u26 Z456 26),Z4402,(R (R Z7755 u28 28) u44 44),(R u26 Z456 26)⟩,⟨Z1476,(R (R Z5165 u20 20) u84 84),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6415,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩,⟨⟨Z683,Z4672,Z683,Z683⟩,⟨(R u1 Z1674 1),(R Z5437 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6746,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3644,Z7276,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R (R Z7481 u40 40) u80 80),(R u1 Z43 1)⟩,⟨Z1028,(R Z4973 u14 14),Z1028,Z1028⟩,⟨(R u71 Z2010 71),(R (R Z5655 u100 100) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z6900,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4171 u20 20) u84 84),(R Z7656 u44 44),(R u71 Z318 71)⟩,⟨Z1182,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1182,Z1182⟩,⟨Z2403,(R Z5794 u107 107),Z2403,Z2403⟩,⟨(R Z3261 u125 125),(R Z7022 u40 40),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z518,(R Z4486 u100 100),(R Z7778 u44 44),Z518⟩,⟨Z1553,(R (R Z5211 u91 91) u102 102),Z1553,Z1553⟩,⟨Z2598,Z6511,Z2598,Z2598⟩,⟨Z3503,(R Z7166 u40 40),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4755 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R (R Z5465 u91 91) u106 106),Z1720,Z1720⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6791 u80 80),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3707,(R Z7322 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4014 u107 107),(R (R Z7526 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z4997 u14 14) u100 100),Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z5680 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6936 u28 28) u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4219 u107 107),Z7699,(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5125 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2443,Z6007,Z2443,Z2443⟩,⟨Z3326,Z7051,Z3326,Z3326⟩⟩,⟨⟨Z576,(R Z4532 u102 102),(R Z7814 u44 44),Z576⟩,⟨Z1589,(R Z5253 u100 100),Z1589,Z1589⟩,⟨Z2634,(R Z6587 u44 44),Z2634,Z2634⟩,⟨Z3548,Z7209,Z3548,Z3548⟩⟩,⟨⟨Z775,(R Z4805 u91 91),Z775,Z775⟩,⟨Z1768,(R Z5508 u91 91),Z1768,Z1768⟩,⟨(R u56 Z2832 56),Z6837,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3750,(R Z7372 u40 40),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R (R Z7434 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4910 u14 14) u20 20) u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R Z5543 u106 106),Z1834,Z1834⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6867,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4115 u14 14),(R (R Z7593 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5050 u14 14),Z1121,Z1121⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5725 u102 102),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨(R u62 Z3181 62),Z6979,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4347 u91 91),(R Z7739 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R Z2503 u80 80),(R Z6322 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3386,Z7122,Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z4619 u107 107),Z628,Z628⟩,⟨Z1650,(R (R Z5422 u91 91) u107 107),Z1650,Z1650⟩,⟨Z2666,Z6729,Z2666,Z2666⟩,⟨Z3611,(R (R Z7252 u28 28) u40 40),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R (R Z7463 u40 40) u80 80),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z4952 u14 14) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1947 u40 40),(R Z5607 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2952 121),Z6888,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4147 u20 20) u84 84) u102 102),(R Z7627 u44 44),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2339,(R (R Z5760 u106 106) u107 107),Z2339,Z2339⟩,⟨(R Z3234 u64 64),Z7003,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z477,(R Z4423 u100 100),(R (R Z7760 u28 28) u40 40),Z477⟩,⟨(R Z1495 u125 125),(R (R Z5171 u20 20) u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6447,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3449,(R Z7153 u40 40),Z3449,Z3449⟩⟩,⟨⟨Z687,(R (R (R Z4733 u14 14) u20 20) u84 84),Z687,Z687⟩,⟨(R u65 Z1692 65),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6759 u40 40),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3651,Z7281,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3903 u20 20) u84 84),(R Z7502 u28 28),(R u65 Z63 65)⟩,⟨(R Z1049 u53 53),(R (R Z4981 u14 14) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6913 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4184 u20 20) u84 84),Z7667,(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),(R (R Z5109 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2412,(R Z5806 u107 107),Z2412,Z2412⟩,⟨(R u126 Z3294 126),Z7026,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4506 u100 100),(R Z7791 u44 44),(R (R Z543 u91 91) u107 107)⟩,⟨Z1558,(R Z5216 u91 91),Z1558,Z1558⟩,⟨Z2607,(R Z6535 u28 28),Z2607,Z2607⟩,⟨Z3519,Z7177,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4759 u20 20) u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1727,(R (R Z5472 u91 91) u106 106),Z1727,Z1727⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6804,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3713,Z7336,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R Z7542 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R (R Z5004 u14 14) u102 102),Z1092,Z1092⟩,⟨(R u57 Z2100 57),(R Z5686 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3103,(R Z6949 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z340 7),Z4227,(R Z7707 u40 40),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2451,Z6115,Z2451,Z2451⟩,⟨Z3339,(R Z7074 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z586,(R (R Z4555 u106 106) u107 107),(R Z7819 u44 44),Z586⟩,⟨(R Z1601 u91 91),(R Z5262 u102 102),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2644,Z6622,Z2644,Z2644⟩,⟨Z3566,Z7221,Z3566,Z3566⟩⟩,⟨⟨(R Z782 u14 14),Z4832,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1776,(R Z5512 u107 107),Z1776,Z1776⟩,⟨Z2843,(R (R Z6843 u28 28) u40 40),Z2843,Z2843⟩,⟨Z3758,(R Z7379 u44 44),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R (R Z7440 u44 44) u80 80),(R u65 Z19 65)⟩,⟨(R u26 Z882 26),(R (R (R Z4914 u14 14) u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1873,(R Z5557 u107 107),Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6873,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4121 u20 20) u84 84),Z7599,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1126,Z1126⟩,⟨Z2310,(R Z5731 u102 102),Z2310,Z2310⟩,⟨(R u126 Z3203 126),Z6986,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4374 u100 100),(R Z7745 u28 28),(R u65 Z424 65)⟩,⟨Z1447,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1447,Z1447⟩,⟨Z2507,(R (R Z6335 u44 44) u80 80),Z2507,Z2507⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z635,Z4627,Z635,Z635⟩,⟨(R Z1656 u80 80),(R Z5426 u91 91),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2671 56),Z6737,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3616,(R Z7256 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R (R Z7469 u40 40) u80 80),Z35⟩,⟨Z943,(R (R (R Z4957 u14 14) u91 91) u107 107),Z943,Z943⟩,⟨Z1977,Z5626,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7637,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2346 u125 125),(R Z5767 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3247,(R Z7011 u40 40),Z3247,Z3247⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4435 u107 107),(R (R Z7764 u28 28) u44 44),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R (R Z5177 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,Z6470,Z2576,Z2576⟩,⟨Z3472,(R Z7158 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4740 u14 14) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1700 65),(R (R (R Z5454 u91 91) u102 102) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),(R Z6775 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3661,(R Z7286 u40 40),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u14 14),(R Z7512 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1058 117),(R Z4989 u14 14),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),(R (R Z5670 u100 100) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4196 u91 91),Z7675,(R u71 Z327 71)⟩,⟨Z1222,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1222,Z1222⟩,⟨Z2423,Z5818,Z2423,Z2423⟩,⟨(R Z3315 u120 120),Z7035,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z547,(R (R Z4518 u102 102) u107 107),(R Z7803 u40 40),Z547⟩,⟨Z1574,Z5227,Z1574,Z1574⟩,⟨Z2612,(R (R Z6551 u28 28) u40 40),Z2612,Z2612⟩,⟨Z3528,(R (R Z7192 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4763 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5479 u91 91) u107 107),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u62 Z2790 62),(R Z6814 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3719,Z7346,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4063 u14 14) u91 91),(R Z7552 u40 40),Z163⟩,⟨Z1103,(R (R Z5015 u14 14) u106 106),Z1103,Z1103⟩,⟨Z2145,(R Z5696 u100 100),Z2145,Z2145⟩,⟨Z3107,Z6959,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z364 71),Z4251,(R Z7714 u44 44),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6191,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3353,(R (R Z7078 u44 44) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z593 u80 80),(R Z4570 u106 106),(R Z7826 u40 40),(R Z593 u80 80)⟩,⟨(R Z1605 u91 91),(R Z5277 u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2649,(R Z6655 u40 40),Z2649,Z2649⟩,⟨Z3572,(R Z7234 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4860 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z5521 u100 100) u102 102),Z1787,Z1787⟩,⟨(R u117 Z2864 117),(R Z6847 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3763,(R (R Z7388 u40 40) u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R (R Z7447 u28 28) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4920 u14 14) u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1909 117),Z5572,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2943 57),(R Z6878 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7614 u44 44),(R Z268 u14 14)⟩,⟨(R u7 Z1132 7),(R (R Z5065 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2320 u46 46),(R Z5741 u102 102),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3207 126),(R Z6992 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4387 u107 107),(R Z7751 u28 28),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2535 121),(R Z6387 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3427,(R Z7134 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z647,Z4654,Z647,Z647⟩,⟨(R u1 Z1663 1),(R (R Z5432 u91 91) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2678 56),Z6742,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3620,(R Z7268 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R (R Z7475 u44 44) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4965 u14 14) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),Z5646,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6896 u40 40),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4162 u20 20) u84 84),(R Z7649 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2390 126),(R Z5782 u106 106),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3257,(R Z7018 u44 44),Z3257,Z3257⟩⟩,⟨⟨Z503,Z4447,(R Z7772 u44 44),Z503⟩,⟨(R u126 Z1541 126),(R (R Z5185 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2586 u58 58),Z6491,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3495,Z7162,Z3495,Z3495⟩⟩,⟨⟨(R Z704 u80 80),(R Z4746 u14 14),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1712,(R (R Z5459 u91 91) u102 102),Z1712,Z1712⟩,⟨(R u117 Z2761 117),(R Z6785 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3672,(R (R Z7303 u44 44) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,Z7520,(R u65 Z71 65)⟩,⟨Z1076,(R (R (R Z4993 u14 14) u100 100) u107 107),Z1076,Z1076⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5674 u100 100) u107 107),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z3055 121),(R Z6928 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4212 u102 102),(R (R Z7692 u28 28) u40 40),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5119 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2431,Z5842,Z2431,Z2431⟩,⟨Z3321,Z7046,Z3321,Z3321⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4527 u102 102),(R Z7810 u40 40),(R (R Z569 u28 28) u44 44)⟩,⟨Z1581,Z5245,Z1581,Z1581⟩,⟨Z2623,(R Z6563 u28 28),Z2623,Z2623⟩,⟨Z3534,(R Z7196 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R Z4774 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5492 u91 91),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u126 Z2816 126),Z6827,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3737,Z7352,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4079 u14 14) u102 102),Z7572,Z178⟩,⟨Z1108,(R (R Z5023 u14 14) u107 107),Z1108,Z1108⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5707 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3117,Z6968,Z3117,Z3117⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4330 u91 91) u106 106),(R (R Z7723 u40 40) u44 44),(R Z386 u80 80)⟩,⟨Z1358,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z1358,Z1358⟩,⟨Z2481,Z6231,Z2481,Z2481⟩,⟨Z3372,(R Z7085 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z598 u80 80),(R Z4594 u107 107),Z7831,(R Z598 u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5286,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z6687 u40 40),Z2658,Z2658⟩,⟨Z3589,(R Z7243 u40 40),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),Z4884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5526 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2869,Z6857,Z2869,Z2869⟩,⟨Z3780,(R Z7405 u80 80),Z3780,Z3780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36900 ok36900)
