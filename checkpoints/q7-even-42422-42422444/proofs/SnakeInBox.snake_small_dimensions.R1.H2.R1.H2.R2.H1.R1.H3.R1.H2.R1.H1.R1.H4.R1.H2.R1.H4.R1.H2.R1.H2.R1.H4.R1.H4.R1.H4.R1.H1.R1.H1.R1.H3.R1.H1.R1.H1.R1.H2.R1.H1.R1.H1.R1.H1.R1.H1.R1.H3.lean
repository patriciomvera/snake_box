import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 57349) (lf 57349)) (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 1515701) (lf 8855392024062220468288) (lf 1515701) (lf 1515701)) (node (lf 136904298930389) (lf 16442523728) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 13490069641) (lf 3178857) (lf 13490069641) (lf 13490069641)) (node (lf 15369347237) (lf 8855392013067104190508) (lf 15369347237) (lf 15369347237)) (node (lf 4362584096) (lf 954875276960628812) (lf 4362584096) (lf 4362584096)) (node (lf 1859683) (lf 7305631311597431685142) (lf 1859683) (lf 1859683))) (node (node (lf 11879587985) (lf 109963646132282) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 116560312827956) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 15435874390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929839) (lf 118759604551760) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12416458901) (lf 1080990363466727526) (lf 12416458901) (lf 12416458901)) (node (lf 3959873587) (lf 1116992771199778870) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 1103469879568367636) (lf 13893198023) (lf 13893198023)) (lf 66528373178456))) (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796176) (lf 123155772080156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105016045559963) (lf 12885770304) (lf 105016045559963) (lf 105016045559963)) (node (lf 14966939803) (lf 828753600028393480) (lf 14966939803) (lf 14966939803))) (node (node (lf 95118293082253) (lf 125353386082315) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282355879) (lf 1080958476085968940) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545760) (lf 9150611993433217990732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57181383442500) (lf 828753601639006240) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1220629) (lf 13422878806) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 9150611980239078457396) (lf 4228259887) (lf 4228259887)) (node (lf 1035941177349128326) (lf 15033253984) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856913457)) (node (node (lf 10404098780955983101962) (lf 8264916049926136627228) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 29140413874196) (lf 12214681654) (lf 29140413874196) (lf 29140413874196)) (node (lf 12396716473473078755344) (lf 1103486372645683226) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2007229))) (node (node (node (lf 2483200005) (lf 3350935) (lf 2483200005) (lf 2483200005)) (node (lf 12953329809) (lf 6715425585324827770924) (lf 12953329809) (lf 12953329809)) (node (lf 12953559221) (lf 116561655185492) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 7305577262904345001996) (lf 14832738461) (lf 14832738461))) (node (node (lf 647179) (lf 10470088732) (lf 647179) (lf 647179)) (node (lf 828759099600830600) (lf 900822192135553076) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15235342531) (lf 8412724220483030745172) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 828759099599880230) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 12147990677) (lf 116555346771979) (lf 12147990677) (lf 12147990677)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 13893214411) (lf 16643981418) (lf 13893214411) (lf 13893214411)) (lf 811091)) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 15944730714125) (lf 15944730714125)) (node (lf 101717107957911) (lf 13423296570) (lf 101717107957911) (lf 101717107957911)) (node (lf 48384216547348) (lf 1103478676869480486) (lf 48384216547348) (lf 48384216547348)) (lf 3293443))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 864785693569187884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405495) (lf 15034024032) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332622901280) (lf 792710507210866700) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1187857) (lf 1116991672695062580) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 1080973873812209716) (lf 102815948431523) (lf 102815948431523)) (node (lf 117111747289283) (lf 1117009263874359380) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 7305766430581369323562) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671546515) (lf 704523) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 8486421108292781178934) (lf 132504104607919) (lf 132504104607919)) (node (lf 120960038027460) (lf 1103503963624030216) (lf 120960038027460) (lf 120960038027460)) (lf 2007269)) (node (node (lf 6936696433977169445004) (lf 105563585773596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9076653869361651925142) (lf 125356808634426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470535) (lf 134702926594110) (lf 52232641470535) (lf 52232641470535)) (lf 3211535)))) (node (node (node (node (lf 548869) (lf 3277083) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 116558702215196) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 1026926274868330560) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 134706147213416) (lf 16711885013) (lf 16711885013))) (node (node (lf 221195) (lf 3342697) (lf 221195) (lf 221195)) (node (lf 125905692565637) (lf 94565114232876) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691421857) (lf 116561923440716) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806307) (lf 101165136936982) (lf 6778806307) (lf 6778806307))) (node (node (lf 1812111379) (lf 109964048785472) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 1080962874132316212) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027664488512300269574) (lf 1117024657037197398) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13503521126143398363182) (lf 122058139566174) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12416458889) (lf 136348502524010) (lf 12416458889) (lf 12416458889)) (node (lf 12148170915) (lf 1008906379203444790) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 1103490770289606676) (lf 16040714439) (lf 16040714439)) (lf 141303956299993))) (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516209168) (lf 9150611967044938924060) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105015911276699) (lf 112163608510540) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060556288154) (lf 101164197412872) (lf 122060556288154) (lf 122060556288154))) (node (node (lf 112710479093893) (lf 810733698323546123) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875364007) (lf 131952938975276) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 909828290536620064) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46732801187861) (lf 13422878826) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 126455917625396) (lf 7449468971) (lf 7449468971)) (node (lf 119310502109321) (lf 9150621013826612281444) (lf 119310502109321) (lf 119310502109321)) (lf 62129789796400)) (node (node (lf 102815008792731) (lf 9150359765465805717532) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 900825491073138746) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151171) (lf 134702523744288) (lf 5839151171) (lf 5839151171)) (lf 17249018081))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 810742498040643628) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12685058205) (lf 123158724870230) (lf 12685058205) (lf 12685058205)) (node (lf 12913153249393488019486) (lf 8191020978444014092300) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 81605370723245044590002182) (lf 1116987274648551468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882275464) (lf 102266661453876) (lf 101166882275464) (lf 101166882275464)) (node (lf 1613893) (lf 9150593983432754987092) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 909828290939273254) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14295670933) (lf 1117009263874179083) (lf 14295670933) (lf 14295670933)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 1103464381204840456) (lf 1679437) (lf 1679437)) (lf 2023669)) (node (node (lf 15944663597068) (lf 8486322014807327686684) (lf 15944663597068) (lf 15944663597068)) (node (lf 101717107859607) (lf 9150539925943575281722) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1103503965637296166) (lf 117112149942421) (lf 117112149942421)) (lf 3211529))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 29140078338053) (lf 109962706206764) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691372703) (lf 1117018065336205412) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025212065) (lf 1071957875780075532) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5435957261) (lf 12080021515) (lf 5435957261) (lf 5435957261)) (node (lf 102266259734699) (lf 918833285802065972) (lf 102266259734699) (lf 102266259734699)) (node (lf 125907840344261) (lf 136353669906516) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361844068098150) (lf 1071957878195994672) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 819742003734659206) (lf 123152416636939) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766673) (lf 954863182332723254) (lf 106114751766673) (lf 106114751766673)) (node (lf 120960037978252) (lf 1103464381473275916) (lf 120960037978252) (lf 120960037978252)) (lf 8121147495)) (node (node (lf 8117414155484147122316) (lf 1026930676673052700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 954873085050912832) (lf 106115288719541) (lf 106115288719541)) (node (lf 4353854988144777773126) (lf 134705074077790) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326223)))) (node (node (node (node (lf 548875) (lf 3211553) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 85769021210652) (lf 12819095703) (lf 12819095703)) (node (lf 34638576115739) (lf 9150593972437638709312) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 6272523563778688778248) (lf 16711885001) (lf 16711885001))) (node (node (lf 42333143932933) (lf 3309935) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691323553) (lf 13690912844) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 828755800259641370) (lf 15369789603) (lf 15369789603))) (node (node (lf 12013707411) (lf 1008911876090232843) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123812) (lf 8486511179185817124916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 113812943986883) (lf 1026943867457142880) (lf 113812943986883) (lf 113812943986883)) (node (lf 131957436235982) (lf 1071961172301447230) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 828750302433935496) (lf 1117024658043895920) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12282388627) (lf 8486529194683838267446) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1103469879702585366) (lf 62128917192783) (lf 62128917192783)) (lf 1153058410315284664))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 12953329823) (lf 9150620974244193681436) (lf 12953329823) (lf 12953329823)) (node (lf 855787295844221082) (lf 112163608674380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810645) (lf 5903624713299868942348) (lf 1810645) (lf 1810645))) (node (node (lf 918820095555379332) (lf 109961631989771) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11208532105) (lf 7822239241346715402292) (lf 11208532105) (lf 11208532105)) (node (lf 5033746499) (lf 9150666036628746534988) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 828753601907441700) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10182981059645083369476) (lf 13690830859) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879702699) (lf 131953475846196) (lf 11879702699) (lf 11879702699)) (node (lf 972888033719779464) (lf 9150666049822886068324) (lf 972888033719779464) (lf 972888033719779464)) (lf 17181843694)) (node (node (lf 12550643867) (lf 7527082315773431414812) (lf 12550643867) (lf 12550643867)) (node (lf 9002857885867424645268) (lf 954873084648259642) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1103503965234642976) (lf 14295916691) (lf 14295916691)) (lf 17248821441))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 2886000675) (lf 7822239236948668891180) (lf 2886000675) (lf 2886000675)) (node (lf 35738356244535) (lf 131954818023510) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 6272586616372495335436) (lf 15101321375) (lf 15101321375))) (node (node (lf 1695889) (lf 109963243479092) (lf 1695889) (lf 1695889)) (node (lf 58826892337187) (lf 9150449850652492824628) (lf 58826892337187) (lf 58826892337187)) (node (lf 55530505150469) (lf 8855464092651374805076) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805189808295) (lf 101166210678822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117110136283269) (lf 123154362794070) (lf 117110136283269) (lf 117110136283269)) (node (lf 11215908654132681342992) (lf 1008916279908368438) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388872717) (lf 1103478674856214536) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 103914654638235) (lf 100066027552796) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015642841239) (lf 1116994970223034426) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 134701583761450) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185315) (lf 1080973873275338796) (lf 11611185315) (lf 11611185315)) (node (lf 864796144299327662) (lf 1117019164847833190) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123709890961569) (lf 8781541968785162420236) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288604689) (lf 954863182198259723) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 9150503893848021368884) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907571875973) (lf 1080987063388209238) (lf 125907571875973) (lf 125907571875973)) (node (lf 60480320979018) (lf 104465953521726) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14563860629) (lf 15033491552) (lf 14563860629) (lf 14563860629)) (node (lf 16174817457) (lf 8855392018564662329398) (lf 16174817457) (lf 16174817457)) (node (lf 6376005711) (lf 1103475376589717516) (lf 6376005711) (lf 6376005711)) (lf 7986798647)) (node (node (lf 2214846487) (lf 1117002669220626460) (lf 2214846487) (lf 2214846487)) (node (lf 12953526455) (lf 1080973874617516096) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 1103503967247908926) (lf 53332287348821) (lf 53332287348821)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35736342749213) (lf 8412724189696705167388) (lf 35736342749213) (lf 35736342749213)) (node (lf 34088820293658) (lf 125357211287616) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832787659) (lf 828744803935240200) (lf 14832787659) (lf 14832787659))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912193109417990) (lf 9150611975841031946284) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 141300197695665) (lf 123158993305676) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 855785094605422618) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 1116998268757737483) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 123157382692916) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 927851487757353094) (lf 8855473106447699329120) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080995317645164718) (lf 1071964470836527172) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 972878685320429704) (lf 16643981323) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292496) (lf 134700241387542) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105589))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 15100813469) (lf 10469851164) (lf 15100813469) (lf 15100813469)) (node (lf 12953559227) (lf 116561655021652) (lf 12953559227) (lf 12953559227)) (node (lf 15101305037) (lf 6493920523659648335884) (lf 15101305037) (lf 15101305037))) (node (node (lf 253969) (lf 85770967531548) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 8486322028001467220020) (lf 12416589989) (lf 12416589989)) (node (lf 14161584323) (lf 1035944469373567060) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 101166076461092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 99516339626131) (lf 1008922871206674443) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 8855274924974350483510) (lf 11745452199) (lf 11745452199)) (node (lf 58829040083011) (lf 9150666050922397696102) (lf 58829040083011) (lf 58829040083011)) (lf 17181843632)) (node (node (lf 837756402579759250) (lf 810733701947621404) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 531458844581576742) (lf 1035937877941076026) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48933972369429) (lf 1103486373316771876) (lf 48933972369429) (lf 48933972369429)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 8855256905078282829868) (lf 15235063971) (lf 15235063971)) (node (lf 35738356211743) (lf 1035951073020133472) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018337) (lf 8191102043237306908684) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433759) (lf 1008905281637974068) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 1008916279774150708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 11953940565911115702276) (lf 8855473099850629562452) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108012517094375590) (lf 101166478917674) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10256632915856606773254) (lf 136347495612423) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702701) (lf 1117002670965456950) (lf 11879702701) (lf 11879702701)) (node (lf 43985633050636) (lf 1103490769484300296) (lf 43985633050636) (lf 43985633050636)) (lf 1859763)) (node (node (lf 103914654638221) (lf 9150422815860589019164) (lf 103914654638221) (lf 103914654638221)) (node (lf 135802505322647) (lf 123157785346106) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 134701986218032) (lf 48934106587207) (lf 48934106587207)) (lf 3260685))) (node (node (node (lf 1122437) (lf 3244383) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 860289795624386718) (lf 1638506) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9445746397716005191840) (lf 828753600833699860) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 10805715085) (lf 10805715085)) (node (lf 26391299309604) (lf 8486457135990288580660) (lf 26391299309604) (lf 26391299309604)) (node (lf 125908377182341) (lf 1080989262411497558) (lf 125908377182341) (lf 125908377182341)) (node (lf 495454789460115498) (lf 999907981276201030) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 12416376969) (lf 1080989262411497483) (lf 12416376969) (lf 12416376969)) (node (lf 1466419) (lf 1026920777310191670) (lf 1466419) (lf 1466419)) (node (lf 7449731147) (lf 134699570298892) (lf 7449731147) (lf 7449731147)) (lf 16577781943)) (node (node (lf 4228112411) (lf 918820093004709916) (lf 4228112411) (lf 4228112411)) (node (lf 16711622839) (lf 112163071557696) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346977364) (lf 1103512763877933126) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3211543))))) (node (node (node (node (node (lf 90117) (lf 3162395) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 9150539929242110165056) (lf 16711622837) (lf 16711622837)) (node (lf 15101272277) (lf 134706147213392) (lf 15101272277) (lf 15101272277))) (node (node (lf 13490069641) (lf 3211625) (lf 13490069641) (lf 13490069641)) (node (lf 12148056197) (lf 9150539918246993887276) (lf 12148056197) (lf 12148056197)) (node (lf 35738289045536) (lf 8265096220299510841420) (lf 35738289045536) (lf 35738289045536)) (node (lf 6913040483) (lf 828753600967917590) (lf 6913040483) (lf 6913040483))) (node (node (lf 792721505079361672) (lf 102261695397899) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915728511147) (lf 1008905279020646452) (lf 103915728511147) (lf 103915728511147)) (node (lf 8412670172895966150788) (lf 131948912394326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856897071) (lf 130854232637520) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14563942549) (lf 1117019160485757030) (lf 14563942549) (lf 14563942549)) (node (lf 3691405331) (lf 12214517814) (lf 3691405331) (lf 3691405331)) (node (lf 14966972619) (lf 1103473178103300116) (lf 14966972619) (lf 14966972619)) (lf 8121139304))) (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652048) (lf 8486529180390187106332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103916399648923) (lf 9150666030031676768320) (lf 103916399648923) (lf 103916399648923)) (node (lf 14161633435) (lf 6494019600652427411464) (lf 14161633435) (lf 14161633435))) (node (node (lf 112710479126669) (lf 9060565003) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503581351) (lf 1116987273641803820) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 125358016593996) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57181383442468) (lf 747685504442744864) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 29139004465171) (lf 123158724870151) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (node (lf 119310502125765) (lf 9150666047623862812768) (lf 119310502125765) (lf 119310502125765)) (lf 62129856716849)) (node (node (lf 10404224882845128286218) (lf 8412490002516081475612) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3557064724) (lf 9150666024534118629430) (lf 3557064724) (lf 3557064724)) (node (lf 1728595) (lf 134700510019610) (lf 1728595) (lf 1728595)) (lf 1810621))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 15100813457) (lf 7084360466799689891884) (lf 15100813457) (lf 15100813457)) (node (lf 12953559213) (lf 1080980472224153684) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911))) (node (node (lf 385055) (lf 10469212171) (lf 385055) (lf 385055)) (node (lf 101166882275492) (lf 8264979113515059462196) (lf 101166882275492) (lf 101166882275492)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 4353927054535982596134) (lf 855785095410728998) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 14295474325) (lf 1080980466318344199) (lf 14295474325) (lf 14295474325)) (node (lf 16040583343) (lf 8412580088802280210486) (lf 16040583343) (lf 16040583343)) (node (lf 13758980291) (lf 136355548954736) (lf 13758980291) (lf 13758980291)) (lf 811059)) (node (node (lf 18143888187405) (lf 7822239228152575868956) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091751) (lf 9150503897146556252218) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734747664404) (lf 134702523793446) (lf 46734747664404) (lf 46734747664404)) (lf 3318163))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 106115691405487) (lf 1035953272043389028) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332622835744) (lf 909828289194442764) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1140957193) (lf 1116991671687872523) (lf 1140957193) (lf 1140957193)) (node (lf 102816082649251) (lf 1117002670831239220) (lf 102816082649251) (lf 102816082649251)) (node (lf 125907840311491) (lf 14227947604) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 8781505956480817807402) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12282159251) (lf 1026943869403299936) (lf 12282159251) (lf 12282159251)) (node (lf 12953460909) (lf 918834386655871030) (lf 12953460909) (lf 12953460909)) (node (lf 990904631520952460) (lf 134699302060040) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007253)) (node (node (lf 8117288054694580748428) (lf 954873082634993692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9076626847213796245654) (lf 126456320278586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 134703463465030) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)))) (node (node (node (node (lf 155655) (lf 3293467) (lf 155655) (lf 155655)) (node (lf 10671579287) (lf 1008892084881113116) (lf 10671579287) (lf 10671579287)) (node (lf 16711688377) (lf 1080969471202082880) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930377) (lf 5460866824533992112136) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 352267) (lf 3162479) (lf 352267) (lf 352267)) (node (lf 125906229436549) (lf 1116987273641639980) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691389105) (lf 1026932871938097228) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1071957876451164182) (lf 7181492323) (lf 7181492323))) (node (node (lf 1812127763) (lf 109964048203787) (lf 1812127763) (lf 1812127763)) (node (lf 103915460059277) (lf 1116991671688151092) (lf 103915460059277) (lf 103915460059277)) (node (lf 12027736546106338197510) (lf 16107044950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503516619794991923246) (lf 130854232637544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14563942537) (lf 1106026) (lf 14563942537) (lf 14563942537)) (node (lf 12148170899) (lf 8855446061760190873654) (lf 12148170899) (lf 12148170899)) (node (lf 16040845519) (lf 134700107169812) (lf 16040845519) (lf 16040845519)) (lf 141303956299961))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 10805829789) (lf 125354795368476) (lf 10805829789) (lf 10805829789)) (node (lf 105015911211163) (lf 1008918480139583564) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960373571738) (lf 1071957875511640072) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 112711552835717) (lf 819740903148535836) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294659) (lf 1080976068272013388) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370116) (lf 999900283084193824) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 46732801122309) (lf 131954818211952) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 1116991671688314932) (lf 4228243495) (lf 4228243495)) (node (lf 118760746303684) (lf 126459138850916) (lf 118760746303684) (lf 118760746303684)) (lf 62129789599792)) (node (node (lf 10671595675) (lf 94568469331996) (lf 10671595675) (lf 10671595675)) (node (lf 9002857885867424759956) (lf 9150449853951027707962) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 1103486373048336416) (lf 5839151123) (lf 5839151123)) (lf 17249018049))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 12684992669) (lf 125357748158550) (lf 12684992669) (lf 12684992669)) (node (lf 1576312652513787934) (lf 666609717644263436) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 1187975) (lf 11543085067) (lf 1187975) (lf 1187975)) (node (lf 101166882259080) (lf 7527136372163099492404) (lf 101166882259080) (lf 101166882259080)) (node (lf 55530505150531) (lf 123159530176596) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 101166210482214) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 99516339626117) (lf 14227767303) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416605713) (lf 918844287360794678) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388921925) (lf 1103469878763061256) (lf 44535388921925) (lf 44535388921925)) (lf 2007267)) (node (node (lf 17594132365324) (lf 819740901202378780) (lf 17594132365324) (lf 17594132365324)) (node (lf 135802102669479) (lf 116560715481146) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 134701315325990) (lf 119311307415701) (lf 119311307415701)) (lf 3227913))) (node (node (node (lf 1630343) (lf 3178841) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 1008916279237279788) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 15302459492) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490649) (lf 7305766414088694906892) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 2214731785) (lf 109963377696822) (lf 2214731785) (lf 2214731785)) (node (lf 102266125508770) (lf 8265060178308352278580) (lf 102266125508770) (lf 102266125508770)) (node (lf 112713432342661) (lf 1026943867054456918) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361844068098148) (lf 972874282441506864) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10805764245) (lf 1080987063388209163) (lf 10805764245) (lf 10805764245)) (node (lf 132504104607917) (lf 8412670160794827784246) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 1103469879031496716) (lf 1695823) (lf 1695823)) (lf 8121147479)) (node (node (lf 8117414157133615890572) (lf 1035937875927810076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12416639157) (lf 109964048384064) (lf 12416639157) (lf 12416639157)) (node (lf 4353854988144777773078) (lf 16443179112) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3178773)))) (node (node (node (node (lf 286739) (lf 3244321) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 1080949679992782876) (lf 14966579351) (lf 14966579351)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554312) (lf 6493884492663606050824) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 10846928735012479320070) (lf 123156845821996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744817) (lf 8412724216084984234060) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 765696604417376282) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161191059) (lf 1026926277217255488) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 1008905279691817012) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 127007083520195) (lf 8855464099248444571744) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436235950) (lf 8781623061066245931070) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 972865490509791368) (lf 16107044875) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550824099) (lf 1026920777712959542) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 1103478675795738646) (lf 62128917192781) (lf 62128917192781)) (lf 9445854497302812229816))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 15100813471) (lf 126454307012636) (lf 15100813471) (lf 15100813471)) (node (lf 855787295844155546) (lf 1080976074177642572) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810637) (lf 6051198665889813790732) (lf 1810637) (lf 1810637))) (node (node (lf 918828891648401540) (lf 85770967367708) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589991) (lf 819754093999734836) (lf 12416589991) (lf 12416589991)) (node (lf 5570617411) (lf 136353133035596) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 765702103586127908) (lf 1892455) (lf 1892455))) (node (node (lf 10537312403) (lf 116557292945492) (lf 10537312403) (lf 10537312403)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (node (lf 118760746303624) (lf 131956697071716) (lf 118760746303624) (lf 118760746303624)) (lf 140753663541424)) (node (node (lf 10671579283) (lf 8264952078723155656732) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 109963645730874) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 134700912672800) (lf 1728707) (lf 1728707)) (lf 1157561459784024256))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 8264961094718503436332) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244527) (lf 136352864600150) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 738667311682322444) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1302663) (lf 109963242799115) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 105565196386356) (lf 58827831877675) (lf 58827831877675)) (node (lf 55531042021381) (lf 9150611997831264501844) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846534) (lf 1071957877524906022) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7822230220957683957892) (lf 125353386082390) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795126800) (lf 1026930678417883190) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 43985633099844) (lf 134702523547656) (lf 43985633099844) (lf 43985633099844)) (lf 2023635)) (node (node (lf 86322065875085) (lf 8264979100320919928860) (lf 86322065875085) (lf 86322065875085)) (node (lf 100617327796375) (lf 12482953274) (lf 100617327796375) (lf 100617327796375)) (node (lf 9002984002601856041108) (lf 134702523875376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765))) (node (node (node (lf 1188959098322862084) (lf 3342681) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056227) (lf 13423181868) (lf 12148056227) (lf 12148056227)) (node (lf 864796144299327646) (lf 15436677222) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 141302345441441) (lf 972854491232206860) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5436088337) (lf 100064618528822) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 112162266251316) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377247941) (lf 15033172054) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320978986) (lf 1071961177267748926) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805764233) (lf 15033171979) (lf 10805764233) (lf 10805764233)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 7449747535) (lf 1103478675124649996) (lf 7449747535) (lf 7449747535)) (lf 7986667575)) (node (node (lf 4228128799) (lf 13423050780) (lf 4228128799) (lf 4228128799)) (node (lf 12953526455) (lf 1117002671636545600) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 1103512763341062206) (lf 66526426882133) (lf 66526426882133)) (lf 3293461)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 8486511165991677591580) (lf 53330676293663) (lf 53330676293663)) (node (lf 34088820228122) (lf 9150620994035402981440) (lf 34088820228122) (lf 34088820228122)) (node (lf 14832722075) (lf 720650712538939400) (lf 14832722075) (lf 14832722075))) (node (node (lf 81000834017453136398098442) (lf 85770966892555) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197630113) (lf 8486529206778466173004) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139264581) (lf 909828290133966874) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 12013756563) (lf 12886007872) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 8486529193584326639668) (lf 1433647) (lf 1433647)) (node (lf 8486430125394151096454) (lf 9150621011627589025888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 1071975465952673872) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 972878685320413320) (lf 6715389547731715719196) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 29140480991253) (lf 8855473083357955145782) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540220432) (lf 1103500666028621846) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2105565))) (node (node (node (lf 1409392645) (lf 3326257) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 9150666010240467468316) (lf 106113677893777) (lf 106113677893777)) (node (lf 12685107381) (lf 1008922878186094676) (lf 12685107381) (lf 12685107381)) (node (lf 15101304989) (lf 828743704692031500) (lf 15101304989) (lf 15101304989))) (node (node (lf 647185) (lf 85769020735499) (lf 647185) (lf 647185)) (node (lf 11879620745) (lf 8855256909476329340980) (lf 11879620745) (lf 11879620745)) (node (lf 15235326147) (lf 1080980466318360660) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 1071957877390688292) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108525670547) (lf 1026937272333533268) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 9150422830154240180278) (lf 12819226795) (lf 12819226795)) (node (lf 12175202411205714526218) (lf 131956831289446) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 974947)) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 1286173) (lf 1286173)) (node (lf 531458844581576726) (lf 109963645894714) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 46734814781461) (lf 134701180911652) (lf 46734814781461) (lf 46734814781461)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 11476983971) (lf 9150404810258172526636) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148527) (lf 123158724952160) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 828755799320117260) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695903) (lf 1026919680147488820) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 1026930678283665460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713432342723) (lf 9150621005030519259220) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720617126) (lf 972878685991010346) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10256777031044682629126) (lf 136348502523990) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030849709) (lf 13423263798) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 1103492968507588616) (lf 112713566560397) (lf 112713566560397)) (lf 1728691)) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (node (lf 135801968320663) (lf 8486529196882861523002) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 1103500667773452336) (lf 52232775721031) (lf 52232775721031)) (lf 3293453))) (node (node (node (lf 13490004101) (lf 3277151) (lf 13490004101) (lf 13490004101)) (node (lf 125906229436579) (lf 954857684774584364) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1117024662405972080) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 909808493958610964) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11879456909) (lf 12214255623) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309580) (lf 954862084163272756) (lf 26391299309580) (lf 26391299309580)) (node (lf 8412670172896167502018) (lf 1117018059967332438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 1071965575314260038) (lf 1957999) (lf 1957999))) (node (node (lf 14563860617) (lf 1117018060974129252) (lf 14563860617) (lf 14563860617)) (node (lf 3691421747) (lf 1035927976699150390) (lf 3691421747) (lf 3691421747)) (node (lf 6375989319) (lf 1103503963892465676) (lf 6375989319) (lf 6375989319)) (lf 136356019617974)) (node (node (lf 6375596059) (lf 9150503880653881835548) (lf 6375596059) (lf 6375596059)) (node (lf 16711622839) (lf 954868679890862144) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956297302) (lf 134703731048522) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3227927))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 8855392004271011168284) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 116561118134336) (lf 16711622837) (lf 16711622837)) (node (lf 136903762026697) (lf 1103503968992739416) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1646729) (lf 3228009) (lf 1646729) (lf 1646729)) (node (lf 15369412773) (lf 116559775957036) (lf 15369412773) (lf 15369412773)) (node (lf 4362469408) (lf 954875278302806092) (lf 4362469408) (lf 4362469408)) (node (lf 7181475939) (lf 972878684648833046) (lf 7181475939) (lf 7181475939))) (node (node (lf 1204243) (lf 1116994971229945914) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 1026919677798563892) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172896167501956) (lf 136347495776342) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13503521126143666995246) (lf 999917876880851032) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14563844233) (lf 15436144742) (lf 14563844233) (lf 14563844233)) (node (lf 12282405043) (lf 8412724203990356328502) (lf 12282405043) (lf 12282405043)) (node (lf 16040714443) (lf 1103478675661520916) (lf 16040714443) (lf 16040714443)) (lf 8121139288))) (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 1026906484061798428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103916399583387) (lf 136352327729216) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060556353738) (lf 891813890416492552) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 112711552868493) (lf 136348502523915) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503646887) (lf 11543593004) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 1035940071595622476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531914428452) (lf 792721500716531744) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 46732801122323) (lf 125357748445284) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 110514274869385) (lf 131956428636256) (lf 110514274869385) (lf 110514274869385)) (lf 62129454063665)) (node (node (lf 10404224882845061103626) (lf 8486276978811053899804) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1103473178908606496) (lf 5839167571) (lf 5839167571)) (lf 140753864720572))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 15101075617) (lf 8264952087519248678956) (lf 15101075617) (lf 15101075617)) (node (lf 12953559197) (lf 1117009269243183188) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001999) (lf 666609716033650700) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 96768164659336) (lf 8412553066105004310580) (lf 96768164659336) (lf 96768164659336)) (node (lf 15235375299) (lf 1008922871877861460) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 882806693175001126) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12147925125) (lf 1080980466318344203) (lf 12147925125) (lf 12147925125)) (node (lf 1450033) (lf 8855301946572114755638) (lf 1450033) (lf 1450033)) (node (lf 13893198019) (lf 1103458883646619656) (lf 13893198019) (lf 13893198019)) (lf 679987)) (node (node (lf 17594132414484) (lf 819740899860201500) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015777091735) (lf 8265096210403906191418) (lf 105015777091735) (lf 105015777091735)) (node (lf 48384216432660) (lf 1103486373450989606) (lf 48384216432660) (lf 48384216432660)) (lf 3350935))) (node (node (node (lf 1122439) (lf 3260753) (lf 1122439) (lf 1122439)) (node (lf 29140078338083) (lf 105564659515436) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691405471) (lf 125357748207716) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332220182560) (lf 972878683977744396) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 2214731789) (lf 12080021511) (lf 2214731789) (lf 2214731789)) (node (lf 837765199746654370) (lf 13423247412) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 125908377182403) (lf 9150666041026793046100) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 909828291610361904) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12282224791) (lf 1026943867054456843) (lf 12282224791) (lf 12282224791)) (node (lf 11879686289) (lf 9150503894947532996662) (lf 11879686289) (lf 11879686289)) (node (lf 112713499443340) (lf 1103512759717183496) (lf 112713499443340) (lf 112713499443340)) (lf 2007221)) (node (node (lf 8117414157133615939732) (lf 109961632464924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9076653869361651826838) (lf 12483117114) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 16443179088) (lf 65427317907527) (lf 65427317907527)) (lf 3260687)))) (node (node (node (node (lf 155659) (lf 3326235) (lf 155659) (lf 155659)) (node (lf 12819095707) (lf 1026906483659030556) (lf 12819095707) (lf 12819095707)) (node (lf 2039993) (lf 1116998268757917760) (lf 2039993) (lf 2039993)) (node (lf 15101272265) (lf 6051162634893771505672) (lf 15101272265) (lf 15101272265))) (node (node (lf 614411) (lf 3244399) (lf 614411) (lf 614411)) (node (lf 8412526040113556504708) (lf 8412724198492798189612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389089) (lf 1035940071327055948) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 6272613645666841002010) (lf 15504023779) (lf 15504023779))) (node (node (lf 10134659219) (lf 105562176667712) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 12080300084) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504854511622) (lf 16643981398) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132507192058063) (lf 8781532989073698357310) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14564139169) (lf 868363) (lf 14564139169) (lf 14564139169)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 1071978770998051014) (lf 1103503964429336596) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141303956054201))) (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 1035913683316555804) (lf 106113677910173) (lf 106113677910173)) (node (lf 102816351084699) (lf 1026932878649098316) (lf 102816351084699) (lf 102816351084699)) (node (lf 122059885199514) (lf 5534689831825006821388) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 112711552966797) (lf 837755296490422283) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879637157) (lf 900819993112264756) (lf 11879637157) (lf 11879637157)) (node (lf 5033730115) (lf 1117004865827848268) (lf 5033730115) (lf 5033730115)) (node (lf 134155788370084) (lf 1071957877122252832) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10182836931262867980292) (lf 136352864723064) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449468967) (lf 12080463924) (lf 7449468967) (lf 7449468967)) (node (lf 972888033719779464) (lf 1117018059967381604) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129386946608)) (node (node (lf 102814874558611) (lf 6715425576528734748700) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 105565599039546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1745107) (lf 134700912476192) (lf 1745107) (lf 1745107)) (lf 17248952545))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 2617548835) (lf 98967589650476) (lf 2617548835) (lf 2617548835)) (node (lf 7084401006900703232156) (lf 126457259802710) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12913153249393488019486) (lf 8781316788803793485836) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1302673) (lf 864790093561856052) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 8265006135112823734324) (lf 1400875) (lf 1400875)) (node (lf 55531042021443) (lf 8486529211176512684116) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 972878685722574886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117108525670533) (lf 14228185172) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 954873084379824182) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921869) (lf 1103472077786349576) (lf 44535388921869) (lf 44535388921869)) (lf 2007251)) (node (node (lf 88521223397525) (lf 8855256896282189807644) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802102669463) (lf 1026922976333447226) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 1103478677137915946) (lf 121510330671253) (lf 121510330671253)) (lf 3260681))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 10773132750418740527108) (lf 1026930677746794540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 105015911309471) (lf 126457259835494) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 8781505939988143390732) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3288473609) (lf 954863182198259719) (lf 3288473609) (lf 3288473609)) (node (lf 102266259726498) (lf 8412634130898297126964) (lf 102266259726498) (lf 102266259726498)) (node (lf 125908377215173) (lf 1035951066443415638) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 891817192172601406) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659209) (lf 1117015861950873696) (lf 10134659209) (lf 10134659209)) (node (lf 132503030833297) (lf 8486457137089800208438) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465227) (lf 1103472078054785036) (lf 5436465227) (lf 5436465227)) (lf 8121147447)) (node (node (lf 1302559) (lf 109961632628764) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 1008916280579457088) (lf 12416639157) (lf 12416639157)) (node (lf 4353827965996922093590) (lf 134706147819630) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3195157)))) (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 1116978477548617756) (lf 14966841503) (lf 14966841503)) (node (lf 32439015923739) (lf 1026926275271098432) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967087307) (lf 828739306377019400) (lf 14967087307) (lf 14967087307))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794593103878) (lf 8486529189186280128556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744801) (lf 1008918473831350348) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 7969759136447480545306) (lf 15504007331) (lf 15504007331))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580123788) (lf 8855446060660679245876) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 127007486189767) (lf 9150612004428334268512) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080995317645164718) (lf 1071961172301643838) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 972878685320429716) (lf 16643981319) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550824083) (lf 8855464076158700388406) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418129) (lf 134702523662358) (lf 62127843418129) (lf 62127843418129)) (lf 1121531563521802424))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 10805813393) (lf 1080949679992946716) (lf 10805813393) (lf 10805813393)) (node (lf 846779546229620890) (lf 1117004871196672076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810589) (lf 6124985642184786214924) (lf 1810589) (lf 1810589))) (node (node (lf 918828892453732493) (lf 1008892087498440732) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879637129) (lf 8264961099116549947444) (lf 11879637129) (lf 11879637129)) (node (lf 13356277955) (lf 1008922871206690900) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 792723701350400036) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12147925139) (lf 1008922871206674439) (lf 12147925139) (lf 12147925139)) (node (lf 12819243183) (lf 900822192269770806) (lf 12819243183) (lf 12819243183)) (node (lf 118760746287240) (lf 136354743648356) (lf 118760746287240) (lf 118760746287240)) (lf 16175186096)) (node (node (lf 12550660251) (lf 8412526031313100505116) (lf 12550660251) (lf 12550660251)) (node (lf 30239992635415) (lf 1008916280176803898) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 1103475378200330276) (lf 1728659) (lf 1728659)) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244511) (lf 1638486) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297))) (node (node (lf 1433735) (lf 954862086109429812) (lf 1433735) (lf 1433735)) (node (lf 32438747488291) (lf 954873084245606452) (lf 32438747488291) (lf 32438747488291)) (node (lf 11953868503918561476612) (lf 125358553464916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108016365720846502) (lf 792726999885283370) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1237015) (lf 126452897726550) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 1035937877672640566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 43985633099788) (lf 1103486371437723656) (lf 43985633099788) (lf 43985633099788)) (lf 2023603)) (node (node (lf 103914386186381) (lf 8412553052910864777244) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015642742935) (lf 8412724206189379584058) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149))) (node (node (node (lf 145136138895364) (lf 3162463) (lf 145136138895364) (lf 145136138895364)) (node (lf 15369281699) (lf 918828889097732140) (lf 15369281699) (lf 15369281699)) (node (lf 864796144299262110) (lf 131954818023530) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564942040) (lf 8781650055176219508748) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5436219409) (lf 1008906378532012043) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 8265096207105371308084) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 1035953265466703958) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320782378) (lf 107764488208452) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12416458903) (lf 1035953267681312868) (lf 12416458903) (lf 12416458903)) (node (lf 132504104607889) (lf 116560447045686) (lf 132504104607889) (lf 132504104607889)) (node (lf 5302214727) (lf 1103486371706159116) (lf 5302214727) (lf 5302214727)) (lf 16712130791)) (node (node (lf 6375612447) (lf 7822338307344378200092) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 13423345728) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769431) (lf 134703462613062) (lf 66526963769431) (lf 66526963769431)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 1008892085552283676) (lf 53330676293661) (lf 53330676293661)) (node (lf 32438948806682) (lf 126456722931776) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967005387) (lf 6272631650169745866760) (lf 14967005387) (lf 14967005387))) (node (node (lf 81000834017453136196747268) (lf 98965106622475) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282290339) (lf 9150620983040286703660) (lf 12282290339) (lf 12282290339)) (node (lf 7121298999747529801888) (lf 1026932872340865100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731139264549) (lf 972878684917268506) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 14161240211) (lf 12885426187) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 1026919678201331764) (lf 3288719403) (lf 3288719403)) (node (lf 1035937878814244998) (lf 126458870415456) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1974385)) (node (node (lf 1269787) (lf 900814493943431196) (lf 1269787) (lf 1269787)) (node (lf 3557179428) (lf 126456051843126) (lf 3557179428) (lf 3557179428)) (node (lf 101553901350691461298487312) (lf 1103503964563554326) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2105533))) (node (node (node (lf 2483134469) (lf 3162431) (lf 2483134469) (lf 2483134469)) (node (lf 123705863938193) (lf 131951865233436) (lf 123705863938193) (lf 123705863938193)) (node (lf 12685107373) (lf 1026937276695609428) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 7010429357724455305228) (lf 14832804045) (lf 14832804045))) (node (node (lf 253963) (lf 1116978478555529244) (lf 253963) (lf 253963)) (node (lf 12416491657) (lf 9150404814656219037748) (lf 12416491657) (lf 12416491657)) (node (lf 13624729795) (lf 1117009263874195540) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 8781505953182282924068) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 117110136283283) (lf 1035944471588290644) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (node (lf 99740291179273090748661770) (lf 136354877866086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091763) (lf 1080973874214862906) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 1103503965503078436) (lf 48933972254741) (lf 48933972254741)) (lf 3252619))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 96111964126363120197550110) (lf 1080987069293920352) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 765688907835981836) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695919) (lf 98965107064884) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 1035937877538422836) (lf 96218878664867) (lf 96218878664867)) (node (lf 117111478853827) (lf 126458065109076) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 1071957877793341482) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777044238822162438) (lf 136347495612427) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953460911) (lf 7822338321638029361206) (lf 12953460911) (lf 12953460911)) (node (lf 121509793849485) (lf 134699301863432) (lf 121509793849485) (lf 121509793849485)) (lf 1108019663920054450)) (node (node (lf 103914386137229) (lf 900825489059872796) (lf 103914386137229) (lf 103914386137229)) (node (lf 7010591510958326464662) (lf 8855464078357723643962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 134701986414640) (lf 52232775720983) (lf 52232775720983)) (lf 3326221))) (node (node (node (lf 13490004101) (lf 3318163) (lf 13490004101) (lf 13490004101)) (node (lf 12148121765) (lf 8265096202707324796972) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 16107765872) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909216) (lf 972858889278717972) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 10805715081) (lf 12214255627) (lf 10805715081) (lf 10805715081)) (node (lf 24741830492172) (lf 8855392017465150701620) (lf 24741830492172) (lf 24741830492172)) (node (lf 7822338331541218279556) (lf 15301640278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 111063023091786) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14564139159) (lf 15301927012) (lf 14564139159) (lf 14564139159)) (node (lf 3959857203) (lf 100062672371766) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 1103512759985618956) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 4228112407) (lf 112160655638556) (lf 4228112407) (lf 4228112407)) (node (lf 12953526453) (lf 8265096213702441074752) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248956297300) (lf 134703731245130) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3277079))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 9150539909450900865052) (lf 12819112095) (lf 12819112095)) (node (lf 1581241) (lf 1008911876090413120) (lf 1581241) (lf 1581241)) (node (lf 14564368585) (lf 134704670769240) (lf 14564368585) (lf 14564368585))) (node (node (lf 106507) (lf 3309929) (lf 106507) (lf 106507)) (node (lf 15369281669) (lf 1026915279752052780) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421873) (lf 8855392030659290234956) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 999900282413105174) (lf 6778806339) (lf 6778806339))) (node (node (lf 1543675923) (lf 12482723851) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059301) (lf 98963160743988) (lf 103915460059301) (lf 103915460059301)) (node (lf 1630279) (lf 868438) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 118759604682840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14564139157) (lf 15435874315) (lf 14564139157) (lf 14564139157)) (node (lf 12550840499) (lf 8486511180285328752694) (lf 12550840499) (lf 12550840499)) (node (lf 14966972615) (lf 1103486372243030036) (lf 14966972615) (lf 14966972615)) (lf 8121024600))) (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225552) (lf 8855464061865049227292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911276715) (lf 954875284611039308) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060556353690) (lf 972878683709308936) (lf 122060556353690) (lf 122060556353690))) (node (node (lf 95118293049477) (lf 810733703893778460) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005875298467) (lf 9150666019036560490540) (lf 127005875298467) (lf 127005875298467)) (node (lf 9445602263833815416992) (lf 8855473095452583051340) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57181383196708) (lf 8781442900588476366880) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 29139004465157) (lf 126457260073062) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243499) (lf 9150620987438333214772) (lf 4228243499) (lf 4228243499)) (node (lf 119310502125705) (lf 136354475212896) (lf 119310502125705) (lf 119310502125705)) (lf 62129789796432)) (node (node (lf 87421711769747) (lf 774704904928591900) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 136351656640566) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933443) (lf 1103478676466827296) (lf 5704933443) (lf 5704933443)) (lf 17249018097))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454609) (lf 8412526040109193527340) (lf 123708011454609) (lf 123708011454609)) (node (lf 12685058221) (lf 14228717652) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 7969660049559096819724) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 647215) (lf 1026915279751708683) (lf 647215) (lf 647215)) (node (lf 101166211170440) (lf 9150422829054728552500) (lf 101166211170440) (lf 101166211170440)) (node (lf 8338874188302428700867) (lf 8855446078252865290324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 891813892429758502) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14295408773) (lf 1117009264881107028) (lf 14295408773) (lf 14295408773)) (node (lf 35737416622125) (lf 9150449851752004452406) (lf 35737416622125) (lf 35737416622125)) (node (lf 113263389532354) (lf 1103463281693196296) (lf 113263389532354) (lf 113263389532354)) (lf 64877763379250)) (node (node (lf 17594132414476) (lf 8412535038512355262492) (lf 17594132414476) (lf 17594132414476)) (node (lf 135802505339063) (lf 8855392020763685584954) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 134701315129382) (lf 119311307530437) (lf 119311307530437)) (lf 3178761))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 55528894275619) (lf 954873083708735532) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691372719) (lf 1080989268317175908) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212121) (lf 999900281742016524) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 95669055742114) (lf 7822338320538517733428) (lf 95669055742114) (lf 95669055742114)) (node (lf 117111747322053) (lf 131955623329876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551800420) (lf 972878686393663536) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 100615985488019) (lf 123154362876000) (lf 100615985488019) (lf 100615985488019)) (node (lf 16174686381) (lf 112162400469046) (lf 16174686381) (lf 16174686381)) (node (lf 120960038027404) (lf 1103463281961631756) (lf 120960038027404) (lf 120960038027404)) (lf 2023543)) (node (node (lf 8117414157133615939724) (lf 1008916278163537948) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9076653868811560468630) (lf 136351925076026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 134704671424600) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)))) (node (node (node (node (lf 286731) (lf 3178785) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 1035913683047989276) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 12885606464) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 6124949611188743929864) (lf 16711950553) (lf 16711950553))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 1008900881645305900) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 112157300277324) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 828753601236353050) (lf 15369789635) (lf 15369789635))) (node (node (lf 10403094675) (lf 1008911878707740736) (lf 10403094675) (lf 10403094675)) (node (lf 103915460010125) (lf 8412724202890844700724) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768159698950) (lf 8486529217773582450784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 7453376422963449479230) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14564139145) (lf 1117024657037197319) (lf 14564139145) (lf 14564139145)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412365) (lf 1103512760522489876) (lf 53331750412365) (lf 53331750412365)) (lf 1153058410315284696))) (node (node (node (lf 873787397950718084) (lf 3309867) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954589) (lf 8855473069064303984668) (lf 123705863954589) (lf 123705863954589)) (node (lf 855787295844221098) (lf 1035940077903855692) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843421) (lf 5682263784414951669772) (lf 1843421) (lf 1843421))) (node (node (lf 774704907479523460) (lf 109961632866332) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416508069) (lf 7527091336166825705524) (lf 12416508069) (lf 12416508069)) (node (lf 5570601027) (lf 13691076684) (lf 5570601027) (lf 5570601027)) (node (lf 1099004218327990436) (lf 1071944679627030560) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10182981046450943836164) (lf 1638535) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7449600047) (lf 9150666023434607001652) (lf 7449600047) (lf 7449600047)) (node (lf 110514207752328) (lf 15301689444) (lf 110514207752328) (lf 110514207752328)) (lf 141303419363505)) (node (node (lf 10537361555) (lf 900818891990007836) (lf 10537361555) (lf 10537361555)) (node (lf 9002857884217955877012) (lf 918844287629230138) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1103500666699710496) (lf 14295916739) (lf 14295916739)) (lf 17248952513))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 900819992575393836) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 13422641238) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 8781325796003048243212) (lf 15101321423) (lf 15101321423))) (node (node (lf 1433745) (lf 864790088797028363) (lf 1433745) (lf 1433745)) (node (lf 58827026571307) (lf 8412580087702768582708) (lf 58827026571307) (lf 58827026571307)) (node (lf 55531042086981) (lf 1026937270387376212) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 999900283486847014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117110136348821) (lf 14227767307) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446929) (lf 109963377295414) (lf 62126769446929) (lf 62126769446929)) (node (lf 42336231399437) (lf 1103473177297993736) (lf 42336231399437) (lf 42336231399437)) (lf 2007219)) (node (node (lf 88521223397517) (lf 9150404801462079504412) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642841255) (lf 1080966172667199546) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 134701583564842) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449))) (node (node (node (lf 1188959098322862084) (lf 3227993) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10773348923200854310916) (lf 1035937877001551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7084410014100092207262) (lf 1080990367828803686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345490593) (lf 8191246158425383026700) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 5435957257) (lf 954863185621057590) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 918833287144243252) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 123152416637014) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 909831590682116158) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12416376981) (lf 1117015860944044043) (lf 12416376981) (lf 12416376981)) (node (lf 12953460881) (lf 954863183674900534) (lf 12953460881) (lf 12953460881)) (node (lf 5436465223) (lf 1103473177566429196) (lf 5436465223) (lf 5436465223)) (lf 7986798679)) (node (node (lf 2214846491) (lf 1080973872201596956) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 1035937878343729216) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 134702925742142) (lf 1777753) (lf 1777753)) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3326241) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 10469687324) (lf 1318945) (lf 1318945)) (node (lf 34088820293674) (lf 9150611986836148224064) (lf 34088820293674) (lf 34088820293674)) (node (lf 14967087259) (lf 8781280757807751200776) (lf 14967087259) (lf 14967087259))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912192639614982) (lf 1026915280154820652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557105825) (lf 9150593979034708475980) (lf 106115557105825) (lf 106115557105825)) (node (lf 1035953273856082082) (lf 8191120065332397817882) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 12013723795) (lf 105562176831552) (lf 12013723795) (lf 12013723795)) (node (lf 846771849111306380) (lf 9150593965840568942644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127007486173379) (lf 125359358771296) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957436039342) (lf 972885277557784644) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 972878684649324680) (lf 16644104312) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6863008549520194945170) (lf 9150611981338590085174) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716473473078771788) (lf 1103486372377247766) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1153058410180837560))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 12953329821) (lf 1116978477548781596) (lf 12953329821) (lf 12953329821)) (node (lf 855786745484361882) (lf 13691846732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 6272559594774731063308) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828892453707908) (lf 1026906486007955484) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416508041) (lf 8412535051706494795828) (lf 12416508041) (lf 12416508041)) (node (lf 13624713411) (lf 1026937269984608340) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 972878685588357156) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 14295408787) (lf 14295408787)) (node (lf 16040468655) (lf 837769592020877366) (lf 16040468655) (lf 16040468655)) (node (lf 1663051) (lf 1117019159479009382) (lf 1663051) (lf 1663051)) (lf 140753663541424)) (node (node (lf 12550627475) (lf 8486313007608072929308) (lf 12550627475) (lf 12550627475)) (node (lf 34638307581975) (lf 1026930678686318650) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 819749697295401004) (lf 12013838499) (lf 12013838499)) (node (lf 35738356211759) (lf 1026943873765376096) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018385) (lf 7010510422517748121612) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695879) (lf 98965106901044) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 109963243077684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11953940561512599404548) (lf 1035944469642133588) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1071983720075411622) (lf 909828291207708714) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 47832447049751) (lf 9060565078) (lf 47832447049751) (lf 47832447049751)) (node (lf 11216124835161333678096) (lf 1080973873946427446) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 42336164282380) (lf 1103489669972656136) (lf 42336164282380) (lf 42336164282380)) (lf 1859795)) (node (node (lf 88521223348365) (lf 837755299711893532) (lf 88521223348365) (lf 88521223348365)) (node (lf 135802505322663) (lf 1008908578226700346) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834291348) (lf 1103492971191943216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301))) (node (node (node (lf 145136608681990) (lf 3211615) (lf 145136608681990) (lf 145136608681990)) (node (lf 99517413499043) (lf 9150503889449974857772) (lf 99517413499043) (lf 99517413499043)) (node (lf 864796144030826654) (lf 136352864600170) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764448) (lf 7969714097152671875092) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8412670159695316156468) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840311429) (lf 125351439925334) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830449360938) (lf 972886383511928902) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14563942551) (lf 1080989263955099748) (lf 14563942551) (lf 14563942551)) (node (lf 8855301943827497320592) (lf 1008906378532274230) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6375989323) (lf 1103490769752735756) (lf 6375989323) (lf 6375989323)) (lf 16712130743)) (node (node (lf 2080595991) (lf 8412634117704157593628) (lf 2080595991) (lf 2080595991)) (node (lf 1515703) (lf 9150503900445091135552) (lf 1515703) (lf 1515703)) (node (lf 66526963769429) (lf 134703462809670) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 53330676293649) (lf 9150593952646429409308) (lf 53330676293649) (lf 53330676293649)) (node (lf 105016045559979) (lf 1116998268758081600) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967005339) (lf 6493992579054663139336) (lf 14967005339) (lf 14967005339))) (node (node (lf 112709673787525) (lf 116557292929035) (lf 112709673787525) (lf 112709673787525)) (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 8855464088253328293964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139018789) (lf 999900282681540634) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7748434236364146507923) (lf 116561655423060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 8855464075059188760628) (lf 3288719399) (lf 3288719399)) (node (lf 1035941177416278150) (lf 1117015860944126048) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129856913489)) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557179412) (lf 1080963973644107830) (lf 3557179412) (lf 3557179412)) (node (lf 12396716473473078771728) (lf 134702523695130) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007261))) (node (node (node (lf 4630618117) (lf 3309887) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454621) (lf 136349911810076) (lf 123708011454621) (lf 123708011454621)) (node (lf 12685107357) (lf 1035944475950366804) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 7231790286609372577804) (lf 14832803997) (lf 14832803997))) (node (node (lf 385035) (lf 1116978477548142603) (lf 385035) (lf 385035)) (node (lf 12416589961) (lf 100067638165556) (lf 12416589961) (lf 12416589961)) (node (lf 14161600707) (lf 14227783764) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 828755801064947750) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537312389) (lf 116557293109332) (lf 10537312389) (lf 10537312389)) (node (lf 12819226791) (lf 900825490804703286) (lf 12819226791) (lf 12819226791)) (node (lf 12175328513094792527882) (lf 1117024657037197418) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 974899)) (node (node (lf 18143888236557) (lf 900819991501651996) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957927) (lf 1117002671233892410) (lf 101717107957927) (lf 101717107957927)) (node (lf 48384216547396) (lf 134701181108260) (lf 48384216547396) (lf 48384216547396)) (lf 3260675))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 9150422824656682041388) (lf 15235113123) (lf 15235113123)) (node (lf 11732417495893935505438) (lf 1117015866312949856) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332622901328) (lf 765688909446594572) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 927837191354318982) (lf 98963160465419) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 109963243241524) (lf 102816082665643) (lf 102816082665643)) (node (lf 125907571876035) (lf 1080980466318524500) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243941) (lf 7231979454286396899370) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 84023517546408279781031942) (lf 1106006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686383) (lf 8412634131997808754742) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 1103500665089097736) (lf 121509793800333) (lf 121509793800333)) (lf 2040053)) (node (node (lf 121506572181645) (lf 9150449837458353291292) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653869361651925158) (lf 9150611983537613340730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 1103512762401538096) (lf 48934106488855) (lf 48934106488855)) (lf 3162383))) (node (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (node (lf 11611185285) (lf 954857686116761644) (lf 11611185285) (lf 11611185285)) (node (lf 4362584112) (lf 16644636792) (lf 4362584112) (lf 4362584112)) (node (lf 1153045214430691488) (lf 8191327227616722354196) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 11879456905) (lf 864793387331960843) (lf 11879456905) (lf 11879456905)) (node (lf 26391299260428) (lf 9150539922645040398388) (lf 26391299260428) (lf 26391299260428)) (node (lf 8412634141899923931268) (lf 1080990361923141718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929871) (lf 972888582535184458) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805747849) (lf 15301640203) (lf 10805747849) (lf 10805747849)) (node (lf 3557187603) (lf 1080963973643943990) (lf 3557187603) (lf 3557187603)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (lf 66528440295513)) (node (node (lf 6375596055) (lf 954848888681562140) (lf 6375596055) (lf 6375596055)) (node (lf 12953526453) (lf 8412670166292385923136) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493385) (lf 134704670638160) (lf 123709622493385) (lf 123709622493385)) (lf 3293463))))))
set_option maxRecDepth 524288 in
private def p39095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c24f449d894a1e7424e485d90822172401c8971005429e0158502a14b043c01750a3840a037a850c02d0a05400e0b1811e85b7400c16d509f867a1c6a3f2c5870db90a56030829481931f94064509d80c20edc7f1509b8c1a19fa84cc5a50e8d26de4db8098a12f162406f509586ba037a849c35f01bd424607f80de8fe3223c3f8508f8e46166a846c47d0441422e42587c6a1130344057508780ba01ba842c7c7207d408e81182268a7f12c429f4fe39fc603227dac3251f69420e426885991322162840c33101bd41fe044832b00e51f7e07d80de80e7017406487df112e1f1c03980071f7141f61b680dea0f706ec83cc0530161416e02e905a9fcb03247f2815aa0b7416c284507787aa11e283ac0690666037a03bc0772002089a837c1f9011241ba839c6550b3d277623e89dca0e30edc7e3506f82160edc7fe506d81da3f5a835c033013141a67ff882ca0cf03b42ba87bca0cb15b402e84b10a15418e02e850aa0c303243ef889710be166a82fc0fb0e71417619e82eca0b7002403947e98fd2032282cc053015d415e02e815aa0a70174829453f8dda14fa82ac4510441414e06487df112e1f1c80850518cb63d02827cfff10c51ef602e87bca09b1f7c064504b80663f5a2f0c5e10e8d3ee67dc82949fcf0edc7f3504985de0ba281dc05d2075411e7ff8836a08b3ebc03b50438446204c3e5c8950f964106075903f80ba01da81ec1870cfd40ee01b806ea07301747eb501180ba404281bc47d06ad40d632d859e9fcf0cac7e3c05d1fce21f441282930026001c7e34fe780ba1f3c3ff8fe69fc73f8c14c48238192208c1134fcd803203247e687b8905f21f4417503384220f7a818c3370e35211e44a884690ab210442a480b90fa202a4dbc9b701911f863f080c89f9f104c0648fcf033d3d06064859f1e821f7a817c3370e6140b6800822080e30174071809500e240ae7ff87d685af104c16b5029841a409e19a8474a04b022c16b50238ff6204a810c5ef0cf1407e43488410fb91f6e417887d0fb53fde07d830d1fed1f0e3e18868a03b096c19c82eca0371bec36e47e78fce032280cc37d073d405e1fb83dea02b083423c5013880e127a808c03900e5403e3708782a01b129c7eec0f91fb91fb63f688990f91402e1be8418a0131ce438b500788f2081c253484f81ee213a802c37d0739400e0648fcd105520a644b882890432254410500190263ffe44a87ca9ffb017c0648fe502bd3fee06d84789ff320ac41a83528fab22643ea4fb19f620d4a7fbc051015d3f8e7f188209feb08fc2534fed80c23fb27efc1ef037e032404b89b78fbe225c3e949a580a602ca427c047015d20764d289b704d6288a3e2c047009207a23e1c0c90f8a1fa23dbc81d104a1edc3e187c710a63f7a3f1c7e301911ef606487df0fc61edc3de87c7109e3f7e7ef80729fe7032428587e31fe322544274fef904a21f44294fed84a20a527f5c4b10bce143a7f4c33b05d93f9e037800502b120d644c88349fc33f8406447fb912a1fea7f2c7fb1fc722543f14fe18fca3d840ac48398f8620e27efc0090a153f760eb84728fef225c3fb4fdb80be00dc7ecc0eb1faf01bc7d7c0c91f5e1f1a404c88f10113f0e7e1881c9fab07dc0ac4fd3912e2072402c89910093f4618c825505d9212e44b884a9f9f20147e6c8990fc13f2e24884749f93203c11148239f5e203a3fec7fd111e208a7e3c15900de3f163fb8fc3912e1f1a7e0c8111f7f22643f64fbd8f8620927ddc6850de13ee641280c90f861f9a7dbc33b05d13ed612882929f670d447d8c0c910663ebe44b87de88e7013c057447188e603642384fad86e21ce27d5c76309ce18f42e74fa9899215a27d0c7651f413e9e1a2847e9f4b17d43c24fa38b4a17027d0c38507553e7e3af87a70f211e3e3af87a70f1d3e763af83fb0f293e6e7ad802e9f3310fc0a08f949f2f03743294f958ebe0e1c20283aa9f2708d40a181e49f2317d45434f8d88763e327c7c21d09013e362008f889f1702142994f898ec60e1c0a483aa9f0f04747c2c11b0eb93e0e3af878e9f0308fc33f4375886210cc1c982e686c30dd41b080de9eff1904051823d03cd3df622287a49ef70cec1724f7986720b9a7bbc63d09e61582355c7610d553dd62d285be9ee7007401584fc9ee310c421a82551edf0cec1734f6d84aa0c1c1724c9f8eca0ff422083a89937326c64f86df0dca32a264fccb10dc2329a64dcca1193e1b8c64d47978f521e5a7b5c353103a225c4194f69887a10d241ec89710793d9e22187a48a3301ac28c4f6580120014000856f0bbe14240ad8f6390a23d8644787fc9ebf10ec1c383a89ebb035c0174f5b84ae09643ae4f5980d6160428c4f578e621ce419b8f558b16037a7a9c7ab0f2d3d463ba87949e9f15b42ce4f4d805612e425d8153074a1d7243ac89710e93d2e31c85689e93032c06982488c17182c3cb4f478ebe1e5a7a2c0d904913d0e08083769e83225c42f4277826a09dc0174f3f866e1c6279ec765050a1ac279dc74d0c82112c3d24f398c821e9279bc33d05d13cd612d82e49e6718e43d24f318d9e3c82797cf2f198e17cc6784f2f8bea17dc65d4f2d8eda1e12795c5af0b6200ba794c7851e4f1cfc1ce4f258c0e2b82791c38108a2105a790c25b06720aaa78fcb4f0bea2d4278ec34d05f1) (ReplayFast.packedGroup 6 0x1eac3d251e18c6e1e928efc6370b9d477608781b8a3b71d5c35551d98b5a3eaa8ebc33b08ed47562d685cea3a7162c38c51d1897a146a8e7c7a70f49141613582fc89f713ec0108504a39b014c2ad91cb896e13f28e4cf83238f1d4435651c58eb21aba8e1c6310b5a17428e0c5ad0ba946fe043808b22ed46f631980ad036207a28ddc285075946e63d783710e6546de2fb8784a36b13b42eb51b3820219d41048f56a3631eb43d251af8f5a19fa8d6c7570d5a1aac02c84b909f946ae22087a4a3530e141d651a789e61aba8d2c6430c4d468e2f78674a34317cc2e0519f8c6a466a8cec4c90b9d466e0d88626a3330de41cf51978d2200ba8cac79d0e61464e0428534a3231ebc1b884a6a31f170439e8784a31b1cec350518b829a17528c4c6910d1e00ba8c3c5ad0c4941f61ad907ca30b17cc7965021842e40828c1c43d0f4946063b58784847b08f411780dea2ff180c33a517d8bde1e128bdc14f075d45e60a185d0a2ef0d3417d5175825207228b9c5f30f0945c62278480a2df061c0f2516d86fa10728b5c25505cd45a61fe83b0a2cf1d9c3c251658b2615528b1c21709454586044808722bf08740e3515d8d0a1bda80ac33b085640528adc06110a63fc47de87e3001e0a528acc0f901bd455e3d18560a2ab18cc3155153896a148c28c51518faa21328a7c4b12295225e02f85e7112e3d8c0af482581da421a22ec7e7104a11728a6c63b03d5452e2859149a116421a8a3c047016145161058115037119f630686778cfa1e6c33b514382360e1c0dc51419ea61e5c1244f5b8eba3d6c017868f051944fe23e81f300dd44f61fb8168a27707f41db8158a273043c10181cd037144de0dc811d0c493fe6178824f1ff144d63e39086a26700ac08881130a4244c636286cb0eb944be19a8376a25b130425f875c9f9f022c1938fcea25711241d442db81160c9c20982daa25318e42b051278d7201d4892cfc30529448e85784fc892f126c24b87a4a243093481d8fc30525447e3a88790a23b0e141d4511b8ae2222a88cc0670422037a88bc0330aa2421c88ad02b012d441e23a8477087e441a851c0672145444e34186a4a223038c86f510f86521f8a886c5731115442e31e87a4a213104c0fc819ea20f0e3421a446588ca037a882c2151ea9440e32e8598a20312ac28450ff821a05a287ec6b30a3543ee0158518a1f3088c04b90f78faa204287ad0af0a01433e2c590cea1e7161c2904f5586863d52878c5870a3d43be3f787d6a1db40fc8278598a1d7197482150e9896a439e2c385188b5316a43a350e58d521d72871c551012d43861d9846ea1bf00cc84350dd8cba088a3dfc15b1ec21efa86dc37d082d436606780cd08e90c3e18787a4a1af12d427e50d5805a13fa20cc38108313dae18f86b70e423dac14a50d38bce057a7e4c88b1f9143462de812ea19f0d0c38c43e585de0f92866c4b50a41432e17780b2a1931acc29050c79eb60a32862c6b9218712ac28550c18686425a7fcc31d1ff20b6285fc82110c542f642f8598a1773ed43fe8fd4a173103c23d846ea16f42cc3eb50b59ffe40fa859cfff210d42c625a8500a0d341a484350af897612e43ae506f83f6222a835d0871f8a3f52833c34308ed418e1bd839ca0af1e9c7a3482d84da206c41643e5837602ba1eec3dd0eaa0f927f7cfef0a1501de02e8076936f021c4db4fb980c23ee27f1c0611fc53f7e0728fde9e9b015c7a6504d811a419a3dbc0630f6d3f6e0f88fda84ef051413b42d781160b5a81bc0ef0b3140d62b890349fd70c8481b453f811a14fa44cc32b20dd225e2bb8fea80e3021c038489583e2415a449c56f20c52246043906a8c171d7c305407580ba01d20cfc089033d0a4e03082928133021c04c409d810e027216cc08b05b1068604481a0834b02240d2450b80c6142a04ac087012914f6046853c8a13018c284450f80c6143a286c0630a19068e04481a2852f018414b429b80c20a6a14cc0610531057e02f815e82b7017c0ad415d80be05720acc05f02b114ee046853a812f021c04b409b810e026a447c5930aa51eee44a87ba910b2254442486f912a21ba40dc89510351fbe44a87ee9117225c82647b5912e1ed2444c8971115215e44b88569083210444948879082222243fc84110fd21ce420887290d3210443448499082212243ec87d112121ee43e888690e3223c43d4845911e21c240ac88f10291ee644c87b89033226442247c19132206200cc7c100311efe3df80188f771eec00c47b98f7200623dac7b5003101be075805d00dd3ed60308fb49fab042c02f8fd49f2718fc7c950ab83de42aa7cac43b1f293e2621d8f888f2f1d7c3cb4f518ebe3d427a9c75f1ea51ab63b086ac875b1d941d643af8eca0eba798c0691e610aae03482aa8ba31d8c2e8451b80d6146a0b4c06702d11ac63b086b08d5f1d8435745d78ec6175a2e9c7630ba5173e3b185ce8bab1d8c2ea43ab8eca0eaa1d8c76507610ea63b283a88f231d7c3c847958ebe1e523c9c75f0f251476035851c8a3f01ac28f50ad8eea1e3a7afc7651ebd3d6625e8f589e4301a4790406fa05a01ba855c089021206f40cf40778cba01da0f1c7ad0e7107860f187a303c120d619080f108fa0d42415c835105514860358520a15319b441fc2090ca5209643e883e9017202c41244a58f36)) (q (ReplayFast.packedGroup 6 0xe341ef53a7881a3d1a9d2c40d0f214e8e3ba9294a74310ec21741318b7a04c29cfd14b052d4e763ac86d8a73703b43db53998eb60f8a9cbcfc5210d4e561c3843b08614e4e87f819aa7230bc441a50cb8b0a0cf438a47b7a2961eda1aac8630e460c8c3f1859f0b36086c2a490cb06a94b8612892e0a71f01540a9538d899e48da2f6c5f30b4a17b29c5c6370ba14e260808676994b47c4351868519494e1e07d830d06ed4e1663986fd18f14e0e21a83011ee148ee56d8c3d025227a2654ccdb099e32a2638c6df0dca31c2631cc692476318a038c03300e13d5603280f71ea94e0632e859ea28f03dc8a3537f8b5a189a9bec75d215e4dee34a802ea6f317dc3c053778f5e1cda9bac4ad0a9614ea7bcc25b1ef10116022869f09ad4dce3d38405880a1e429b8c63b089646c29b7d36f17fa17cc608536f8be217d4601471384a60aaa388c71101ba1c4a7a0c7251e814db61829058a6d71da43c1495192a224dc2fa893292a317dc2f98950a6d30dec3a352f58d7e4bd29b3c63d0ba94d960e780b0a1f300ec87c5363903e0a527b6c41f1ed94d861d99206a6bf07fc9aec5e702b54d6e8e184fca6b307fc0ac5357869a12120ecc1d90f494d562db84fca6a707f47f3535183e201ba9a7c6330acd42ce8598812a697070c9a5534d811609443dc534b81ca025a87cc1c321f14d260328067032543be01d80e521dd4d1e31e84f3268b476c2ea534385ee02629a0c18d03d51f0e3e1859ca67f0b4c791533d900221fc326533b843a199299cc2511f714cde13583a29fdb0c947f6533180d24cc299ac73f073d4cce34686aca66301941624f398eca3ce27efc0891fbd1b6e3d792d08daf1b6c3a886d6a65f0044287532d806a421a877c1c321dd4cae0568568a65309349815327887e11d2992c4b10a7549560fb9254a64709ac35350ef812e43bc097521da43a421a8a5c017000e452a990c37b25394c7e01c908709ae20643e4531d8f8e212c2845151a2a2025a1fac77707ea4a4298dd03b0f8e0a44445531980d601942995317a08e0d4a98ac81909a93c262069311262a019c03580691e0a3be47438ecf0bbe1e543ba89550d723c2298ac0d701a6194a989c29b0ffa057a988c611125d4c3e06a80d300d2019c1ee877707c64a441c68474a3f7112c8fd530d88761e9279cc4491e714c2e31a87a4a38b47141d4530980d2019c1c283e2a60f01ac03493058d1a1b6282dc7cd10a2416a981c31f1f711ede3db8294a6031d5c3ad8260a5ff0bb417392fd871a4bee21e8430a5f328342fa8a18a5ef093497ac32d05294bce2cc92f1a166218a977c56d0a964bb629d84d5108e216a83bc33f20ed4bae06880cf0e354ba621f8f38a5cf017c0ff87e6a5cb13143ae52e3819612dc02b802ea5c30c9414d52df84b60b9a96ec11902d14b6e2c284c50a8d4b6611e92c4a5af0fcc25051fd887247f296ac5370de14b4e04981caa5a310e43d252cf8ed21e027b3c7b11ecd4b363bb83f90f254b2e3028faaa5931a1435052c78e7a1702962c63b0cf548261f69208a5871a8c39d8782a583081c91045bb8e8216ec35252bf83ce079402780b2a57b1a3435551cb8d5a1aac02c91caa5771bf434586f0a573137c278802ea56f10040428196a14f007485352b58c06470a959c053016d4ac62d18746a55f3afc76486ed1da54ab63ba9290a55700cc4db52a982420e82953c27d07614a963d586090f254a8e2768530a24b449484352a1810a0b2a94fc60f08114a763b8868b0e8d4a6e1a282f8a53311041d452978eea1e4294ac40725214a4e2c9865ea5231eac3c8528f8c1e1e4a946c245094d4a2e0428198a51309142505287899e1a82942c4cf0b7d4a0e3208566a5030a14356527f8bfe173a93ec76d0f0549ee1bd839ea4f315e493bc70910fa1f9a93ac6850d4549ce2fb918ea4e304841cf526f8066453e2ba914ea4db0aec25351ab8eca46aa815c033210e40ac448526b8472079a934c5f71e5947be22191eea4cf4044932cfc502b1498e39d87410bd149861698416a4bf1e6492ec25d04be1d7292dc75d04be10d292cc061049a1ed292bc6bf0a1949560858fe4a4a702342bb888aa4a30cac10087e2a49f05141d8524d8cae1932925c0fb060a02ca924c20d085606e2923c101248b081c06f52438202490610480dea47f0cc4180825505c948f63728c6ea4771b8c3708c66a4731b9435352378d0a1a9291ac54d0a9638fa919c34d08fd45268a48508a46303e4722522f8ade45242864ff98dda3fe2916c0330a9a025a418c841106148ae36782aaa45307dc085819ea44f0cd42375225a09e166a911d02b0129434602190d0a4430cec06f47ed8b7a1fb4843521f820e042c71747ed8fda04ba90ec7b90f913f9602f8fe4a43701640175219849e0bd481252178d2648563bc875ca42703440678716a423029418a482b863a0d444159024a41f0c7412782f105b148362be86b50a15482e105811502d147462c091d0a4130e1422483aaa40f0834215833b08dd48162158f7aa407024c2ac520188ea10a488351ff81f602ca8fec461071a10ba8fdc641015a07aa8fcc60f0f2d47de12286370cfd47d62d285f10b8147ce3418746a3e31a0c35151ef86c6129a8f6c403075510262048f52a3d710148f4c1410755479e13e83a8a3cb05241ff83aaa3c7) (q (ReplayFast.packedGroup 6 0x4ff63ce93fb8a02006c02c8d81126d4f860948989843a07124abc6f715bd1be63cc842d0c461d7434082e1036e18cc2b485410a860b3429b84e909d61a5c017806500d201ac9fc86d70a661bec2f786f9131246044ab491780d601a43d793e09227244c8ae8916a7f31e9c9f0d3eb0dad40266718e77a2ba335204ec8ab166e35dc04e4def867a1cca6d8c085032536be8b69273175535ee92e82ed0d2e03543ae811b005d35de00f801d05da03640dc4b37819e033417680290371027645a86330ad222ac04e876109d21e942218307166e35dc0ce82cd27e935de59b89b71b2206741668d771af5364608781529af7184c6298e7702524fba629c5f70be2314a6bbd1c7099206741668f830bde35d69f78d698252171259bcb01166e4f942648f7515ad2cde8e393a4813b150445a86330ad222ac0ce8543059a152404e8443060635a49fa8541033a150c4db8d690c460b3439c93ef0f4213240ce82cd02522cdc6bb810f1ae935de09484c9033a0b340a98d759aea17bc2e24d759cee35be2fb85f122da2f4259bd3eb0a0206741668d6f0eee18446ba810f166d35d60ce861102a62cde0948e770be245b493d8b369adf497417680d5067200bc08d875d0d2e1b5c2918f829ad30b3429b8ac4936f080c124409d8992067416687a5136e02749fa4afb86ce1ce204ec50127da45141778afb06620bb4012802904b6037c0a982031ad635dc01d8129024a01c404e87d70ff635bc6ba8dae95f74fb4280914505de0c6439c825527d60bb406a80d906360ce401791dd020a2bec09581291ad201c404e87d70ff635bc6ba8daf202609226bac5230a5235646b0935f1a9135be6e38def227636626b4cd751af235ec6b98d69201235ba57dcd8d1b16361c6b38d8f1b0a35fc2b880e904021c8c02f9060936f1e9417789b706620c649f0826315ee48dc57d49b7a7da451417680250052096c06f815303da080c6bb8d6b007626dc0e189bc936f36b46d88dab1b223694074857100be0cac4db53e1a7da1e943a7914506320954176833927c122ae45a86330a82150c16682ef087a06dc216842b05c21e944558937005e4aae2b480591b030d9418c4d779b1a362c32d8d809ad735e46bd865b1ad522ae3a485370036019c034815307ce01ac034806700ca016c2a48ac11aee4aac4558129129922ae034806700ca01c44558d551a9e0edc6a452ab9b1a362c6c38d831a8e15c4074820106564aaa6bbcd751a8a359c6bb8d791af635a46b7820101de15ec08385e706563f92560c76111b922d60ce86330a82150c166808f0ab602ac0528ac1116a24dc58c93f922ea274a9fcd16d1789274e8b689d29cfb2c3c8ae8b12926f0b7c0da80de916b236445a9175126d2b061848ac11cfa1ac40ce82cd0a6e4fde73f93f5a2da2f2a6d7cdaf0cae19746d853ed86764924106802301bd39fe57b915d15f539f61668537036e0b84017893f22ba1ac449d4ac186121ac45604e779cee39f432d8e7e9583023c9f68ac0a7e717049f8c745073d4fbe8b689da93af45b44eb53ed833a0b3429b93ed22ea45b44eb915d13a94fb60ce82cd0a6e0b7c0da80df27da45d48ae88b6a7db45d445c53eb867a1c5a560c30b011e188c0ce8ac10052008c0db81150366046c91082ed06724f849f58ad322be26f29f5c7ab16664f9c9f153e98eda2afa562cb2d0dee1d0c342841d15894f9e3b6876707ce2afa9f0c7a50ebe1d249f3500980c203d410083b70ae23f82560c30b060a40249f487990e6a239c017925d05c21d9c9f187b30eee1e243ba85210a562b7c56e8ad715824f8455653e38f5642649f153e98f4a1d243a7875f2492239c017825b05c245149f3c3e721322ccc998cf2d157d36be6d7865b1c0942662fb8b32a0130c14184833d20121e6438b871b0f4e4cc4017925d0d9642649e78612a7cb17dc57148dd91b6457446e53e38f0a2cca9f0c3810b4a4a7284cc799067a4f84017925d05c21d9c38d86cb0ef214ac5918aad15822b7c56b83810d0a42629f0c06500d614b446852f381de4bca9efc21302d13f3e0fc8fcea1d703bc87542db83f20b6a03bc0ef00ed04c60218130a7bb03bc9c053db8dc24daa87cc0e521f1416e077905aa5df12b4977525180c249429a1c0eb044549362b8924ca45f03bc917489783fe225a899c589226517b63b585ec807b00f49a1534d80c24d329e3c1fb0349495e2be9256a47b1b8491e50e381d2438a923c335248d46f621f91bca22f03a488b42d7864e0b5a81ac0f320693fae0788fea8a7f15d429f527f8c6e49fa9d5c635278d4dd631893aaa6db15b49ba51e9889247a29a5c0fb26d94cae01d934aa54b1904995440b88164a9283bc21120ed479622091e4a3d711248f553d98dbe47c2915c34124554f5e10a90669123038c448460b8f52182a9d0c38727413db619d8f6ca41305049044f3586723cd29dfc0b100a64efa9ead3bd279a02ca9e9c05105194f462a385ad096e17528cdc547005a130c8cd82eaa79f021429753cd803e00849e5c2e701ba151a9e4c6bf0f6d4f1e0d88628a78b06c49e1c6270eb610d29e0c089011645b29dfc04f23814ef606780d105ce00b42a353bb8b160cf406f53b985ce0cc416253b78d161bda9dac58722a54ece1228678a763133c2ab53af8bfe19d29d6c23f25894eae0d8937ea753) (ReplayFast.packedGroup 6 0x5ac2d187530eae1d6c79d92fb089e081c24a830b00d201ac11c818107c6419c36e88dd11aa24fc47793211279237646e93e306320d14241890f23ea243246ec8d923ea235a185c02f248e015418c4303804a095483e8318813b18cc04e86270e9a1d4c3ab85b506da0c0c1858ce30a824fac80e8543059a14dc73b88dd27c2095435784e90a321b7467386f50dfa3372185c543059a14dc671898b0f5a1e9c18588dd28124f82185d15d0616334c66088ab8ed63e92185d15d196d0c0e04e836d203a18cc31385b50eae1d4c3a685a30a82150c29b830b11560c0c9f5940b059a1b548ae8d331a561bf437a43038c66150c6b788dd27c20954357855b122e0c0a6b7c2cd0a6e262c8ae87a70f5a35bc69a9403145535be5068cfb27fe33aa455d01d0a82150c166853711564fac56088dd27c235bc12a86ae9adf13a428c86dd1ade2b82a06c76b161922ae2a1898b059a14dc56088dd1156502612a86af0ab6245a4c5c63306071e9418187388617027431986270b462cb418594090f52262aa04d4091659502e46e8ac327c14aae1b1831886172cb431994090e9a1e9418586750ad2132495554099a0e348451c93ef825247d29f0c2ed01aa00ba6c0c12924e52b0e12a86ac86db18cc31385b50eb61d5c3a9874d0b46150c1668537087a0b8497d87a527de0db43d493e10a8614dc4c58ac3005e23746c09405280f17cc8c05405a2ba34d2a01c1292341262e4c581291471262e68391a11a810db617082df0a820b341b693eb0a8614dc4c593e199c639dc46e894d005d262e31985410a8614dc4c593e111ba00bc034806b0dba1bdc3458984a7c345749f08d8123ea04a45154d81a2ba33f24c5c43d131600bc0559403143a360409480df08da49ec5c45403815628e409494030b8217c4627540389d615a2a00d1f516fb49ec5be53fb9e5a271a9fcc12924f50db63d385410a8618cc21e836d0a6e4fe401780df11ba11b49fd915d19aa34d468b926917314fee9fd8ce2a7ff17dc9fec1290b814fee6a08d2124d22e829fcc537131645740358065125e2f144be53ef8c66189c17085b50eae0b342a1853711ce00bc46e8daf965a2b068ae8b2291bb13dc45ac2890d5d22ae29b802f00ca01ac46e8bc511a102761668537033a027418388ab116a4fd44ab93ee916b0b345f248ab8a6e0b34560430791560b840db8541060e1e7431985430a6e36bc45a52ab8bde17142df81290b4a28426d7c2cd15852f16274852e9587262c460894d12af04a437b8743073d22ae183879d115522d649b802f014a4aaa455c2e1036e18cc2a08543059a14dc4738937005e02942b493f9099201642758e7f06324e244ab85ef0e8216fa183c8b5115614dc166819d178a18cc3d283070c4606742a182cd0a6e2f948ae8ac3238e0b340ce8be51aee14dc92e82ed01aa00bc08d8daf0eb92f5e51d812919c92f163b08ac997ca4574561d16d17c122ae31985410a860b3429b843d0f4a2b0c17081b7087a18cc455436d819602941b6802e95871d8437cc6f9131522d60ce82cd0a6e22d4560cb2d083b1bdc3a1841d1591274e307867492cf080c06f48b58c6615042a182cd0a6e10f40db82e10f4a2b04455c937005e029433d856902024fda04ec19d059a14dc45a809d1156258c5618bd713a645b437b896717892b0e29b82cd15862c4c37b87430839258e2a1896312e24fe617081b70c6600bc92fc4f70ad1258e3ce8541059a14dc92f8963126e4f846c0ccc5143a04a46c0436d86da15a49fbc059063136066c093e384c60e8a9f0d15d1a2d497e16685371cf943968ae86f7198228644b3c7431fa1258e4b3915d12c522ae04e819d11562c64166916d17b13f46094839e97af45b45eb409d916a126404e4daf8d021bda6bdc5f11a0935d609483a29adf4aec594478b8f1617025f2d16d17c92b1614086b093af27c44eac6e513dd24ee2fb89f0922717dc6344789a2ba306237cd15d12f9126631186330a8614dc2b484991aee1be43c4819d059a4fda37cc4991aee150431985690c46150c37c878992261e2248bc9170e6a48fc35649178f3a1cbc19e8fd092271d44484c2810d591e2e3a086f68f131e743cc925f05da0354198802f0632046c87246f99aee364459b91450992188c0ce82cd0a6e1be44db891312121e246b7878b22ba245c09493e11b5d245e8b689d48f1735a44eb47898f121e2c0ca49098df22cdc4db8d770a02364480e91450f3a1e6492f8d7b05da0cc448487b327f2148c2928192922714dc0ce82cd1589242618c825511730bb445bc33d0e691be637c876727c61eac0ce84c9059a35bc6ba46f98f5e4fac6bb8501203a1e6492f8d7b05da0cc436b85250937101c16444998c6615a42a08543059a06dc170849909361be49fe449989321d9c17081b70c6615a40ce8543116e13a427b802f1172234445793e1121122e63d58c530f561e1449648b78c6615a43ce85410a864fec24c82e1085606dc3198569033a15042a182cd0a6e13ac0178917122623749f088b722ba22e248bc9170f5601a4033840707ba1dea37cc4f7123e00ba24dc53709d213ac017893f22ba24ea24cc799085a188c3ae82e1036e18cc2b4879d0a82150c37c93fd09ee1aa46c8802f0632019403380cb093226dc9a486130f1a064224cc0650f56126424d86130335)))) (q (q (ReplayFast.packedGroup 6 0x28aaa04c76b181d4fd6131808f062d4fc61b393ed84c60c429c4c5f715e62c8c4a08b0c92d3131434b493d927a2bea49fc5850e6124f604e82e112d24e24166879b26924f9c49e893f27e2310249ec537276e24f49f88c3ea7132bec04e896927122cb420e93ed14714fc695c86ab0d621314144802ea7df098c1ce53ed8f361ebc3b093e127da0c04356875727de189a9f6c76127c24fb49f7c19d184204a44c48d20a7db189c261890f921e151a9f3c68d0d5a1aac14484b71eba151a9f0c7ad0c5e460a9c4c969059a14dc37b868112114d262da81b70c4d4aae29b915c972749ec5c952118be628328c5c0850589402658e93b7163535ae2fb8a1c991f4fc42e14b7d995a17dc64a4969859a14dc8049425059a027420e843d0a6e25a45ee862f1ad617bc85691a722ba323c267878f143a17c4508478f8bde04a48c5878f0eee2df2647cc8f0be232528d3d1a7276e33dc2f88d10a34f343c2f88cf49ad70b348d3915d1ad628444a089f89ad745740948d6b195d469e69782cd145639f6094878a92d35094166809d083a14dc4b4915d1cfa429451b8cad1a0a04a4267918b8b4a170a852c5ef11763e763d6862f0ce939f68ae8a390252463c6568d6b899e17124b4d425013a107429b89690f5a18bc8d18d6b025228a46bbd181141935ae8c78fa319f525a650c82cd12d222eca1c8d14943334b467b8cb7144925a6166896912c634549f78cfa92d3502450c49638252463a4a0c5a5250924de261854691bf12f42c08546917717dc2f98cef22ba33aa20ec43d0c6a06c431393c30b6a130c17085471eba029c09f81e8813b10f4319809d278a1072456c5850e35228e1408310914317cc505489d871a11b4217489ba0fa0db413c8310883b02742a08633087a4f0c0da836b083a227444d489f86ce0c5244ec43d0c664f0c00d8d9117ba3d2403580652692184c1b3852f0ab60c5244dc09d0a8218cc21e93c3036a06dc2a1830a883b10f43d68bdb0cea460c3a78749085e1074033806901aa11dc0c683e2883b41f418383430e6d0db683e802f01560c52185d07d06220c540558271005d0c1e83e921101bd0276185809d060e14dc1b68089059a107444d849927e91076044841c913702248b688ac89330224043917486db022404388df117645d44a0430789320c1c1b6449985c210f404e8089010e150c319836d036e22843b087a5093202ac017889d113e45d444d449989320db2450c36d036e18cc2a0854305c210f404e82cd0a6e22840178937015615a402c83190202228c3d284998932258a451c0871ad625a48728e7c914322848ae88a298ef110c9554be58f022eee3b5876d17052b7e3728ae09593181c63c4ac18eee3e72494c63d09ea02ac2b4491781b611da487c5850e691be62e785d1096e42921b4c6e518ed0c0e25b945085bb18f43b182cd0a6e16b42a185410c4e067437c88ef122e112c05681af03561e944948ac927c2097c12a82dd24ba0c0c18c80df06d204048fd92a50b964e243d98775234e243c5604ac98c7a13d48c549178b5a18f431386f90a8635dc56484f30baa043c9f0891704be1aba564cadf0b5a18f431386f915912cde30485d095930674166853715912b7e2a085ad0c7a189c37c8b3727da150c5dd8d771f56451480e863d0a6e2b7c9f0811b021e17442f78b3327ce1e1256fc2cd04be09548d38ac195822b7a5ddc5ad0c7a51442ad863d059a14dc2b484f31b5d22de2d6863d0c4e1be42a08b3711de2eec01481b305da420445b4bbb8b5a18f431386f91aee3eac2a193e104aa097c8d3819d059a14dc6d78be522ba45b45db490f921e45b45dd492989ce4a92487d16d121d1be62a08543059a14dc215944f0b5a3eac37c806900ce18f449484f30b9e17542f7818707ba24b479688ea925324a48ae89248df318f437c84f328a318242e74fab8c0e3eaaa27c1b705c218f449b802f014a13d42b4544d846e47eaa25c33b2893083423a544782424062a18d431165551162f985f719d5510e1bd83a0a8831d7c3d487a4a87f0b348ae543d8f5a19d2a1dc5f319d550e62f88cfaa86f2f746a0543586ce0c62a19cab724d22c3aa18d15d164150be11580dea85b0a9436b542b846a079aa14c1a903cd509e0d6813303d1509616685371b5d508e3d68730a8431324952541f82524062a09c4c5282537be1988dee9587097c561541d8be6313aa0dc5f718b550662fb85f319dd31762fb8c5ca82f13a495e541589921aaaa09c4b70d5550462c28716a81f17cc508540ba2ba28aaa04d15d0dee28a439d91b6a8071b943c353ffa66a1e0a9f1c19d13114e4e93489aca64308740e551e38d061b7c35051cf88da0f828dec7750da546861b38736a0cf17d461c4f3b86ce1cd26b7c21d0cc1330607a9060996f1694a014bdd8ebe473a5edc7ad0cf50dae3d7836b0e710276185809c931716948d0491784aa0a249f0490fa2ba1bd45ee86fd17b523762fb85c48617150c2a08633015a0c2c46e844b03d2079c31385b5121e0c6412a805527c1243e47781010456420246ec30b0a82150c0d781ab11b924369c9819891bb02b422588dd063223bc1b2908091df009406a82ec91bb095446e436985da037c12a83690631237613f93e091ab1d7c8f1430b815a112c31985410a8606c417091bd03ce189c0908113042e) (q (ReplayFast.packedGroup 6 0x1e9c9e18a9127c6298a46ec1290a6e49ec46e879b0f46186c21a838d126e4cdc5cc48dd8a6e237429b89d30252288c04985570396133c10b867b14f3360468b4a23a66e328a4e9c79d0f5a4f0c0ce9175012604a46c083a304d6324a4abcd811931237609488dc926f107452a48dd953629e4267841d0f5a23745494091813a0244a0985470b0a237c52688bb926e4d2445d49378f361cc245dc7610a6e2bcc47380930aae1324572852f0d561ac402587570eb21d447ad40918a6e02443cd889f964610767dd86fb0e610246048809d0a6e107421c8bdd16422bc45668a4a883b14dc20e8fbb0df62bcc26785570126292c416c7a70e6110765678b2115da291c5ee8093113e06748ca86270b0a24da048c09d081e14dc20e8b2315e6133c7dd83290aae4e340498091049e20b490c489fa2be071c587821717b51bd60ce915e883b10748ae86f515da291c58786fb01261eb4a2f82fa8c332c749e693d51ef2466c21f81b103ce037406d85451eba189c0f4837504ba1d4c0b58181046e18623c7c6270e9a1e9230cc3e308ed117604e8b1d113e117430c8ce3059a14dc3c787af11764574501478f859a14dc8ae93d514062ffc31a919b087e06c40f380dd042e120422783748c33117404e8b1d113e0b344ab878f1ef20b3446f85370c31255e29b809d059a2c7444f845d1cfd1e3e53f8c852796333a30cd15d276e1bd466686fb0dad117630c87af1176117404e8b1d113e3de416688df0f1e26e44d38a2504d60be446ac3450e7122ee31a81b125a21d34313478f859a14dc3c7863528151e3e968874d0e921d2c31381b122ba4edc37a901b1445117630c809d163a227c9e693d5059a06ec0a9845d1176255c09484390f5e14dc4e98e7d11aa186c6c68b63099e1e3c2e24b6394ea2e245b14957859a14dc4ab4b8984d6510a5bec58501bd22ee29b8aef11be14dc37a86f722ba1bec3409009237a2c8222ec7af1ef20b3446f8537117636bc09493d51ef2237c29b8e7d08ba18bc30d8b7d099e49ec6c688dd1711363621c838d08c210c25bec77d16fa463a6c4c7792751117623d840f25a21d346c48d831b1a359c31380630af6021c0ce842b038a361c93d81f501ca0cac22e4e7d952e32740498e491ace4b440e585550c5e196c6884daf82520b346d74def84d64e326d7c7af22ba1bdc3a085c10bde17dca1d862f276522ee57786f522ba1bec36b90088c33027458e889f27aa3de416688df0a6e37bc30c88bb1b5e28dc6568d2d0c6a10fc0d881e9099e189c09085a30b8536be8ae86f70dea28a4340868b0df618d40d88e7d1a5122ee30c809d163a227c9ea8f79059a408445d8daea1cb04848c74daf9b5e50e2810c8df0a6e40844dc88bb8c6a10fc0d881e90c4e22ec852c1210b461702810c6f50dee457437d8681136a402431a81b11cfb1b743a986268c3302746f78b1d113e0b3429b90a50c32307c8ae8c168c3302748528def163a4f340dd8153113e0b3446f8537284a18644e94def8f4e1e2c2a3802d152b37bc17349d3954632b49e58d2c8f171e9c49f461983760b3429b86190f1618bc872478b82523de416685370f161e9c5ee842513a639f23c5d15d1a2a4b4c3d690210f15186629b82cd22ba04a410e91a70f3e186496993bd276e1e2c2f790ad0396024c54a53bda2ba49ec5af86f7071a1ddc340875ca5a72a649698ca0a34f087432a8537059a457409481bb27aa4ef47bc8e7d084a26dc5ee8e311532024c6504e7d8a6e457446f86270ea61d5c2618e7d234e151c2c286dca84b50c4577915d0dea1bdc80486fb0d0246f29e5c26b05fb024c17e50a5813a2c7444f94250252463c6d7c2cd0a6e429245dc5ef0a6e50f445d4b1d805200ac9e54aef94922c745778acd899e24f60498556913f4f34a09854715863d7220ecd811b5d027621e809d083a24f45668bdd0c3610cc21a838d113e0d6e1ad836b08ed227e06680db0a8e0084058889ea8a70dec9f74acd813a10745668a09159a24f41b58b01180a10f4a29945ca8bf0d1439953ed887a0874595848506f20d149f6839ca8bb10f4a2e8379073a098c1888345090a0874665545d9656332aa2dc367062151661a28310a83350648c754578bee51463b48784a6df1b849674acda8a2027420e8acd26dd515615286d8a6df2c4c5104acd959a2c4e3d68afa959b2c4ca28836b159a3044094918f26de301a589c43d127a2c4ca29c62f27c21d3c217844f28a5468e8d1918ea8a71eb4a2982170cf52c4e21e893d06d62c4aa28c43d127a0dac32a8b1391462c4a1adc0cf01ba0d6c2a38315004202c26bdc2630d61228e1b388a29657087421e8f69085e0674227915f0906023c1a28314962724f404e841d0a6e2cac6bd8d11143a325458984cf27eb04a46474d7b887a35ec68a93f5192d35ee6bd89b3114250e26bdc43d1af604a41d1839f04c60de418b8f69011e4e260ce91749af72c3c9fa8aea9657027420e938928a234b45958cad146e04a42678d7b0b8951462fb9451287226e2a28cd8116594e2649e809d083a10f429b938928a228a49fa89faa8a310f4a288c1727ea2fdaa28c43d043a51540948989039606740478433062a113ca28545596422bc49fac4cf0aae4fd491b54538e7251461a28482a71317dc04e841d27123604a1cc7850e7a1e1c79485bf0d3e) (ReplayFast.packedGroup 6 0xd861b98738813b17dc5884091812202741b0841d15de22745044aef86c2338c29b8361083a28240e582cd1ced120e37d8734883b0244319841d06c202749a48483188d2b3e2428acf05fd29e635886ad09ee465a20ec36114f21eb429b8ce3083a335253cc3610a6e29e2567c1c307452b361b8849e952f1ebc7d64a7999c633546658fbb0df646e439a8c05068a295e10e8484944b40bc39c49e7a0621ce22aacd7b20c50d8604e809106c222743199349090615544f949a38bee279a44ec43f0c6615040d881cb0c4e1d5c3ad8f7108621abc19d855b05ce079c05180252581120e31984e909061aac358843f03621d647b84555812218cc4d18bdb0f5a19d410b85ef0aaa22724dcc38d136b1de41f149b384c61ab24d1c0910c660d843b086db113a04a44d18c1323ea303a4d1c89d013a0244319934906c206ec24185370252268c6908a9324f62e3c1c68ace9347268c4d3c5f118a9268e10e8555825207142aa85c091bb17cc624489d813a0244319934906c206ec572848389d215a4355884f0eb22f1403584828fbf1de4a2a44838ec213a42b486ab0d621d5c3a880511eb50d862418361012218cc04e87df113a237421f943691bb26e44d38a3704d61e9c4d184c90e7215a41a2808f05fd22766968a25087e2f723efc48306c20244319809d0a6e22744d98537137a26ac135841d0c66150429b879d0f4e22f48ae8fbb059a1bec5669063246e06d44e784c9071a10bc23587350fbe15a244eca2b087e2f7469a448386c202443198541013a120c44e88dd0f5a19d43c785ef2871237631988dd087e06c40e586270eb610c419d82e7004a028c96081e50242506246eca1d0bee50e244ec48306c20244319809d0a6e22743d686750bde1e3c20e8d76913b150429b889d11ba26cea1f81ca91bb50e42f985f7141522763198a2b0362072c313875b288a10fc218833b05ce009405192c121ca0792241cb2d06c2024431985410a6e120c591889d0f5a19d42f788dd0f1f10fc0d8878e91bb3cb44d6489d8d0a1bdc16681cb272626ca241c483113a10fc4de489d8d0a0e3437b8fbb059a1bec0e5889d085e229c23580df11b70dcc39a4483871a18cc4da88db087e06c40e58431067611b406f80a3814650aa1b0c091013a120c1b088dd14f204a45c98b1d24f6295a53cca790f5a2a5c5778b1d84d635d2577ca2d15452a5e3d68a2d1a5929e609489371a3e47d468249378f4e28b246ec1290c6636048c785ef0be650f46774361813a0244241812911ba0d8449b9337025249ec52e493786c204a493d8b9886c314dc1b0915d059a10740948633159a24dc0ce826b22ea48dc0478fa886c304a4319854114f22a5c57784391b1a11845ee819d036a25ec0e2836122c52bbe5168c16952f04a453c838d0a6e2a5c567c12907460e7c3a186f7059a0bd4178917508fe06742278436952f28b454c4a798f5a1e9c68a91f519f5237604e848302522374524c3a3073e1d1439f85c30d3e1e0a46ec09d0122120c46e81290c66468c53c48dd8f5a29e4094933711b9120e2418b2c913f085c24244838906227c3d687a714912a261b9909294932ccc58c85f72661120e241889f8a6e227a516c77707f21e424fec2a5202d120e3d78ad30a6e2c8c8ae82cd159a06743ce838d059a10bc22787ad149a2c6410e915f05e6120a4abc771201d1bd62dc839e88bb17cc5bc409188ba072c0488a090122338c048845d013a255ca09854719122a140498585237224fc60287ad159a1bd46654957812202744ab49f780a202da4abc537160232245428cd5012609ac7dd82ff0df622ee1a28734812311740e588df013a02444de88bb13f2269c4ab8a252826151c2c28a7f105a28b451b87690b0a20b451b893f0f5a35ac3c2495784d6133c4ab8a3713471a943a086830b7e28b42f790ac92af1a943a0940f0b7d22ee22e81cb0122237c45d94130a8e161453f882d147e24fc3d68a3328ae288245dc09d08ba072c04889bd0a6e255c4d1853713fa22ec51549a38a6e268c4d487a70839255e0e589f712ad2866135906293ef27dc45d9211287127de4fb826b266e50e44d0c5bd246d255e0e589a3287217dc20e87ad134122ee267915d0aae0bd49c641cb8c6a10fc9e2409188ba027404881cb1176504c2a38585105a255c6568aa3012645d40ce8acd0e61255e4ab893f159a32bc0ce809322e9255e49f8d810f5a2a3a45dc09d0122072c29b88bb0252237c29b89571432024c9d88557099231942958cf70bde3e8a50ccc9d195a2d8c3af838d0eee1e2c2a389d389864b924abca75152e133c2e185a5151122ee3be8129037622ec4ab80930aae133c50c4957a66e327245dc12914ea2a5c26785c50be62a220e5c8df0a6e292457794130a8e161445d409188ba027404881cb2826151c2c2882d12ae32cc5678aaa92af274c4ab8acf812645d40ce893f159b1e6c3ce93c294ff4ccc511c6d7055a1cd24abc93f0f5a255a4e9c93f0f5a23766c08a928397024422e809d039515562d1819d0c4d072e09488dd03961e8c30d91990869072e4e981290a6e29fc5118093083a45d42aa81cb033a085c313867b0b46130c2e085470cba1e2c68a4a7f82521e743d687af0f4e4f0c0ce917501262fdc4c48c9693a704a44e9879b126d274e29b841d153524de3ce87ad0f5e))) (q (ReplayFast.packedGroup 6 0x290e3bc86950eb928ce02780fb015d26f67bc842e916f1d5c3a988b6935f1a4435549a9886a3dbc21848d99e5a2e62466c143268923063b4876b1a0122de15386dc915f17bc3c0489b8f3a1cda40ec5cf0baa17bc09088b685bb0b7404886f98c621d8c36d430b824249ea16ec0910b5a18c4313819d26924dd416e86f9103a229c44d8a3f1a4e0c2c612489b9966349c5558c250dee28fa40ec0910b5a18c43138fab0a82150c37c82dd26922074496889a903b4dd46128a3f0c6213cc2d685d5103a0484313819d1312349a3c4c69104ea1ab237cc2dd01221be43c484f3257a16b431888af0b9d226e0da843d289e226a3c4c0910b5a18c427985d50242173c2f78789116f4cd43c24789812213cc2d686310baa04849ba86271f5606743c4881d15b226244d7481d97b63f747a54789812216b431893750c4e3eac2a08543036a4d2421e88b711a2226a37cc2dd0df202442d6863126ea4d2446f87892826151c2c28a7f11821e143b48a328f1302449ba89bc8df302442d686312692189c45388df05ba06743c4881d0df2504c2a3858514fe22bc8e18121039220c65fc809314c91be631885ad087a1be445785cf238613e425b81210a8e07247ae808f04f220c2457cc1d0ed245f240ec8df0c6216b4a0985470b0a29fc457881d118317bc2e791c309f204847ae83a30d2226ca418c2e1062d20763c287691a391e2604885ad0c624d2431388a705ba06745698537103a1e248af8af30126293240ec30b16311be6999827927cd0c2e4c481210baa4f4427c84b71eba0c1e34882790d590b76048937505ba16b43188627060e1be440e88311f560c2c4f847db9eb21b5a185cc250a6e18c42d68627114e15240ce840f0fb62a4413586310b5a0c2a3edcfbb22ba0ca48af89890242049c2e885d50bde132499d923701d209ac90c87db013120c640e809126ea0b742d686310c4e0c1c37c8831135209ac91b84c90b9e181c4f84831812216b431882dd060e14dc4188bf714c6024c2ab84c90b9e181c5f94831812216b431888a705ba0c1c29b88311522325c04985570992173c3038c5e906316b43188627033a3ea240ec3071a691be60ce85371496229c4dd8b2115a22c5ca18821d038a071c09082f50baa132491b46f78126457a1adc3f71ad50c2e91b835b07450c1e16e8091061620c437b809126ea16b431886271f5614dc18389e9119a45749ed85ef059a173c26484f5246e1be4131881d07260a7c34a82608def16b47d58bf50b5a18c4313819d0a6e1bdc46085ef0b9e470c2648121246e26240e2826b042e19dc53548c19e5209ac53946f78c62229c2d686310c4e067437b81210ba217bc46046f7839226241d1839f151a1d0c17a86f691831e1454d8d170e7608748af86f705e61212418c09126ea0b741858631114e20c446088cd0bde2362466cf2904d626aa460d2f91aed20c616e830b012216b431888a71062237c466860717e920c6048853710623eec37d88af11b217bc46048d991be18c42d688cd8b9e470c25b80571f1613fa460cf2904d62a4a457c21d11761212418c5ad0c62189c0ce85371062324c1b68a8c906316b43188627033a08748af8989090a04842e885ef1e520bdc54d430b81224dd44de82dd012216b43188627081e0c2c56986311062229c58c48318b5a18c4313819d131204842ea84e715c90c2e0ce871d0a6e229c3c488af22be262418581211f7645742e885d527a20ca42f784c90ad64dbc91b870910624862457cacb06da290a453c7ad22fd1e265228aeb06db024c2ab81c906b7132409085d486172bb40498a46860f3eac45742dd86b6150404886310b5a189c0da934926ea0b741b6830b087a14dc48d8789060e0e34235842e861718c43b185410a864f8421e85ad0c4e06d49a49375114e4fb4460830a914f14dc4b88b2b1a2d0db62a08543087a0db4466830a86db15042a1843d06da229c185436d8ec615049f0853706da23645878b2ba0fa120c7dd436d8a82150c21e88e706da0e4c595435b812218c43b193e10b5a189c0ce937506b6309431885ad1a4e28fc7d4c989024217444bec60718fd0d6e7d4809112fa0d6c29b843d0f11403e30385d08f132d243c4837b059a4fc41ce435b91be0244318876327c210f42d68627036a4dd429b900f1f7645749ed86fb059a0d6c21787550eb2406c3698d1ca0374fb44e88f2d0bea285a807cb99201349ec8048f2c92fb14dc21e88df12fa30647dd915d0df60b349f892750dc250b460e497d8c621d8c9f085ad0c4e06749a4937512f940260908c858bde17424bec38d087a14dc4be915d059a10bc227847f068a0c4418a8263277e0e8c068812127a125f63b1838d087a14dc4be8d1714564fb44c4915f043a0b34090808f090a32142ea83450ef24fdc9be4fa981224dd43b193e111be14dc5998ad3137a2c8c58c8fbb22ba1bec1668b2b0eaa1d641c686d3157e255c5944e7f99aa328c5424cc38f4e4e9265cccb9198539f639a86d7056a14ca65cc5f5197139de1a2889e9b5f08dc0f54c31899e30c26c4c23925891a6e34d87469ad70a946c44cef84d63ca2667c5f319e5328e1359274991317bc2994c85a2ba4edc6954bff8e921d2c3694bc5944a22b25c9c6390ce92e262fb8b1896c71d543ac86d29623179c7244aef8e8a0e8220ec6110811) (q (ReplayFast.packedGroup 6 0x11fc370821f04360d1c93c93c48397338c21f81b1086a0b3431a83b309a6475a051c1cb113a34d40e580a315554df623083f30ef226f294dc4072321028e051937d03962ccc135823720c62e9c8fe846107e60b3494d849ca12728645d340a3839622ec0518aaa91771d6c59540a3839635040d8843f086a26a401282cd0862072c849937d113a18d40d8843f166630941359405271a14dc65993ab1e3a0be405191051176350a99bc3eb1ebd424e0e58ce8a05f09ac4d0d33713423ca239dc73b0d45158e32081d30ac5349693a872905e24f12629c26b246e16f41d140a9815218aa53ac4cf18651eee2678c2a83971eec0e5889d1a2d1eee0e587bb1a4126f61c689bd275102a631a81b1087e150c0548c9c8f7718d43af8a750c6a06c40e5843f1656314c3ab875b17ba10c421a89a91ee20b347bc833b01461eec1ba902f0a824eac2c58587116e4f14472d0931a491eee0d8843f16561d6c21a82cd0c6a134e52693e087070e0c55f44cd833a07921c1cb0d0ee62cb434288e911ca10fc0d88b2b0b461d6c2d6843513522c04166824b0be216fc8ae8747099e13342698383278a1eec2bc885b0a75072e0e58b2b0ea64a529f2c39513514f362f889408ccb164c33253cb88061e5292dc40d0f293e6626486a4966f050c59b41cb8396314e31a81b1087e2cac3a9875b135210d400f8f79233a1864526865323ae03441fd80b307c605ac0f34b17a4b626a20e5d3cb0c6a06c444e843f162e1d6c2d685b31352007c28081cb149a314c32941cb887e06c458b875b135216b431a8f99014610c421a82cd004a168c9e5889d0c52150496081e50242072c9f193cd19aa17c462553e38c6a06c49f0d2ab0c514f362e08cd48397072c59653cba79618d40d8889d087e2cac3a9875b0b5a16cc4d48435003e3de4308919d0a06186452691d70ca60fec2c383e302da14b230cc635036218643144b2b8c6a06c421f8b2b233d4f2e3088ac1279502a609f80a903d14f2e21f86350ebe18445ee81b1162e1d4c3ab875b086a10c48eb8f790676036c1158a4d0e2e079c31486d50ab64efc2954b17836210fc8aa919f0a822c5a9e2c6850de54f0e0b7817503c9425e0359096a77f44b429053bd899e4b22968cdaf0c55123e31a848f25a14ece22793a0a7630a142008f5ea7270fac1d5537d870e4dbe20091e8a68b0ffc8f45335850a1aba991d2bd18e54b962c98c42a5a7014c0f452cba5721aaa962c7550f2127b62e089ed0cc1475e21a91d70861497e1a68728a47313c4357516f831a45ba4d9c9b320c5424e37e8d1c86eb11dc1ba4fab8b06151a44ec43f036218d444e923921261aac7d584f109be1d6c1c983951eba151c3155239913a10fc0d890930c6a30548e591ad0c5548667968aba8deb1bd494e5215853e1b62908c2551929469e203819aa3473cb45ba519d83ca07a407c80b2a333007c01684fca32f1e1439e85bea2ff1d843469214a2c70a1c35850e58eda1da45b650ad8c8202a492f50938eb21a444d450678ed22ca27d4cad927ca2b5244ec641113a10fc0d88a4d0ca6314c27b854122aa16d406b84e3005e1d6c7d44c538a82158244ec89d2755237646e8c5320ce3112818cc9d085d40be012826105c6037a46ecc3b11ba317a810c5190dad406e8c08f2d11e53f763b6876917393e4e31f81431f2626940f44fab93523ea656184349edf17d456b4f4b8d161bf43794daf8b06194a6bbc6d90da60a8c38b4d1f8a261b5a657c43f135207940f4801f047602ca655c431193b0e4c1ca802e992b0cc41734c93850e1aba627c12f1f82088a60ac63f087e16b49ba81b1165718ac2c18b17949a194a575c4b70a8d2b3e2fa8c548c0b18142044acb8c7e050c30385d69593050c6d74aa18ef20a9434686d4953717bc2eb49fd8ef227f2547c6d90daa29862c48518949b036410a8374943b0d3456749ed8242085c0f243698b7a1e1a0e5c9ed0c8234841b48ce3087e06c40e585410c4e1d6c21889a90676009405192c101be07942368121280127e63088f5093db18d430c81ca903b0d3452b46f984c61aba1b6c68d0d5d0da69ba86310b5a189c0ce8763012214dc40e8a61143a2934264836913da0db444786f9195927b64fc888f14690da626486310ec6139c4f683690df329d437c43699a7e2a8c6968369264529d63d592d0943b20749ba86310b5a189c0ce85371a3e28749658c5a94c329342768c78949b18c42d6881d0b9e18246a048a785ee0e8a40ec09126ea18c42d68627033a14dc5308d21103a1324526836d111e32744538a7486db32ac550836d1469293626484e7149a34bc9918aa494c302449ba86310b5a189c0ce853714c2287454784c909da31d44478cae951f18c42d6881c94c318c42d684f31039293663a86e518c9291e3b68ba0914f09ac91c42dd8ed61e0a048c0910c62229c16e46f9948e18c42d68c150df2298413583a10e861a94304919c948f262437cc1210c12470a16ec0910df20b7404886310b5a189c9ba8a391a4230840ce898902422b248e14a1d992a28741b68a8e8f1717d462744238e361cd2181c35f05810b7604885ad0c620b7421183030f16151a211c0910b5a18c4313876305ba1e9c3d284230a6e291c3ba875d0d021bc437d9194948f024416e86310a821d8c3d387a513ce4652522c2b50dad) (ReplayFast.packedGroup 6 0x1d743b388dd298953263b093330d5a1d643a886912246013416282ab06821cd2937c7af0e713c067b994c30ec20dcc4d294c904c60a1c354827505760ae4a6384fd23960e5c25a90af0ef61acc3098e651dfe3bdc7138f0101d249baa64d33311ba51f2a17c7790db13ade30983f711ba3994a178edb05ea3adaa63cfa920c62d62a62c78518fd530e3b094c1a362028aa42cc9d29092346468906311d552fea338c7ea97b01fc08154858c7e3caca42802ea9771d643a8944ea9731cbc53f54b78e62162c38d548fa91e3092a5ad23f117152ce34886aca96300bc0d68caaa00704cc8015217870a485a5f5c37907552fa65f485f317d546c621f91b09dcf3b6c77382f31cc952be9758734a95b085421854ab8ea62a3aa07c1af281d52a619882e8a94f504c2a354a586620b92871c03f21c5528e12a82eaa9430e1c1d5549f85a60be2a4ec2d322d9526e25b802e97632ed42fb8bb0a933041c0ad42d98dda0b62a4bc141032d52561a1871aa927161c28d546fa8de2aaaa48c5e724a9523e5f38451174d108e2a1856081ab3d7401780d50845523631a85b5035e5224a45cfab0c55522631a94250c4e151c0d78f5ca90f06ac3135485a87604ec21f81ad023e05dc0f24b59969a2d442fb8b58a9071de4a31875ca9033cb45ad547f8b8a33a2a3ecc7328a231faa3dc4b528d14f7e9ef8190a8f323743c254778b5a5092a3ac3e328e704643ae5471a8c60f7aa37cd4105a62f9aa36c6ad0eb20ea209cc139005d51ae53585f714cd51a61c4838b005d519e7ee8784a8c70e3ca31541d80d20354a0e546584260662a30c5ad28c1518e1c8802ea8c318d431581ab0ca6517e2c58734a8bb3c0c32d8eaca8ab0f8ca2a83dea89f0f7ca2783e2a8af06bc31554558676513e108847495870cf456182eca87f25342f8895ea87b069c099822b03c150ee31f8f2b005e04ec2e851b18c7646c2a1ccbcb200a2c02a1bcbe722da2ccaa18c0ad250550be71380711cc92fce0a083b097db2fcc5f485f717d950ae08881130eb94d0631f93410ba108d611a942ea84b18d4312541d80ce034c23a83dca83302840f3540f8b6a189aa05c8c10f055016328867c88cb118c2324a4d8bde18ec11c91ae815318642f794050c3217bc52680a8a6f70b7465f4a4d871a10fc0d8843513522934171937a815318642f780a886eb507462040a9814618ec21f81b1149a475c1ba80d501512936051843f149a08bc33b540581463e0631d87b11f01500e3c28ba58eda2e929fbd20b03c92c9637086e516494f860d8862a8f871c8c3e1521985ce0cf41988734a3371d4c8bc503d847219fa677c4b50a39296e15e81928c33186452d80a3047e10fc94d4a5b8c3233bc9f08a5a99df028c3d8823f087e40f23c7c3fd2321186630c878f014618ec3a7843f23611e3e30c838d070e296c3c78cef1e5a500c52c478fa806486230cd3f701461eb421f81b10f1e186421a919b23ad500619a8476a05f1a1481753f794b64dbc554940314b51cee39d878095532cc46778aa8a7e3123c1d453ed8ed6342a9f3c0eb210d4f863c287870ed61db43728b7e9f07133c61a4caf8c1a46ba52dccaf1f06296a054c75b036202a252dc38d070e296a7c1c0a30eaa1ea43078f82a5af2a9c1358b2e9a0b34144a08caca07b118496b4cafa7c24df49f381b101461ec411f863b087e26a421a8caf03ce007c925903d094d4f9e21f81b1086a466c8eb80a327ce1eb430cc43f014618ec0d889a9003e467421a8f79005a186411c864f0cfe151c0b881870c561d4c1f153e7887e06c421a82cd014618ec11c81e7011e2aac61291771a85466e051863b01b619448cd93aaa7c34df49f041a9887e06a452653e3810a183429a53e1a7c235023c7c0a30f5a10fc0d8878f004a26a23c7c63b087e06c43c78431086a3dfc327865124414f86051843f036210c421a82cd06764dec32893e2a7532164430537d814610fc31d9440a6f710fc05181b113523dfc01280df0a82193c9d5494b8d0a4da244ec6df0dfa3492051c0a3113a252c68b53458d161bca99bcf2d16f149e626485309297252c051889d182b22ac67e48bb8bde3cb2051c8bb182a028a0e5c69326f5028e0e580a31a41424e13586a2a05f1db49b440a38396424c81780a2a42b1a5490a502f999640bc54950a5810a0b1a849c1cb26de2c627ccc4e10ba939fe434881699470fc423089bc97430fc4566c7af15992cae22789fc94f717d42fb8a7a839730540e54aa587460e7409087431f32175252dcb3321262aaa4f6d06314b5252e60a80a2891f09cc141802e87071de415286930a261b620e5c9ed1296072c21f81b11b1a10c421a8f7107062a945d08a1916590e0e595874d0362363405185f7091e39fc65183829cff3cb452e448f8362363405186e5091e2cc45d28a191551123e7bc8371091e0b0a4f6d3450395252e0e580a3113a10fc5428ce3268a2c0473f8a190dc22dd49be8cdc89a7098c64f421f88ee0d0c19f86d6843717d465f41cb814610fc0d88f71039617dc10d821f154a4cdc6778b2c843f028c0e585f7087e06c421a82cd0c6a457429b862b2756168c32189ec843710fc0d884310c6a475c5268207233e42940f241cb887e06c421a82cd0862113c7b88c05129e2a144a58ce303962dd499b8b0104d63c74651915d0902))))) (q (q (q (ReplayFast.packedGroup 6 0x24864af88ab12e1035e06b895f124210348c08996924325c403580670bea265c78481810bba176c32c8e8081af25344af860512e2019c03280d70bea265c20581431e92066206bc95f01ae034c3298ef7124125364af812112e247d44a6492180d6019c7438f050bbe3be2302c7531242181459b8971287e459a302c6051e9224848b385ef00ce01942068198924318144a88f4912e2459c4cb85f50bde019c03288d703262484090927b12aa1de44794951a2ce265c3a985ef201e25428b3d17922ce265a77bc06b00ce3bdc2f38e84a2f301ac0348775130a24bc308840d1e0e3bdc35c8ecc8bd7098c16245ab820e16ac2f54fef8afa09347f7500f8c7e45e2302c9710c0a22ac4af49538c7e050c8074921924201ac03285ef12a214c449084ed27b6254a473c607238518164738605294e256c4a38971080e47d40338065024204a40c882371179529e98884088c0b265c302892ea943101c0cc54898ef20fac984548580d2019c3ac875107c5496601b925922690ee61c084510771503e9e28263059a0c429f0c4ed257925b64a889470be225b236dc21527ae1b6c23c52ff867a497497f5393888e0e149c94bf388922fca3c7c4410f1d4eb631a93e0966f18fc59b4f558f624eb2073c2151ea900f6073803ca63718d4a07528f887652828eac63123a920de3bb87a907f64a3a1aac83706a947de030931a9fc3017c7f051498f6247da7f7c6bf1fde4bd282dc1f12931225682d8f61112a00540029148a4ab022492a547780963e6a453c8a709095186a3491eaa87b0a0499951e7888e479aa1dc6ab0f124ae2a1bc4470f49506e02b84fca60f05a41c583aaa5030b7c2194c938c064e2a620c3372485279e4f3873094b71a3494048cd87220e3c3bc93070d1a0e0c95c8c9328c522b6a0d8c4083a3036406d871681ab03540d3c449050a1004a3640d581aa19040e888ad125e069a456c7ad144a1cc495e88ad0ac1069e06a864103a22b0c3c484e3005e1eb439c8373144a1cc411c813317b63d5c2c581a702c2466c38d93330d1a0ab454741d181aa19040e884f31199074649781d10d561a3c3ac87570f120354561802f0266237452d811f02c64af4a5f4a5b826619042b486b1022a073c3098a5aa683058c1f1526f88a211fa8e6c35f0e1e1cd20e8c0d515861e24271802f24de1e742da81af22aa47342a08a2503a149be06a8ac30f12138c01781330c8216d40d79155239a07a28cdc7530eaa047a561c4f722c50746a4d943d01be08d41b994bc81ab1e243b081d108960a041b388a326661ac435683190eb21d44347805322460354011948515861cd27c2c68d1eb71de41528a8e935f03dc05948d18d1e139435545c7831607aa1cbc6b10d5a1a3c27e41d183a2078c4d7933304c60e5c95e84e50d1a1f6c3c485c7287601a4035942f11a1171e1cb89af257a13943ed81d10f12171c7ad870d294e5184a444f5b83a21cd24d7c1d10f1226bc773c79d0e7126be3b083970c7e24bc3ed8f2b135e1ac435585d50eb21d4409d8f5a935f0e5c49787db09ca50ec0e8839709ca530c3b0863f0fb626bc2f785c70b9646740f5819d03164d0416482cb00d21aa47c287670f0a50da3edc4f922c507461cb8ee7257a4ccc34684e5055a074431f919b151d074677392bd072e172c2e387db26660ae415682bb04ea098c1b989a509f213943468a8f0eaa1de4468947d03a205dc08f802ea04351241ee47db9dce4ccc15692bd072e139431f87610f4a1cbca5c90210fb6161ca3b4ee7a9860dc41af8ee724de1ac435582ad057252ea937cee7298649bc1cb54b785660f9aa46c71b2329513e1ee82ad0d5a50763ac875107c149be27c84e529520dc41fb941d28c649bc3488275053a0982937c4f909ca52340174ee7872e18fc46683970b5a0d7c3b083971dce0a1c13a826311a21394354877b24de3e167c9802f1e563e12773c35f0d5a1a44155875706e61ac44d2839709f21394773926f8f3a52dca444ee78c7e050c2e8934103d6062c16349afa95e02ca1cbc397289e530c39c8761235a26bc8b186b10d561a3c773926f0ea21d641fb941d298e04cc01754c787ee50743ce879b233a3d6c0b181a707c60f8415084749dcf098c0f18ee694b7296c0ca54b5900a1f22a27c3970d620ae4156835f06e21aac3a887592986513c1cb916306e602cc35882b905760d7c355868f04c626bc95e8ee70f5a52d40998f5d0e361cc2773d4c71dcd52d611c947d83c23ade9058190872f3adc3d683970e7150dea379436a39717cc62a4f018d9a1d72526c187030a0b221cbceb7149a0e5c77f947c872f0dcc1af8eb71ee6530c8d687611e020a1c3548275055a13f41cb8027096a1d7431d877b0dae1c3411c80df0ca22f6a780c373134a3adc3b093330d5a1d643a89123009a015c11c81e12416064c2f7947c9dcf31fc79493309d6f3c0477f8eb7295e3c0475b94c3134a472c13a94b507ee23743098ee714e5472e3b086ad0eb21d44891804d21af0fdc1654eb79e02530c1b989a529523ada77fd3330d1a0a94a17828721ad3ade75b82870d520aec15682b909fa472c25a861311ba3bfaa62c21508e93bfe7838ef71db639947138eff1d9a15d435c80e3064a1eda75bc1bb0ec21ab43ac87512246013475b4f019ee646b4a6187611e0253243548275072e) (q (ReplayFast.packedGroup 6 0x2f4e5e98b8308a2303a9d3c7a7274d49be9378bc0a0ab123c1d6419f82161f5c3e987d90ff6200c40a8fd520aa067aaafc371059532be31d8239195d44f60cd913d03254fbe9f79332aabb0a941645555810a5552aadc3ed235155662289260aaaf0a9416355558c0e13b429a55538bfe46ba93fc4ed23b649fa8dac6370bfe46d2aa8c5ff2715496e308925aaa9f1a2c37e82d30de5553613183129c3f1e743c84e13893a05cc1ee4e119c22383670f8e0d05e2384a70fc2f305ea387a9cec7552739552e719869f1c7d5526329862f0c55388e0df82229c3b0a9436c875907bd38467088e1d05ee388aaa3c79d15f555168e88566aa8709f45f948ef862e0c644779080aa8300ac2d9915529bf537c312553f887a54f41709030aa7b00bc0db8caaaa7715043278624916b13e445a5539862e03ec0585537888e09f4188437f86fe048c1cf4db3860a213a592c7251b652bc65788afe963f1e6439c4b1b964a2c6c3718b1eaa6b1d843b28adb0dc22b72578c4cf15e1540e07780ed1bb1454683a86d482bb041c0ae4297849a0a5a6d1c743073928468458ef892b32564508875f0ec61d9446e8c3915ae08e409489e4942317bc3cf87990ebe1d8c33f88dc92b325645084b039096210a508c085024217bc0cd83f703262c0c6d98a11037a482c6d14cbd8ab6140a508cb03010a358c01a80750f9a20545818db31ac604842f7819b07ee064c3b19503241628444ff8da30bee07bc9a14c8981d23be42a69150941b1d843af8765164204a4514495d83fa52624acc75f141a021458187610eca33cc64485bd0bee42644ac895d19f6049409586a70d42099c34387b90f9201d46b14c8996061d7c3b18cbd1bd60fdc93e8b68941b02142f78a0d0a692c2e0779010941b08e432a80851606358c01a80750f9a21142fc84c914192c1e0428c8894231d7c3b28b0a941b2c0c3b08b07141a4b245084b078ec21d940948b0525922c1aa99c79f0f3219d2a98c54d25e554be122929aaa5b0fdc6f54b0b96161d7c3b18cbd02522852664ca1f02523322a95cc3d0dc230fa7abc0db0f323d5aa94cc3d0dca310aa93c7610ebe1d8c6698ce50dbe336a8d3c237234d54861319004aa3b1d843b1951d0dc61b94666551d8ec21d8c676ccd119b31b8466c4b0396061d7c6864ceb86be0a841644b038bde1e7c3cc875f0ec61d94a938b0311ba2b5c094903d13c92c0e09095270bee17bc3cf87a10f3233ac0428ced0336064c1fb920b03ca426c5814ced8ec2549c2fb876519da1b94a228b05047204a45064ced99e22c2411c8129142533aea9385f70bde54a43cf879919d608e412182330cea54747ab4ceb8ec233ac4b88b030dc2548467655298bee17bc090879f235e2c0c0429503aa06066c0c983f72415549e3b18cbeaa4b1e7c3cc91b2aa47310439851b383c646cc8d755218f322894398870d0469547e3cf8799196b090c33f495580862552581c7630eca282c5818129196954763b18765126622cc09488d6aa371de41f34e899da23a241db8ef0aa330ff4566545988a23c8c23f82cd28b14c461a29310a58709ac961551785c23da286ac01f21a9545602780b6aa2718f427985ce9883162c62054ad841e52b270dc0ed01e203d470d55118cb60892a87c05d01da0c740645047a08e40eaa86c7630c621e92627c10703e2313a4d7c047135d542e02b85ceaa13162ca7b4113821e044c31355078c7e1752a82c3eb2239540e3d0879f03c93bb677686b91d8554061958298a9ff1ae4a6953c98afa4f22a7ec1f301e61fa2a7dc3f129f30a9416150f78c7a175a114c0e503864cac87b8228a9ef0d0c38b54f580660252a79c33f058942ce01990b2a9e3042c0ad54ef82160682a76c44503cd53ae92e82e4a08f411c1a848238642208aa74d1190331539e195888aa9cb12c42ba850aa9c71db43b58b4ea9c306e4a6dc01d29b5537e10781b8a9bb20e47f54e518116022472846a98d52531a415c24f05e220aaa6dc02b09fd408e0f8902302b1536642487dca9af1ea433f50dd81e64372687cd0f199a17dc69454d58b0212f429054d3a2b6142ca68c011002e3ee29b1c4b71f551c2e2bf870aa69b4d349b154cf82920ec2a66c3f107be0f8c164846706de446298bc0ed262e421aa65c237088a4a6aa64c56d0b35531e02c828ca9871c3436a511f88060a14a6183a90f3a447c35654c38eb21ab2a5ac401296952fea34802f026a0eaaa5ccf2b297152f61518478a97710ec1d753af8c6e1eb49d7473b8dca1ceaa5cc1490c0e174aa5ac2850f123cf435683ad0976015c09a802ea87f1d5c313862b098a3eaa90bc765242d21de32481a1100a21daa07c18b05954f6e118846909394dfe220937ea7371104142937e91432284500501386e21ebc80943e987d23e829bfc3e922394c46342940f0d4545e602c949aa2130c7c9cd43e5840606e20ecc1db03b10b5e88483e505ad423e07a908e9f97081c7e55167806a04240de80eb034252d484350d38a9601127a4c1ff0bba5262784c57b22013c162b785df22013be62ba84b10a113bde08481ef03413a1e32c81f526851fb601a87ec892b07dc0ad4489892a12243d24e8183fe434a4aac4ab12a316f426a49218c624dfa229c45308fd035e49080d6929b098c16340d7932e4c44033806501ae065c490840d132d) (ReplayFast.packedGroup 6 0x22492a90390bba00e472391531c7d4306445800722691c1603580df24420cfc19a8e371c6a38e40458251218203b43829302abd30cb42b58708a24303bc81c4b1184b638dc1298e33004a4484367835316223902890c25b1c6e094c719802d004a579472085e70bbe3924723858b220a44848548102abcf1b3caf2c5890a41578e1088168abc300dcae7539f8d724e7aaefc593044e577622b847eabb7177c0ac8e4703e2063471855d98202428aaebc56d095a14f2ae1c3410b121c52aa5c2b52b5638e2a39c2b71c754f7639294c8a62712b486950c18d721adc72090c11c9948be19c8e3701160ccc71c83411c9a017c18d80f50ae61c8c93b429b83fa017c1db922f0fc63ff44108013053548be006800f262533063918cc0907738b41ea8e3c86a7022c3678e4100c6392c07080d1019a033c9178e0b01fa42447228e311c7215bc392831d05e23ec41a9883b10d2570c9c08e46a45f392c0708037210e1f1c3e7922f107238e418e82f106a61c94722522f9c8a48bc2b785731c821b3c726522f820238c472280e101a203343fb884b006e1acc0458d6727ba390491788932b6600543e688152a96030c19383291c7a393436386cd28e638b42f381591c920ecc9eb865308f61954113547387aa05a408b9472aa9701747ed888b1c5a07bc0f98e2f1c7a0f5490553dd820238c472280d1006e56cc35982630f8e1f3c3e88fd310f621a4aeb8e350d9e3934725871f0dce4f74aa591531c8d575e12783250529448672295d701c203fc7058e45020238c48908e35011603440678d672bb63904aec82ab1fb60c9c71e83cf07ae4efaaedc1011c6203fc70581f10116017472280e101a2033444a85e7207639243e387d11ffe222c4349501065238f472690cf0e3a41ce8398652abb300b40688520abaf15b42b78e4329aa3902890c08b03e20c948908fdb1fce0ecc2b885731c7638f47248e4d2bab122c9eb50b9863a0bc482390b9204956f60ff81f51c5a38c40b995bd1c15574e42595a31e623c8472086b30a1941462b89050aba315cc72255cf9c760abc71955cdab3638ca848c0652121572e0f983211115540604583270fc501ee03d94712a0257260ba8e3aab1f02ec062856f0ada15c42b98e411c86392472694d51882563c71c547182fa38ea7e1cfc3053101ee722817900ce15bc2b685731c82390c72684bd29aa3d64ae487790d9e01eca38550183360f2471a8e0b076602ec2b58d6703360f341e083c51c7a39142b78e41207e4efc3e386b31fa65402ae4c56b0ade15c42b98e411c92393425e851901024412ae3ce3b079238d290dd0af2435571671d83c91c59570e0f8817b1c59570628595bf8d72392aadece3901ea00dc84387c71096562c726858b0b0a39247218ef90bce176c71681771c8d56ee07e92311c1656e601b95b2ab6f00dc8a755b58ae63932588d105162156ce07790868313062471d55b19c7256be15f8e3aab5b03d4392859eab5720cc72555a985e20d4aad3c3c91c7556969df8e40ab470f0c71d533981164ce2ad0ce37240e38baacfc6bf0afa3fc4410850b2b3b005c97a5049831e38ea7bdc0f5065a4f22382c6b71fda209c42087050dda565472147058e421adc18f87049ed71c8435b8f6d011602240078e371c5e3dac215833b20913db618f80611f724ca47d8824b04a238cc1778e371eda48147bd84271351566e15e8e3aab2b1adc06281ed1c8a20cc720806b0b0212f4acd8e3d2b2a488471b8fed104e21a484785490a8d566e10081f91c921884717559990fa219aacace45106639042c0806b068a1c8418f828f2b2a38bc0f781f71c6238b407e81750591565635b80c50c4239240ff81f51c5a38c408a9595249238dc7f6882710821c22acac0cf04694496001800f2249563e104858700d6563caca80deab2f02342b68072ab2b08242c382430ca5563e72586cf1c6a0c7c359833d1c6e022c1288fed1f72209c434958eab2715b4ac8cf591c85563e10485870ca6195472287250ada168472190718a92237a446d03f1c15214e8388e2c90671ad419187230ade20cc285885310fa1c22419c72306461ad42b78833111a1c22419c01700121c8c19180f510660d4c17786b51ffe208484382951c1638d41588e3305e23de471b48338d6a0c8c391856f10662224384558b9c720c8c07a93c91c6a562cac6c2af1c75562e71c8e4b0d6a1c8c2b780f51c6600dc843922f0f9e1f4443d88690dd222ac2cf55898ade3912ac3d58702ea38c2ac3c1ef241638baac2d2f51c81560e0bc8e3a883f107c2258f7aab03112c05081eaaa6f050c8ee407d80fa14d260ec3672a6d2f8e60e8be308a22e725f0cb99183211445f0557f8e260b2aabecc05182617dc612557b955629ee53d8a92aaf303ac1104c039aa211f46aa49df9806277c0948ad0a90f18d4a434e7b8c8215822a7d5791cf6153c72255798aa2152c721557781de4bc4a644ca9995234a29c0c56f270155d60eb9572a057038c8155573809e054a65ec0530ec21d8c65e55718a965324376886110b214f2ab7c05702a532f625b8cbca993152ca6450a18ec21d8c00f90a0aadb07dcab5c809034155a607792f10b3d559e80f859aa72b06d49ca5565802a1422ab1c2330ced2ad6119867894a72ad4529826b1709558608d81b897972dd45e584511809))) (q (ReplayFast.packedGroup 6 0x225c7164353a1960c6c0118029017e037c78082ed1c6e0c7471c871506a6573a38ac3730e293c0618d8023219600ac00e8d67193a16d438d86c78d8e3c02867d2fb1ef210da865c31b004600a405f8e35065a0c7c1928e4d1c7238dc86582e720fa1c5a865ce35064a38dc18d802905da0cb472685851c86162472084b10b1639241928e37065638f40638105081e10ac71793c7100e3fc4ae050c583fe07d4716909dab9238c283fc1f520a1210635b832d052a209c42095e8a0a73f4c3e3903a916f0e3c45b8a42a0930c9c71b50238d661b3c4498e409f8b15cc19787e29047215471f865d092a312472080630ade4e0425591010e3a1c8c28585db1c9a1acc72490cb219e38dc71e808b03e611f44114c498cba1254725872520e21682619c4951c86153c2b685989857162405f8b11866e424228dc31f031238c4078858903e201842938b110d66146c8e890f1095212d47218e491c7e494c91a8843008a392a588c31f01e2093414a881f1f7a20645888e490ae24b9c0469590962316247ac93b50a32390c71f84a921a6392a16cc32905b1226604582f11f610a6e72590e7097a390c25a8e3f095239142b2854f0ada41247228495031238c4723865d185616644318847008a38cc15d8e390e4a078c6194203ab0638b205fce45092a02fc2b88e49040657c470542039c8a02fc2b68e43113239041018e470523149c7ac4203962238d472280bf0ae2392410a8e3d042638b41db82091c62083c90f84950cba3f1481140bf9c8a07b405f8e3d0422083410a8e2d243e39241018e470bba056c400887f2499080e62490491c1502fe72284950522312470580bf040638c45888e3500c207b419580c9102a0a6c71682131c92196c1138fc588fa56c214dcb111c6a391424a80bf03da0cac84e40bf9c8a125444c8e41162238d406d808d011202fc7218e2f097a082c106820f1c5a38f4724829b0bba14642938e469893391424a8b111c6a31240448003001a38bc105820d1c5a38f49cb913a9893080c7188e45092a0a445888e3503da57c40398e4906560c7c32d903f0f9a205423f82268407391424a8291162238d40f681890406081c7058e2f20fe38f224ac0ef01e644d2148c6b31132390472282911c16062471884950a4a149c7258e3f1c8e197462488991c8253547228b111c6a01840f680d91c86153c256859910c6217c423888b21a60c9418f8e331c6e38e412a830105cd125644c8e4101b6147a148c6b3113239040f680db0522125428d91d1096a390c71f808d20a50a465888e3506560a4471e8fc52bfd125635990c51c8e1254001935ca18b226472081ed0a4638fc01c90391893023496f4899962238d444c8e2d042238f41958e45040a38c40798c491c1615bc3db86bf1c9a391444c8e2d040a38c4079820b1c5e02240f68b111c6a01841088e3d0656084c72490510e3a036c06c92509893226471690c502f6391444c8e2d040a38c41098e490cb6391c33b85db18914316722856f113238b41058e2f011207b45888e3500c2081471880f3042238f419587e31fe2084c72480db01b2414438e90c51c8e176c28692570d661c6472648999c8a15bc5888e3503da226471880f32b5e179c7248215041e38f4717921f06560edc0448fe0a18b14a472590c51c7d56be72288991c6203cc2b78b111c6a01840f695f51c7a083471780892bee56bc3f18ff10a1956be5888e35063e38e472288991c6215bc07988952b5d57de58895bf1c6957d672288991c6215bc0798b111c6a0cacadf829a913339142b78b111c6a06241018209040e382c7178e491c7a03bc2f38898ab5f56bc70552518d661c627e2cfc5207d12565888e352be2392481f87c71ffe1fdc9288e3d042208347168e2f0bba487c24a535d962238d403081ed1fae0224717820b041a4d72af9d25d05d957c65888e3503da084c10a8e2d27233f9c71e535d90a638f296fd4d51c852c46af58b11245703c407691359c6206247054b1181b238ec15b82af1c1638ccb0187cf10722c4471e91351c5a08147189391106a38dc17792dea26b38ec15b8b111c7a0c8470596030f9e20e4afa8e492bee0abc719960510061fdc89a95f11c9a38c410195f3243e0d449af82f11c823cc471b4b11ac0a1fdcafb81ed042208349ae8e2d243e390489a815b1c9a2c4491555f383da081410182072be638b4717921f1c7a11440d2535d83da084410682151c5a487c9ae8e48ac0b1f1cb0195f8abdb0c8caf65603abd65806076903eabef563471995f72bd557ce10282032be557dea398e0b006e0ecc07690870f8e1fdcaff8e3b079238b483595f6abff084410695f3abe638b2afec571207157d610a82092be957ee31b85d4abc3179c2865135abc2081c89a8e30abf351cc70555e1a8e6578404495f79c5e080cafad5f11c6157867058e3d065e57c47188203041238bc724857f2bea00dc71982ad2bc203b471c55f5841239242bf832f00be07b47eb80ed2bd757bc71c5135a8e60854724857f041a38bc04481ed01b6382c07595eb226957c6af795f0abe73f5471755f181b238e47058e3d08fa0c84075958d1c66411c17782f125be38daaf7c2b31c7557b63908356abc302240f695e1207144d6a4891351c8157ae06d80cd01a60ca419783231c6e38f471c92c104224c0e1598190a26b) (q (ReplayFast.packedGroup 6 0x1ffe4118e0b0e0a3d843e687ff1f7a0d4c44b88271c7202ec40f48238e0a200443481890a4a149c7188e451c7e391c32e8c33104638e440f8c2b2b69209e1a98827210d225e4128827800e0a4a382c4151c5a00ac05f8d67112e38f474080b9018a07fc0f881f71c9238c471781890236047470587051c6a14844139131246215e62bc8e4c904f207c71c8353005602fc6b385210d6644c414c8e4d104e1c8c43490729d031054716810502b1225e20a8e2d020a07f40ac482ba24a3f8a40fc4151c5a041440f833706660cd41988e4d1c6a38f471b8e4b0d6e4b847de87ff2275207e20a8e2d06a6041401180bf01be424407081011c1638c40f881591fc23d8400187cd210d1c1620a8e2d0056359c0ff81f71c9238bc30f811b0e09202eaf78e3487b70f6c72647058d921482368c8071042094430ac3b70525105601586d11c9a202c86984150da239341a08e35067a38dc12883530c2a56fc14a4615882a1b4472681151c5e0d0c71e833d1c6e104c30a81050e0a207a405c4150da239341a08e35067a38dc12883431c7a045471783530d66487c40582948da310543688e3906620ccc71b8e351056207c44b86b31fd9225e415881f082a1b4471c83331c6a0cc471b82512b0a105406e802b0a4120ae08a8e2f082a1b4471c83351c7a0cc471b84130c2a0414382c80503491b463828e410da238d420a80dd00560a8c29047058da238d43828e0b00ba04547178415067e38f4915861501120d4c2be87e7107220ac23e909c905748acaf68e4a8e0b045471784150da238d419f8e3d067238dc2098e3d031238c423e922b10560ac471946dba4561afc99495cc8da35744030922b0c2a0454717808906a61f9c41c86d11c7a1b6c70581891c623fac3908e4a8db7185403081151c5e02241a987e3082a037401586db2b3e390236dc5210d6601ca368d22b1ed6392a30ac41501ba033c08a8e2f06a6008c05c80c503f607bc0fc8e491c6238f48828189067e39347058e350c2a4f247204615817e15e63828e4a882b1b4471a84150c2a39342bc8e431d0238c4aec8e390db6565472546db804602fc20a80df1d0238c491886151c9a576471c87230ae6038444b8e3d0da238d408a8e2f01121b6c7b64e818c2a3934ae88e808db71b6c7208579217e390a740c1151c5e07bc36d8e410af2390c74090bf8d665352740c6d11c6a018408a8e2f01120d4c01180bf082a037c07080c91012225c71e81051fc629161d98479081e069236dc6151c9a008c05f841501be03843688e35022a38bc1a986bf0afa1b6c71881ef29a51b6e07086c183124f2470545798db6390430a8e4d0af214dc01180bf082a037c07088971c7a1b4471a81151c5e04641a981050056148435986c12a92392236dc6151c9a1b4471a86bf1489185601180bf082a037c07088971c7a1b4471a8119022e04541a9802b1ace525438b86b322621c747208a451c8644d42a386150a921b6c72283b30ade166c85f8298948b008c05f841501be03843688e35022a38bc1a9857529a607bc71881890f6e382a360c061011207ec7f180c90766202423c86bb881e4f1a2f0c3c51c7510563688e351e02291471b82510ad60454717808906a6105472085870b12392472681fb20923ee220ac6d11c6a3c045228e3704a215ac03081151c5e02241a981051d0239342c585851c92390c0fd80c90fc63ee44048ff10d761b049e38ef9082a1782740c2510ad60454717835325ea1afc413933910aa07ec9288e490962160c7214a45912e38f45228e3b078a561a522c56b0da238d403081151c5e02241a980c90fce1f8c4048fbd1fe229147268e810b02390435f959d24a315ac2854e81822a38bc04483530ad61b4471a8061019220245228e4d0fc63fc408280291c860bb420793c71c92161c72086bf0962142a522c1050052162c7248e81278d225e5228809022a38bc22781170052225c90fc1f9020a104c0d251358a8e18cc31350d3abca3902865d5891c8129165228f01022a38bc0fc86d11c6a01840448119022e0d4c6b380c91c8a15bc2b68e411c8644c4a6a50778ae23912522cf011489225e44b8e36948b39343688e35148a412635b8e4a948b045471781f9089e1b4471a811706a600a444b8e372ba24ce244bc2ed25f60b9a368d5a70232045c0148d670556225c72086c98d921b443ae48979ace046408b802905561b1c72681151c5e0d4c283889728e6382c7808a4503f639242c18e431c8a1c54ac54f01892a3912740c40f05d929166b386c728e6382c726857d0d6602243de48979ace046408b802905561b1c72688971c16552c7224897804602fc06f80e11ace046408b802905561b1c726857d0d660454717808906a61ef401180bf01be07ec0f78e491c6248c4921958a8e2b390415582ad0d66291471995b71c150f6e01595e686a7432c1a98e4d064657aa0afc89702bd0d4e865831b020a00a41a985890b1616147208e491c861c5415583b307b638b42f38e81112f3d8c77c43db8052432c18d87150556359c08a811907b60f5471e92ff20911c561a985891c82161472184b10b16392486580c7020a00ac00e80231ace1acc285884d100a1c542078c9d278e1b1c08e8e2e8e2b0d4c35985851c86162c72485891c82432c18d8105005202fc1768e37064e38f423c90770766) (ReplayFast.packedGroup 6 0x1c944178ff1241e142428586ef0bca1b0a38ace390e4a48ac2c485811c9a390c38a825304b638cc7fc8e368e2b160472185871c921624726922b00e60aac38286db2bf11c160ff820110751b6e02e808d064615ac6609039246a00c425a8f5c8da357bc2c38e390a4212d471f8039097a390cabb86c18e4a392a29fc073017e177c71683d502d1143e7e9884b25ea005c9064415a45642d21edce2d03fa214a1a9d2491c5d0afe42888551ec21f449af800500e90ade0fa925282af11f4113411d9fce38d2039c0731c8256247808157023a38d40398e41082a38b41a982b71c6207c436842b780e6390408e8e3500460afc72682b71c92310471c81891c1656fc88442bf80e6390408e8e350d7e3c040ab84151c5a0d4c1ed81f10d8238c20abcf0100e6390420a8e2d0bbe391c08e8e35056e392415f8e2f020a143c0f881571c6206243ff8e0b0c42393472186bf0962391444988511ec2576c71d450f8f7a047471a850f076614fc71e80731c8256fc08e8e35057e38bc20a8e2d00be0d4c01493391f7238dc126842b240a481c719923f05de11ec7d98e388a1f01cc720811d0a1e38d229fc0731c821054716811d1c6a0edc287c53f0a1e56fc1a9811d1fc638d229fc2b71c920afc7178705023a38d420a8e2d00be0d4c3f188210a7e393419e8fb51c6d14fe0398e4106a61afc14c411d856e392408e83391c6e0d04726808b06a60ccc71c922b082a38b402f833f1c7a07f43f4885d057e38bc0398e410c4214fc721411d856e392415f8e2f023a046c20a8e2d06a604140118029017e359c78086db0e2a3934363850f0b160aac06f83b31ffa07c40fe8e311c7a194c0db824708e91c5672287151c1601cc72095ef2b151b6e7228f01057e38bc08e811b082a38b41a981050052359c36d8e0b031238c40f887151c9a1b1c28782ab07663f8238ac0732a96390236dc0731c82105471685df1c8e391415b8e491e020afc7178353020a00a43de86db03e207f47188e3d0c42390c3ff8e4d00e639047228f010052392cad188330e2a38e23ffc58b21511ef615b8e49057e38bc382c08d10451b6e02f8fe10fd240e41d9885500120aac3598892856f3c040398e41020a105471682b703fe179c1a989611ff90ade36d8e35082a38b40ff80731c82179c1a983b32bde38e471d922b056e0abc7058e33006e421c3e887ff20722154359932e8db73c0436d450f857e38bc014808b0a1e38da36dc4151c5a07fc0398e410bce0d4c368d5bf07b5143e0db82ec87b7456ca68850e857f01cc720958907b638f436d8e390da202fc91584151c5a07dc044805f06a604143f08805148a022415f8e35082a38b40fb86db1c7248ac38286b306a63f8a1edc6db1c720afc71a84151c5a0edc1ed46db8db6393415f8e35082a38b40fb808900e639041a981051e0239142b78e3b29223f8472483b3076e575471e47058db6393420a8e2d03ee02240398e4100be0d4c71c922b0f7a1fa442a87050b0a162c7218e490962179c2844705817e1b6c72686d100461c123dec6d10db6393401180bf0ad61c1697580de87b748ac1ed807321951b4636d8e4d057e38d420a8e2d03ee0d4c0828343067a38f471b84130da2069236dcf0100e639042be82bf1c6a105471681f70112017c1a987e71f7a1c1471c86db25ea43047054705882a38b415f8e351c7601cc720857d03ee0d4c044805f0fce3ef435f82b925ee38ca15fcf01033a0afc38284151c5a07dc04480731c820d4c6158e4d1c760adc7258e0b0d6a1ef2615c089082a38b40fb835300be067415f870501923d84082802906820aac1d981588e0b01cc7208415005215f4726834105560e4428ec5b5023d0f6e20a8e2d011207dc08283531fc10afe0398e412b123c0435984151c5a07dc04480731c820d4c71d82b70f7a382a039c4151c5a017c1a98d670a3a1acc1ed80731c6a1b3c7268e4b057e38bc04481f71e021f9c43e95ef1c721b163908708857f046c08e86c880e70afc705851d0d661c141d984151c5a0edc0398e3d1c7602e40f881f71c6238bc24692071c6e3fb47e9908480e710547168705076e38f41a9851d0d660f6c36283b3017e38ec0398e39091611da039c2bf1c160f6c28e86b306a648ac89280728d8b0cd419d8e391c6e48ac99c42bf8e0a10547168e81186614741ed84151c5a062471881f11c8a12543598d671c760afc15e8e391c66392c9948f6b0112393471786cb0d8a3e1a1edc3db1c161c1420a8e2d18563a0671e83b7186751cc71a4c2b87b6382c2b58023017e30ac06f83432ba23932615c083053639142b88e4887b70f6c05d903e87b701b42b587050766105471680230f8e3f4c72285730ae2563c7268e4907b638d41db8c2b1c7a38ecaea8102985714743598705082a38b401180bf076e3fb471e92211c6d1476015851d0a41225e01c957710471884721481f885638da3ffc3531e4238dc04590388a3b10547168353020a15ac2c385811c92390c72281ff011a12547f28e45092a1054716805f0ad6161c72481ff06a61604721808d11161f1c01585dd0a3a391c29185271c7e404470547058e0a161c72484151c5a15ac0ff8e45092a04141a985811c8602347f04705805614643828f610f9a208c70587ff1c6a207c71c8827a45640fa1edc57307b5207e40f95d107b5)))) (q (q (ReplayFast.packedGroup 6 0x1c07080c11c160174008847b04061f1c3e68339102a38c40f89579111602240e44339891a38ea008c2991c72003c03d8e2d000e033c0608e0b017e0af400881f703fe07c47178e491c6248c410187c71fa60ce47208f7b1c9a4f5c1d984751f6a207a19cc00700f638b40f88e31246207fc72481f71c5e034406580c11c1601cc19c8e3f0d82225a19cc059096a00bc12582950d664332101c00701c2080a008c011000d0af603d8e2d000e03840608e0b0116022405e8e371c5e4d847e34299801e01ec716800701c2030470581011c6207c47e38e3b0766122c08e808b0112568208ec07b1c5a001c0808e3103e2004607080c11c160174822400f80f638b400380e10182382c71e81fd023a57ac00380e10182382c03d8e2d1c7a07f408e829900f638b471e81fd0182382c02e800701c2003c44587c7002238fc15e8031006e38cc129c253000e033c06580c11c1601cc15586b3005e526c25a8e43209a390215ec07b1c5a38f40fe80c11c16017400380e1001e3f5a008c0c11c1600e415e400f9c7a01ec7168003001e004471982bd0f8e3f4c30a958d1c690af600380e10182421c7054011868a030413182c5000e38f414c82bd1c6248c40458e371e421acc0608e0b0022001c070903b0f8e212c44490231c9a1b1472542bd8182382c0448e2f000601ec71681fd000e038403980bf08fa44fc81d81bb0f8e06e441e840f08bd0a6671e82991c6a0af40068003076601ec71681fd000e03840608e0b24ca421a15ec07b1c5a07f400380e10182382c02e888b0f8e391415e8b0b1c7d0af603d8e2d03fa0304705800701c2032c0398d671c760efc1e5829b1c6600dc81c429b84a6486a14cc07b1c5a38f40fe800701c203047f38e0a82bf196c326407b80e602fc0b495c702be3904adf82991c720c7c0608e0b02be390403980bf02d201ec00380e10f6d0a6603980bf02d20a642f08e3c8533057c7208073017e05a403d83b3053238d4adf800701c20304705832b020238c40f9882a853301cc05f95a702d1057ea388073017e05a403d83b3000e038406880c11c16359c0af8e39020238c40cd82b3078a0f341e08e351c7a4efc19581f30d6620aa0c7c5f50bee2fea0afc0c1000e0d14ae48102800f063c7208339000e161c8628e48800f063c72080c11c160ce40038e2d03fa38f414d80bf00d607fc72491050af1001e722829b031e390403582bd02be38d418f80c11c1601cc05f816907660f6c3e38fd31f6a0a4c14c8e37000e1acca6a90cd01be390c71f833d092a39321edc0c11c16209c15e433987b638dc14d818f1c8201ac15e815f1c6a0c7c0608e0b2456017405f83390fc60234721858101be0cf472684150d66449220ac15f1c6a41244c343db85360af40af8e35063e0304705922b00ba022c3f183398182382c20a82bc855307c4718429b9c8a41dc72482bd02be38d418f922b0182382c14d83db1c7a063c720806b0ae64414726429b80e602fc03d8168831f391415e815f1c6a0c7c0608e0b245615bcadf87b682bf057c1a08e4d057a39143918573067238dc045833f1c7a0c6c034922b0182382c03980bf053638cc12995ab1c82063c72486d10d660aa40b48e2d03fa48ba0c7c0c11c16017403982012bfa222c018885f031d0a6e045805d006e0bc412790870f8e1f3c4148839241e40942a7835108aa1bfc445415f9c8a01a415e83450182382c05f8e4b01be0a6c38a8e41106639342f2858b0b0a0aac7248e4307661c14ae285e702be3be400288550fa256ca14dc0c11c16392c15e922b00e602fc14d8e410d9e161c2c08e4d1c92390c152829f02d2146c36d429b8d66030470582bd245620cc72685850535153e18e95a88a3707fc716450f807255da15ece39057a392a24ac54f2aee12b4ad986fd0f8e215c29e42bd90160af405f86b70d72393472082bf866e425a15ec0c11c160af4033806900d638b47808e351c820afc24a88f7076e38f471d82b91c66093401b90870f8e212c7e9850f052a393406395d52bc2392224ac2bd0182382c0348e351e020ecc24a8e33057238ea15fc0c11c160af403580691c6a019c780939d057e0ecc3bc83e3057238cc24ad053052d0afe71d82bd092a01ac03486d70182382c72080671c5a5754724857b057e578224ac0c11c1601a471a80671e0238f419583da857b202c15e8e4d017e12548408e371e023fb47e987c70405125619680c11c1615ac78087b71c82161c2c08e451c92390c38f9597108207ec10082511c5e38f471b842b247e093471942bd8182382c05f83371c8a037c24a85890b0a390414dce4320ca21543e88203818222320c7c02f096a12f471f94c91c85062619187e2818356c47228c3304060c7c9158e4b031238c40f880c11c8215bca7f40c1831e062471881f1063e018472587252456030414d8e470a4e564c3f388391fd638f471d8f6b057a393428d8e32853703040c48e3103e20c7c0308e4b0e4a48ac03290511c920a6c04187bd0ae615b47268e43220a312471e94dd10cd1ef618f80611e81030618f8e4b011a03040078e43097a1604ad688631042432414a418fab360624718865d1c8e0a3c1a2818f05851bbe2c28b108d8715bc86145e5868a39342c28e430b163924258808d00c612542b5828f04a6096c7198e37063a56f444c87e70fc6) (q (ReplayFast.packedGroup 6 0x3f6e36795c29f3318f47cc4fd78c5e54ea354c4012a85096612c86a89f975474a934fc78c1a547a7e0c3351f953c262ed8f089def06f477b4fb987e64f6a7dac631230d39460438e5086ab03c41aa4fb380ca51da7cdc43f29613e1e1c894749ef7180c8a44f6d8b6652aa211c6330845290e1c78a429ed712d425f85d49ebb4cf4a4c4f419eb2159a799d57f05913cc607c90789e0303e49b24eff80aa3e6a711c0e51c453b560fb94f09d6b08c424e4eb38aee152c32d936d275240da743c2f329e93a0602984b70ab613fa730c48709261e9219ec33d22d5397e3a9939894ff080493b414d8e1a145453f413b829a04ec0e54e4d89d215825c9c7ad1725392e8a0890c9c9317cc7ba4421884240a2723c535219a14ca722c44b17b9390e2d689529c8318449d34e3f8b0e3e2a71ec14709de174a300c6010ba138ee96e90ff0ba138e617084349c6f13742e74e358c06403a719c58b0e2d133609084cc9c633d642b04e2f8c1e10343cb4e2d8ec21e92705ceff2579368e1a082c889471d8c2514d6792c23c842174c719a7a350c37e8d4098c7021c02e80e3209531261f694bf028a3e82619cc0502522782615c09305fd2fee18c8313087a41725bec4e90d552c463d891aa959f548c39c4a758c7a173a522c37d0741258619f82aa9283083423b479387521d543c948f78d064a1a396c5930e5922660a0819a912f090441e48958ade166a446c03f09aa536404b48899b461a8a420c2530da920ee63f8833959e3182413c8410f3220ec882863510660d0c10a8827088a08541a181b108f20fc441e485d8dca31fa429ca751885210631a8833088a162c14987b10f4920f61b784a690770d0c10a8635104e20cc0358069042a0d0c2c581b108f20fcca42942f292920ce1a182150c6a209c0d88474905f15bc44a482b83e2088a413c1e729da4c9a411c72f0f4920863ac8391071e4b2a40fc4e90d61202e035947a8fff44b428c47bd805200b48cc8a790a01031602b90f4817717e4435886f1096204c28480c50176088a3dbc45117e91c56743900127cd1c1686e8fc121a11b6ead9856f26391b460f3804f03c91b1602a805103d11b062008637029217443ad85af0b624152326d09f292a10ba2f2c04f0161178696283aa87df0fbc7d0457988022fca2a7d1890d5d14fe2c987268a371eb479944a38f5a478224ac27f2869122e2d78f5a88bf50ec3c491892572458a22ac165071a473a20fc4f526cd1056220916887d31a3491c43db870a0fb40a283ac879f03ec16443cd889607921e5c44704fa54121e3caa71522164c53b43c580d20d045be43c18b06490205fc0bf1cc2394c1788e5e877b1e8c25043538dbe1c9a19cc765286d0a5e1c68296865b139c87b42bd889245ea154c7ef025d0a5e21f8296853717cc4a04299a7ee064214bd19f275a52b46d74293842a194a12dc79b0ac1094e3ac875107bd080e2b88201111506261a19244823b03c40c440c1888a128a05fc0bf1daa0bd475a40bf85ee0bcc75940bd81e6446a03dc44107d101ce631923d18e231ea008c0532935001e2ad89a4800b001471a95ef0182004403940059c7600141928e37065638f41968e4d000e391418f8e3900f638b40608e0b002238c406380c301c2122c05e8e33006e40ec3e687d1102a21a405f95d5240e3924717865b206a41acaef92f2817f001472580c11c16001c07080bd1c6640ec3e38fd3065638f406380d11ace0ecc1e383bd052e4e7c35995a4817b001418f82b91c7100460028007020238e41908e3d063a38dc1918e4d063e38d4063807b1c5a004472080bd0f8e574c29f85e71c8e1ffc72440bd800e040471c8005063e38d4add95ce802300141908e3d063a38dc1918e4d063e38d4ad18f30800b001c06580050022563c918401181820044039c103000d00460398005018a01ec716800701c2030470595d11c8a39342b880111c9238d471d95d5272101ce00280c500f638b400380e10182382c1d980731f8e38d2039ce450023562472080c11c1615c42b98e491c9a1b3c368400f870e52ea002c07b1c5a0014154800504061f3c41c87c7109601ec71681ff1c9207dc717800f002238d405e811d1c72001c0399231017e0f3c1eb82531c820a4c71982991c6e096c9249205083e0c6214cc00701c2153c38e872324263932149c007246201ec71680cb0182382c0398d67053638fc7828e472b161ffc7264253800e48c403d8e2d03fe39240fb8e2f0182382c6b386d10c3e1b2205fc007000a080c3e3882900f638b40fb8e2f001e004471a80bd023a38e407080cf0182382c03980bf052638dc12995ce8527492411d920684a7093c85c4005801e004471a80bd023a38e403d8e2d000e03840608e0b00ba3f5c0188005007200dc7f08e3f1c660ecc12940bd80f638b400380e1019e03047058073017e359c045808d011202f4001800d1c6e390c717908704b610ac92487c7240a1fdc30d81592b0212248704011801e01ec716800701c2033c0608e0b00e602fc0088e33049a080c3e387cd10523f4c40a8293076638ec14c8e39217238dc15e847b091a38c40f895791fb606ec0448352857b030470580bf002238cc126800701c2033c00782030f8e3f4c14983b310520a6471c90b91c6e0a5403d8e2d057a481c8fb81f71c5d0046007807b1c5a) (ReplayFast.packedGroup 6 0x16c200895f0c8a1a6c06b805b081a019c032860d0472064c090940724f62382459c61112b51a6e322869b1166016c20093f911ad1a6e34d91850c891a6e32288a5117a016c20093f911c11916322869a914b103402d469b91e625c402d840d115623e2323c69b0b7d04ae30381490481034e0a0928e81970a14163405b80b604ac3238971019622ac49940cb925e034c065806700ca181c120819902860922323c92f0c8b183498c412b9766265a02dcbb3132e016c4b8892f0c1a0904090898b12bd016e70c85f700b604ac9848767236d04ae8c088d680b724bc0338065073225b40908d110c0a065c2f7805b203601a4033806507c60de4452405b923625b403380650242064410b806918ca246c5d9892f12da34440328067024225c40c881970bde085c330895b176a191c322812b00b623e2452c94d0739016e452805b0902121422b906c9c3322bc8db4d11824218341204c6783ea088a5dac06b00ce019470c85e71c4925b61cc85b7125e2ecc633896d24e625c40338065176925b648d8bb3125e319c1cc85b700ce0194011895b0332065c82982172aea06ec11c896d1c4e39944538070976b2ed40cc4c678bde463c4ad860d23ea25c2632d17107b930b60a784492a0e1d6c1d54bb58472414a5d9d30f125e2ecc06980cb00ce019430894971c952ece30580d6975f10ec28d4a6d8c6e554a11dc23b2831275602b92d292fb1d7421694ea915f1dac3b688f28b1b009c3048607080e11047d09239115e16344ea897d14d731f43728c6a93ab009c20384411f423e241b89191159a08c40c594bd059122be457897d804e18244be48af880e009c30384411f42538c4578026912f101c44b458d80e634441b8929b03160b22205cc711e29009e0a483ff004e09060328067032d009e0a4841523ca1d6c2e980591016174431e879b07fe3e241c58c93004e1d542058441247238f401784e504823eb42c6913b0992098c3ac875513aa127c15686d918ae01cc35349d586f2113c62d926114d516361ff8441082a3e843aa838b0f3601644058fad22f213243ac8379227627542c6844f0da629b22c6c263093e12841ae836f042e08c436980df00e6163432186a70cc630b42c98c6693ab1d643aa89d5055a1b6438849d593aa1e6c80384a494db01cc78385f50f1629b45348c4d113a3142536cc6524c229b24eac79b01ba0cdc884433b8676275259ac0dd08f1090622083ff1f42090494d8acd237208c4480c34308f109061ff8755082a098c1c58059101613243ac84411f42090403986d9055a0ac425295e3032d09063538c68804f3dec0a491e50eb6009c31885d483132ebc2c98bbc804f052420a805907fe3e248f2875507161d6c91c802703120ffc7c484dd09ca2eda013cbb507fe3e2422091e50eaa102c3ad9239004e241471e8bbe804f052420a805907fe3e248f2838b0eaa1d6c91c818909ba009c2fa8bb283131d8c0178fb300ce24043038196804f0ffc7c48149088210547d091e500b2202c131802709ba2cd43b6873b0f022ef4370929b159a2ee41208b630e1a06225dad23907fe3e248f2875b12e211045da8e3d9c7a52fc26e94b8a4730e248f252358c7e175a688c2ab06820ccc39a4bd59a220b4c5ea5231a252451a917c74d0e9e047a915c61311ba3c1a755d3330a013a7e25a852501a214621e9c3d3239d0ade32d82b69ccf3aac73381bf1d3d1c268bd95990e11487e2be850c8e1315cc19187230e110d562b98354a42f10f4217501f8ada15342cc901f0131481e2ff92058c6e175a8fbcf2b0ba947862898b629fe7018c2be8ff2a34b469462451cf8eba46ae2da91aaa36708e431d83cca35716cc01751a58986485a8cfc2070491461e1ff849ca2f715cc391859ea2d304042488376a2cf19fc1048674a2c74e3cab786aea2b7157c83c51499e5e348c68485f119c944fe06880cd0ca500168439111006a001289dc447254d44962c285468a3b06dc28e511b81ea4f72837c08920dd442e2ee8ed4856f15b407982b7217910a610684292ac13a9675289daa2131e8c25284a704820622880c763221543fe09981e087ab0f544b04f1b961a17cc5804cc18ae63302775cf1b0e423baa870cd3d1a861b7c69a50d388e232748eb4aa7953a2a9c36f8a98a19708140b450c98c6a07aa7b1cf631da94316045831d0fc5430e3d6863921831ce42b380fb20b1415682a830725710af63ad85af0b62123c15e50bf8eaa1d6436a50598ace41642b050b98f461e7430691b2a13f180ca23938aa13b17fc8c950978c0e0cb2848c60723b1423e2278f8e86270484189808f039141de047954c944328842fb8a08a0ab41543555073805600840a950538036008c0329052a0ab462414486b0a0a7054c0cb505180e63c1a7f6c27104fe00ba752cea513c13abe7b9956e9d4f114420c4adf95be2b8a752c45113a10cae1958ea50e423aba195c7250e3e3a9a193c32b064e3afa513c19d234927563aa874f0eb657ca3fec9d5144d105e20c84171daa1ff47f6504d822e578a825d4df0c5541263b98ba6a08b04dc0a3802e9c4707bc711502583de459a38ac0390e2918561958614a04703cc9c050118a8655027fec08b2a1d3fe62b9908e9edb1d5c7b64fe78aea4c92243c54b2bad108624384208c0318dc3004e3d8c0e38f27f0c56f2201))) (q (ReplayFast.packedGroup 6 0x2172864c4dd1c3121063bc8840999b333460a813787060a943bc83f70c1a0214aae82c7026e33d42478e25271e066c7a18841866a0cdc4204cf587224d0209bc7630b5a4ad409b8e26999b43243be8073182a333467c8c1504720fdc3068085033604840a1898b19a133363718cf50dc608e41fb860d010a066c0908143131633327aac445047e0fc43d884a108d2119c7aa84a69c6b122c71a4f5586de3d5406f50c9a19243fa7aac5151eaa244ca1650c9a4121df4864885ca1ff30543be885d20530fdc11c82a50ef20e0c306808503360664163813f026605944bb81cb005e405c36a8255068640a40d89106982b305468b50c9854a1de4222823707e60214aae82c706c643643ab874b0d2a431c9e9813f219143661f980852aba0d7415290cea0530a941c180852aba0b1c86c83351f8240a41bb938721fe38926b5c46107e235aa884c5f519f144161c2807b07da04341f150cf8ef21b54867942ea1a750bc8968f5aa19f145438b50b982ca037a84ac29d04e60b1a41ec28307b50fb6247937e84ef111c1c2939307da09dc1d44247848e20f2095c12b184d42062648593240529e62328a78a0fb101c807506d870e0ff48f350318d8231fa80dc38b20611b065ad90070d8231ac80d858d15ca0dac50c8a72a0371db4a3c901b18d540be2209518a037311c62a85a5048a1e3c572902f18f11b0680d87b720da2d6c5e089f317ea1b047c78c608d832fd44f98f2d0bde120420c86c1037a49ec57249a39346278a09cc139187941563d69054a0db2cfca4050558c7219fa80dd01b2996401a818c63b047245349b8851b135e4f7c5ed501ba00e2d6c818901b10763cb2829c8dd1e594116225945aa0632d6c5e08c6b188e40c45fa503d889602b432081e6a063255c120501b8f5a315a15ec2bd0ba1403e3d8928ca00f31fc7cdc85d1f352cfe8e58c46867318e419c485d98d6217463e49e593ca278a3dbd0070f6e2cfa5d4cbbb0f091ede80387b71751401e5e0845116b53fd692e82ea87cf0e34109820f219e0f9a7f6cad911562b5a7d9c6030d812a6e2648121153516360a4858c9f37538c3c14f83843a4cec39284849eaf0524aad436586b20d9406f4f45819e3d12034c06918b13cae14f93008457066c0cb822b02d1126e225849a8a4314845df4f17866e368a245c7570915315e31f860320792ebe62b923b24e527c61b78bae93cb27c42f989e487a703ec05a401b80360f4a77fc01b23ed3a2600d93ba92cf006c4b34e778036473a732c01b235538f600d91a49c4f006c77f42bd80360af2712c01b1fd9386600d90449a23006c82a4cab803642e264ec01b21a504ee00d813a9893006c6244acf80362b3a544c01b15111b0600d86c08a9f006c2a74821803620821e0c01b07811ef600d87bc98df006c96c41cb8036072a008c01b0021319600d921a988b006c8bc4c41803654fa5dbc01b29052ed600d953c9767006c8c44bb180363d5a5d7c01b212929e600d903094eb006ca924a45803652d24cbc01b28c1264600d94be930b006c620445f8036117a4c1c01b1f3508d600d82349303006ca4d4465803611924bdc01b28d125de00d9462891f006c2474971803632724afc01b1955256e00d8a78928f006c95c493380364b02497c01b210124b600d92429257006c91049278036491a492c01b20f9247e00d9158847b006c11e49138036441213bc01b04ed037e00d80de805f006c017490580363caa47cc765175d23ae1c3840123cd2386831927b04c6048445ec8bd1cee47ea457cc7b186a01ac4578c5e919304a47d148b3a26e18a2457c5931e2d22965d88bbe911f244c62b469b833a0b348b6460584d62222290cbb70dca2ef224dc0ad062d105e9888728877746343c14241870211443b683b9280e105c1dd41398be6312a095d2e51875035e9e68c54819710fc985406b988a3e0c634406998de223c6174067826a019600d93f080b7006cab9802f1e56138453a40278ef21482012c01b029604e200dc05b294e006a011c4ab09a9006e011849b00b60d8c464840700d20194163801b050a2384131834505f20b340128121074229141bd890523fa23e2012c05b080e01a403282c700360a144ad80d68037008c24d805b06e226441b1840700d20194163826300d6006c012897b051a110401385ef125a04ac45989470b4a170409093d907564e744c1402780464c64496402380b61a6c01183ff004e24cc4b89319123e2492011c0230936016c0348065003600941b18407051a0b1a011c69b0936032c02d806b00d2019c032802300360dc420394a1048224cc248823702a618141ee88a5260a24ac47589270dc63a22065c05b00d201941ff80ca8d37126c497805b07fe17bc0348065058e1a6ca4488af22f91a6e34d92cf13091a6e142805b06e225dc4af869b12ef1b843728980924b126c02d806900ca0dc4163892b04c60a1439d892492eb0ffc220896d8f624a224afc05b06e20a144bb492f925e183406b449b80b601a4032849a923f17dc48f495b80b6019c0328245032125363d884451fe924ce02d806700ca09140cc491b8eb64e2a479c631238119162b7850880b7016c1fb8645125d229603580650c0e4a8a34dc6e312e9191634d8645114a23cc4a3876d22fa4c62479c6072631235e2d6900e917b112c05683188d37) (q (ReplayFast.packedGroup 6 0x4ccc0a682a50572059c06f43db8c5e0f6a44fce1919250f6e328867a877f012c00d83bf11a21f6c3c489051f0a230470c917d27150efe00d87ad15f6012c00d877d01aa0f6c5e2889f04c60efc5f489e515ca35d462349e58efa27925f4c04b07b634ea0b3c16707c5227e00d87ad0e72012c00d877d01aa0f6c5e283bf1c160d143be80d50f5a279c06d86b1072e01347578f731a7617bc5f4889f2279382e3d68fac87b71de495e868d054a382c2718a8e854f021486b401b854e012c00d905508be02141fb8163026642e40cb42a78036012c22f816307ee021454b9055054e42e40cc42a7854e0f6a85cc5ef1a75415600d804b08be00743c488210ec21de43468e76a05313b45654fc1a0f203eca574fb98b8a048428e43db87b61cd2603c3f308d205941ee4bfd8a4a0ac4982421b8436332a0c7c18f180e17cc5fe4fa7a856065a1dfc78907d60e141428f3d0d5a0eb4347813d2835006e02587890efa03541fb8a97077e23443ed89051c3225dc0178163023e3e9c2f7801a9f4f06540cb807f136d006e00d8d3a877f1df41df4e1d98b227ac61f8d8115b90f6e7a292eb1c3a1c6a145c28b07b53e9635886ad09f22eca7b5c4f323b6544a68bc02f176632ee27186aa92b71ac4271895a854f0a9ca2743bf8036237469d42a786e6467a00dc77d0096035495e93331a2e016434687790036234454782a71975006e02c868d0ef21d848cc84fd235a184c25a9305056245fc7a6801b077e065a68bcd1700953d6e0688e1d81b6092268bd2bd0d1a138c7ad4137a8463874861404b9ed6345c02581371d3a31aa7b5c1370096345c3708e9d18e53d5695989af0a693a763d6860d1f16464c86685890e612f163d69423178a430a70ec6fb25a9283ea038a0e9bcf42bc896852e9a2f38746f38d169d0b181c8e190c923a9379e70e8de70ed23e9467e4e35a27e416270ec6e11bcf012c68088ab1a3934ee460878499e318bc3d24ba1887211845d04c5b8c0e3e2a564c44515911e2e3c58c5a99d723cca708920999b16b43188cc7a096043c3154cbb8ec624145db4c6f89de14d402485d68bdb141c2f64c578c4a1e7c3ae4c33831a05dc1f14bf985c20c425c9c46b08da037a51ec3df07c611ac88c4151963e1b1a09ec1510279275e25a8a6091ab18f446a85d10b9e138470c48d58c7a16bc4828e1909ea175a3fec6950ff92176329820f0c5504ee31f8757027617423fec7570d2638642e84647aa161742290c7ad11aa11fa245c7ad17262b3c82a404b80961ff4323404b826e012c3fe8bf510ba04dc02585210ffa17bc59f83f7054a1de467a848a90bb1ff409b804b0a421eb4152877907ee28f422789d710ba180c0bd807f07c642fc386870f1226311c8c7812918de27ca3fec13700961ff42904b098c7608f48d74adf8e1a145436b47fda39a0fdc3068a3d010a3e2caae851506e6249ca74404b87e20dc4aae94fb00960a943bc8cf5147a3ee403f81cb08ce530c06f46478ffa2b92290cadf17ea04dc51e83f70a420a941c1808519d65574163834506ce098c3238c0513c22994615909117f12b7e09b877d15be20ec56f8a3d089e0fdc3be8779054a275c42e8613030a05ec03c83e3273a25dc3188f6a95bf28f422783f7010a2172535cb0d11562c62290c2a50ef204dc1fb8cf5147a1484234846706e2557403f807901be072ca6145218a421df42db861311ba04dc51e89d717e928f61fb82a50ef2405c70e83dd217e16240b2870f01be2a2403f955c8ffb0fdc152877919ea1ff24ebc3f71bce0a94766877919ea0ecc227885d00fe01e40e58f5b285e1b5428b912d0e1e44641c6833b28923a1476d90bb1d391486290813690bb3e9caae45218b6e0e0c152877907ee021467a8ceb2aba0b1c1b38373091e14842278647271e21742f7919f033521761a2885d1f4e2b4a42ec47f0b6e30cc8c746478ef2028c7e0847502ca0f8c0c8813f12ed14861fb82a50ef238741ee85152171096610a80de826f333437281370dc234ea09bc6470a4206ec12c8ccd0efa21741fb82a50ef233d409b8adf0ffb1d941c2883d0396434a323c647220e0962323c5210376096466686e50c8e04dc62846478a423334372825903760a943bc83f719ea04dc65b8c430c06122e2458c9323be051c0e58f5b096a50ba290c7fd04b23334372877d21fe31444eb8f810bde482456f82591ad61ec466686e527da1df47aa8c570a42191ca9447fd84b2333437287fd142640a462847fd84b21ff48148e35280e54a23fec259199a1b9409b87fc84b3333437086e504b233fc4558d189083162c19b80de84b329ac51e8779054a0e0c1fb808519ea55741638841091e389412c8f4306ee033458487630c0e44f48c985c91c4d2c2666686e5161233c458a8cb7198d09661c1877907ee0a9467a8085058e389424790d90eb20964a6685150a5d2c2666686e522b232ec6c08b08a2b33334372877d22924602323c37d0b4a191a554cb1511562c2251ecccd0dca28f47218ccd0ef20a941c1877d0dca45241fb8cf5010a0b1c712848f155145368968530827b04f40174ccd9a661b8c6668d2aa1e7091430691931f1619f48798511219944de317867e999b333460a91078efa217642e90ff8ef20a941f88cf5048a0e0c86c860d010a1d5c3a582c71c4e066a666c77d199a) (ReplayFast.packedGroup 6 0x92604281490c0e066c0cb8205049125061c3843b1ebe258c4a08f7092c70e1c21d8f5f22d610ba468c14911cd228e02a802e8a0b04dc0bc84410f1e0ff4817820706e21ebc042889705920a8c8bc80de826f006c0bc813727c2141455f87438eda1b0678d87848a0b04dc99982630036141483189d08a0b05e409b933304c64f848318263003635d45ba44cb887229e209bc179026e132c53587ad14da2b3c9d744cb899604dc268c37b0d81132e00d8b990036297400d8179026e09ac1d1839d02421d0c35284c9240e2e3c4558b8285a32e1414dc8ab16f104de14d8b010536006c09b89c3140628644cf41378536335414d81370d6605e400d88a305a2286454242d186fe29445ae8b4116de23c4476826b0126141417f8f29068e0d2c91b82cd05a20d142f784d109963d5490e934d010a383c70a82af1c21228e14d817906e2234483188a291a3098c466c40725410a6e466813700360a6c4688f2d0be62c12468c8d1026e2334596938d15e523464668f1b16461a7c8cb429b955e2adc14d8ab2919b233409b801b11a2418c46689ab04d628aa468c9c1138e272c6f7899a919b4fe4094801b12c617cc5248b78914b29741358b98826f05e4848813711463cb42f7848b0435228e00d8b74826f04dc26488a5232e17bc2f985f70916282a09bc8a3026d229609b93f9114613247248b0c914705e441d884f117614d209bc01b026e228c4d689c7139626844cd48a3826e006c45184c9114a2cb491b8ab6914b006c4b185ef0be617dc2458b76914705e400d883b109e14d42f7896323022aca09bc01b026e2954520899b0d3e4fd209bc01b026e26b413589c6826f006c09b869f173104de9fa8b2d156e1a1409b8a530bee432241dc6330ad105e60bc85b910751f6e3c2876b0eda2dea2dcc2850d5a1d6452243bf8b5a40220bcc5b902f20efc56e86e115b61f6c3c4890511a2227c2dc8fec911f0dec94e85a3201120ee1df888f18e516e62dc837b02f21b063608f2c8b7305e42dc88d10fb61e24482889f003620ea2dcc5b9111f1b8463545b982f20efc00d8b5506f616e4360c5ef073e186609091c28b730efc00d8f2d16a9128e1b39547158a0a047e0831882f305e425186e318f9128e1df8c7282f3128c1df877d02f218642dc8c3f0dc2035461e461980361df406a86c123620d9c58f45b98efa03541df801b0efa3f742dc86e116a6223c79645b9a36e31620bcc4a300361df40bc8b4d15f61eb4829417989462c4c25183bf00361df470e86e106ce2ebc18389092a8e2b1414087591146132418c8f2100a60b0c1628735072e345c0bc905d11ba3ee2251c3bf094616e405186192a6a46c446646198c320efc4528b4f0be631343718c50914b128c2dc80a30c7610fc1df87ad1c5a54ac25185b9014618ec21f87ad1c5a2ab430c45b98c32268c30c877f0036311c2dc8a4f133a4fe44f44619877e1864a288adc8c330efc30c8f2d1149186625189ef014610fc31d86190f5a38b463549ef877e006ca288b55187e4fe44f548ad9e5a2e6a251c4a3219a22b44d1cad50be62b5a456c5ef077e2d6445288ad06f62d3c7e889ef1f0229bc3718a7118ea268c5f84a6f98da29bc4d18bee93df27ac37189ee96b31dfc00d877d0d82035462385b9a1a6098c35886ad09921a0464785b907361d1a456cbbd0dc62ee2452c01b16aa1b8c5ab44a3877e006c3be90cd28d63ea45ac88a5115a128c4d18bed29962d3c62e85f70dc631624d1c37b2ab1128e169877d1f52006c5ac837b134638749308fd10dc61a2c2288c430de6128c5f64b4f987e1b8c62144a38df646e21dfc3bf287a128a41dcb5111562d3a251c01b21760efc5ad876d0efa3e6c360843d094620ec3c243bf9e3e4ccc14290bb1e3e4ccc131917d077e45ca8bec01b16b5333666691c2a2e7418c7f64f1f9e3e42ec7d98c6b003645cc5ad51798e1a1cd278fc01b0efa1b0485d90cd1e3e31ac7c6917394e628645724f1f80363c7a8b8c8ab16fd456600d9402a27b0a14a6743bfa57a13e44688789077d441e1078652a1ff074423c50d9a63619d2861cf2904c6430a86bd4532665434e6ba9063137d433600d948095df04a457793fca187430c1b650c98b7e17142d281291565430e2649196a1772cfc85c501b88021d949b784490282406a85cc01b1751314e238878f046211e438791b8955b31ac63c8c5314e526765278a1914ce4fe44ce4a4f955a26fc5a98b4d163a293a844c183030e1282538c6e314e1415606883769f0b551c4514f7d866e0b221e1c2cb07860b12570ca890e71233657086e315b9012e3588f7d0b9d006e466804b2aaa006c37188cd009641542728f8518e54156025801b0dc64c8a00dc8cd0096555400d4f7d8b5e16c433a4be9810a181c29a401b803631f2466cbe91efa1b8c66e801b009623346234be99efa1b8c5f488c122e634025f4c01b00961de41528aa1260a484c0e8858901be0cdc5f448cd95421de415293050b1253dc46690169dff18ec77f4f7d8036339c00d94071a153bfe3d88f7c9d5f39943124d3b8a5e53549df8e7b211215925f4c779054a4c1434683f719ea0b0c5e2c675096a1aaa4f2c2852a09208699986758f120a1c01743bf920a227a0b3c1830ce905367d087a31dfd006e025801b0f5a0efc51281e310423a741b9845f0ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15543b687850bde343c2749192808300640bc94171339006618586e30036267400c80410eda0dec3c28cb90bee3f4450d404196da27242bf89ca8033267418586e302f250f42aa837b1e5a17bc7aa88fb1142331449a8a011272320c53e809320c649ec131804104ca048c1b684c9010a24f490185390e4a165400c82fb243a3ef41678e151c1a0a541598e0e91433f4445048fba87a17d42fb85ef14f627fc6409081232522b64e18f7513891556185899d0dc6276a282c5051e590c2e0bc88ad11f613b4185827f148205e2185c55502f222b447d84ed13460c2a2aac8ad11f605e4276836d04c609fc00d85551e5129067929192915b09fc4568aa89473344c3708d18934717bc8c9427186c63a1413888cc915b268c26888ac8c33186493d48ad84fe006c5c5827f003645c2185c01b04fe514445642d186160b424d6cf911519155627685551359282e00d93309407270c2f989c493df3cb44e5918116d1271e5c48af491f709fc00d88fb138e2aea47dc27f003623ec7978f2c93d3006c5ca86e11735278610d8f2c93b7006c5ba89d10252272c4c585f716ed272e864812915de13244c5826306da2dea4e3cafd24d22c5247dcb8b11f62dc2185cf2d0bde0c2c19649c188860d8c83e49ad971617d45bf499d84fe14144d186e500363cb44ce49a384fe1414452499b8dca006c4cd49a1a212344a22ec45d16d5267e66885f319f126765c28b6b156e36044e3499b8f0a1db45c28b431f06271a47dcd811399236613f801b0a0a229437288d8914b09fc8ac4899833604340cc488f8ea648544824831873e40641bd8b388ed30b84795466184fe42e43308ce70dca335239ec01b16e21b945b54661803617cc78d8b8327f2285a282cf2f0dca1dfa24ac4ed0d6109fe3308495026e05e400d83672a8e1ce4282879b04fd1c26277860700f9198609b83670e6a1ce43cd8179092a198413fc27f04e22414314c6070c521742330d18b0d9e316a314c6071c6e3862282d18b1e420c4224ac13721722c4c10dc21b0bee333a15ec44b014e1252115c5330a6a144c28141e1836a0784314875b295907860da862a829f1e1439e876d0ed243945b09285172104de0bc82bd195e05e415e814f205208ac3b094c1026e006c3be870908be532c00e81330166519c2f785792afa198424082171b6204540f0422b82f20af40a78761026e13a45be90ad0eb21d440428d3a829f04dc44c82bd106218fc11585ef029e14143708d2f111e2c8a282c505153d053e0a791c290630af409b8179045632bc418442389b6108a282cd2b14322ca215ec137057a3a740bc42bd82f21414aaa8179026e141438482bd049204dc44c8505114a1b846978b230c62223a452c137113214142688b289133006c5cc86e117391c2697588da8a0b04dc0bc801b0a0a08ac51085791062117c3c48709043617dc9fc8b188e130e5438448318e261b843bfd44519a91c4e66e85f71a391c2621d82851352043c007409d813a2be22bfcb870bee2db2290c1b727c914761ca851c8a0b006c3be82bd045628842bc957b2afa19847c78d21267e2f6215ec13702f2006c0428407031d08ae00d813728cd063e1b882cb05921c4c1a0937682a310a4106813ba3ba0eaa09bc179026e054409d85ff031d064e0a782bc827705e40a890b90bde476409b813b0146006c0428acb0286254c27787530b622414115829f15be1b543878f37046a4c040c982b924163b9c7c9434b829e112461683ab09de13744bd43478286181c4a985b10455052e3288a88804b052c14182730049054609b815102f242e42f7818fa39a2c2438685151cf9054609b834702a24ccc13182850efe006c05185052872418c5c4415182f204dc1a381510afe085c29080a30036063c1a584808aff17bc0428401113115e65c785f716e914165c791b716e90d1e00d8347257a13248cb91a2868f0d1c00d85048297112489583b1029625ea282c7851e5a1cf42828b98804b1124012897b07550d2e330834a8a43532c09b450596ce4a145ba4347826e05e41a3808526de15e41c4838b050600bc1b9c4db0a2614ba1a3c179282e054609b80a3003605443be8f2d2af63c6c10d8a192889054655f8b3d114a401209bc13714b605e42828151026e006c4f089ab13a228e499f834713b505460a88505026e05e400d8373068e148400d8fb31796501c5e943738a0a04dc0bc801b068e14140bc8151239a195435982e906e617bc2458f55175a30645328c2110621a1416982fb1cba1bcc07a870886e705e40a891cd05d2141409b8bad14ca308416984010c1a3b6a0a8c505026e05e400d8151068f10044cd41518a0a04dc0bc801b06e60d1c47d81510afd23ee1a383730a0a04dc0bc801b133a05461a28150868f0dcc28286b30e3a006c1a38f2d0d6619847c78ccb04822f62330c451179617dc5ec457f88fe1214228821d17b10d1e00d899f068e0d2c7c78b8e86972f2c2fb8b8e868f1e1439f8a4711fa2e6447d8a5d167a2e3c1a3834b05a6498410e8661278a15fc53f499f8036267652b8b8e86e7141409b81790036063c1b98151880205421b9c18f06e609262008248831f2d243b6818f0f09266e1c3843b1ebe4a3c4a08f71021e1c3c1518d1f091d054604292a10292181c12482c904e60a0c0cb8735019a24140b4811702a1) (q (ReplayFast.packedGroup 6 0x3e6414d413d827a123c1d8400f870e1d9487a80c50506003a14dc389027a107c4bd429984ca1de4152838307d6021441e8cf5212a00ba13fc6810eb2134c3514269880225ec17f426580322eec3c1424980321e0a0bcc28106c60b2a093c29f024d012e0a78641009502d60a1863f0799010683680a28033006c05a86e3003209fc0208b6d280e2dea020c17904ca092413f8041003609a4099845e84cb09fc05a86e30032006c132857f0fb5099600d827f0032092414c857904c90a660bc8295049109fe124955502f1099600d878523024fa48618b688493006405a801b0dca2e6204ec6432525006600c81790492390c04e4249803223440bc4019803202d43728cd51e5a006405a85f30dca33f20a7c445080e08dc14c4019829e05e49f08018829f053c4f0404b846e1114a3e81910166482c44b879b233900660bc814f05a2006412484ed0c7e22ec0254249816a1b8c0a787131e59053e0bc82d1013a49fc00d826902421db493d86c0816b09fc00d80b505360994124814f0eda02d413f8179059e254c2d18aa906f63cb44d087470d3a0e72132c249029e02d413f817908020d2c282424982f2053c81482ce829f02d40bc801b013a1d940a7836d04ca181c0a4858d010a100412492b70336033408092dd02d20b247c5838b0d910db60a7809d016a05e400d808508020db430381490b1a09240cd80cf02023cca1b6c14f04fe02d451c926919d90bfe4c8802900c9053e0bc8295013902d613f801b05fe02d45b8940716fd02d600d827f029e05e404e82ff06da27a455d8143240e324c26484ef09ba02d4447436d829e027400d827f05fe05e45bf801b06da501c5b8436d828646d2185c79d06210bfe0bc860d0036053c04e82390c760b3c0a18db11c76084cab142cf84fe339c13f8f2d0be6342a134c0850c7608e43068db10336482c9e1879d0cfd053e0bc860d0036053c0a082390c7611240f2920b256d053e16882cf02f2183413f801b1f6602142008041029e464c7c58e4709d6202c06e80d123ce0ddc799414f808209fc134801b029e501c66c899e85a305e414ac285052a10041d6813508bd0b3e0bc860d003609144ba83ff010a090214dd17117150a563ac83890716251c99a428f861a47fa134ccf90dc233fa020c09d14b60102120c1991132578a020c09d04d201040bc860d0dca006c04282710d6633543728179010a100400d828f08ba17cc6048241179a10ec1c388eb1ebe3dc4543920b26ae085c0cc428f852a4cda020c27f04d205e4306801b174a027404282710081019e200843b00ce4a3a138c401048a25d44868211294101060bc8085080209fc020899f05361cf466f8c01051e2a0499f8271178d0a3e200827d11d60b1c5e3828f07710a6e0bc808508021acc13f801b0be62dfc6818c0b04822f3c138d28f1ebe04d4131848f246e144c93c404184fe05e400d827100820a564c58f75024213240cb853102aa17b2138cf2d16fd09a604e8a5b11b1099613f8f2f1149048e1418145082902760bc80190246027493f801b27c613243a18ab11c922aca091c09d02461b945914123813a09fc598409d84ca048c37286e3013a00640bc8637003649fc1df8b9084cb00640bc809d0bfe048c372927f0c6e31bc00d8c5b0a2a2e640bc85ff0c6e1ff413f90090ea62414831829f04c61b549f593008247099400c809d04fe05e493f812313d1099604e8179003249fc13f85ff0c6e31bc84e84dd0992006c62d80b502470dec00d827f02f249fc5d286372012168c83187470d3a34ca05ac5ff0c6e1ff45d28763173e2e54342923704c609ac52c80b5073e20c41bc8123113e1b24093c2e104c1048e3b48904816b04841cd92b12aa1027604e80b50dc63374371801902f24f8c50780b789924fd205ac01b04fe2e9404e80b5016e4fe451a8a2f06f61bd43c240b784fe339a05ac17900324f8c264801b04fe2dc49fa89cc813b048c2f780b50cc250f40bc9417013a02dc00c801b024e435c501412782f24f8c2648f8b010a505ca1e86b327ea435c13f801b11da23c45b78b5d14a2024c49e92030a721c7c392859505fe0bec1bf826904ca0b3c9a6921d1c1e3f6c70b412382f2006400d93e30992048c79688ac8247198400d86b313dd02d6330943d02f2505c34c86b3003209fc00d86e711064f8c26480b5140a501c50940b586fe4fd45b8894319be25146438a8124f6418c49e812704ca14e43dc409d850e0fa2020cf2d0e7900660bc80192aaa010400c830b0dca05e45878be918b62c1427388df0bea2bb494986431f69010600c81792aaa010400c830b0dca1b8c00d84d117210106020817927c20062020c01b02f2006418586e505a20c2c372804125f201042f7801b02f2006418586e5016a02742fa85ef232626b48408c8a816b18645c2409d8082006c0bc801906161b942fa829b04e2006418586e502f2316c384851318123e3c228844f18822f32020c01b02f2006418586e527f6266c020836306de02d47968b8514aa2d7c04985930c0e39ca020c6e504fe05e400d8f2d170a2d7c2c9860718b602142038eeb1fb60b2200cc30b0dc6006c00c804115721db404e878480830c2c00c86e502f2006c09194170081048e00c88d914160064185817911f6271a020d43315ed006618586e50dc605e43be80190082) (ReplayFast.packedGroup 6 0x1ec04281510f1e15fc14a83e904551b4e6a18d411a6a21dc93a441584361e0217cc01921c10546091844104d200b403d808507fa39943a1827d082a0be439e815111a218b217cc37500f6184414a874304fa1054091844104d215fc2f782631752350c0168e6500560ff43698c7107ca0d14394872b19360f1c441859317aa0be21f2d187094a3ad41f288968da701ec13e841502461104134802d1cca0dd41fe85130d261f6c1d5875523c21b4c9ce8d77242607441e2858b0f3622ca3edc183211212743cd835d055a331c25b87da8e87048c2208269005a399403d8375010a0ff41d88c9f17e61d0c04290890f36331c468c4bd11411056091807b010a0ff420a47438e8653dc8f08961058d22ee289853288f3136c23c48ad8ef642bc297479380361e021bac07b010a0ff41ba818e8da71d643aa85130da64e743c982ad093d229606f85150a65228625b852e913f35046598ce9271a34d21f6c27300f61d941f68c652299226637e8d2a912f4b44313447984b611e42b2488f996234c469c88f719c9220e36f86e5146230ac54e48778dbe1b9469e46db8a2613043bd875c8d731eec61d46b796ae1adc5a544e3a5320b1c1c482aa826f00cc36d407b8d72138c1fe86b9026e01ec4a682bb17e501ee09b888302820ff435c8137088201ec1d883ab05760e2c11b849d2bc6065235cc13710ee1eac35c429b853630b243bc877026e220c3d886b891070fa430941938e76064c27d48778f1e04da3fec2e904c11e3e0a091a68f0b31ec61a859318bd1cee31f864109f51ae611b81410f0904de1f481368d6f164c5a844799fee40321ffc3ff0d6e1ae477d43ff9d8e1ad4769425181de40fa09cc0570a0104de09c844107fe04dc3fe83ff0f5e110415d873b094e127c7d0928f0462240439a413787fe04e4aaf813908f20ffc3d78441074a479ca97878f112e08c40c1914111ba094409b8c7e9063110480983ff06e20b2419f878f04621ebc44b8135091e037c28b870d144511e61ff87af08820eac3aa93730f0a08c4122861308f11e161ff84410f0a12823fec3b102fe464223ccfa108f11a767588e5505ea3afa271c3ff08823d4c94881850eaa47b209cc13918f111e6983819684830904250425187fa3c1a09cc25108820ffc09c84e3253244741d8838902fe0a6423c918712c20b0a23cc3ff0882138c1d8911d1ebe061400c877d06ba3c1c46e89750ffa11e2271c3ff00321df422082bb201e48aa138c4e3238904e612883ff088204e488e883104e217bc34e483187fe110488e80190efa23745f2482f8eca0e1c73b4139850a094413183ff003220bc7839275027120be128877d0c2618bc588425188f609423fec2152ac51f6e34986d72822131a3dec779202d0c0618092108f270d0c87f4785875615540c8476da70a31f2270c0eb044d091e3d882468537172c270829a8ed33c0c77e86ed1db10c963ac84c684a309441928c7e8e7f17042d28d0c8bc301cc785432588820ffc80787b1106e183c3c982bb04e1094663f83ff1ea61eac51689f327461c4412888e50f560ffc22092910eaa327c1d58183030a05c42538ead1c563a2c7fb80eb03e239a4859822684a31c443d583ff088217847ca83871ebe060c0c281712112129c9c18ff7055a405463e93851e163a2c7698edd1d5a38ac73481f104a20c946318033224e15ac28f8efa8bc31eac1ff844118fa178439f87110f560ffc220815125221d5464f83ab0306129c7fb8e67270a51723a1c0dd1ff51cfe3d583ff08821cf42f0d0890bc11cf610a8b3505251cee0bf926c880b1dd420246c18b5a1b0425b862a8e274b1c3c047098992156237ac6131d9904ee8a1813a8dcf10048dd46e399aa17cc67e44f787160e2435784e309ee00ba251d43d09451b866b78a2713111b2601683671c4a10f45fc429b85360eaa360c5ad29162482351c76b0491198614c86608d3b0a64a33468186660aaa279c4f30d6119867ee878085371d6c14d4067870e019a30cd20920350f9e23683e68bef0fac84a423b888608ea2f6c0f522f516c63b590488b5f038c743415f8ae2057a22fc0f308bd1176079845c8b2b03ac41743e988820fa22c6c33522d115fe31990108af303445d844278d1e32ea19dc427067515561e8904c8a7316bc7cc45318ada55c2282c05d243913be085956c89db0c8c660419f83f2067a274c1fb10ed134e00f87bc89a303c4ae540bd83ea02f20afc1f502bd119e076904688bf15bc881445d83ea544220fc7ad230510560a0804a87d30ff489e858c877f0214306851309b614c21acc4c70ea61b6218bc319062e0d64176437f80ae140a14cc37f05310e6e06d8cea86ff0f2c132429994b60a641328779070a0a941f583e306fe01ec0b5878e86ff0e6c1324375880211046298acc85ff1d6c2d885af091e0eb214cc019053210041bf8779070a0a941ef83e306ea01ec2c6846702e23c1c4cf937f04c60a9400c82ff04fe433a1bac39b06fd0bfe00c899f24ea0dd214cc29906fe1de41c282a507d60f7c227839b26fe35ac2c68263167e0bfa1cdc3850ef20fac15283df07c608441cd8f5f2ab6409c1dcc16d05810e6e1f58273070a1de41528cf5107a1d940e58e7686ff0a641b6c77d1f350bfe00c873b0f021cfc3b58bcd150e498467b42d18506015c1d842cf8eb6))) (q (ReplayFast.packedGroup 6 0x250406780af0ac9048ea568652801f01a409d8067024623e4007821109b614aa108c7972762401a0c7c07f04860662007c0690246087c09d8041251e4ec47c488eb0d0218344a080cf015e1594007818f05461b5c15183371499048e10f80690276019c4758041042218cc2d986250246194a10fc0690276150c033418f8c1e1dea034c13b27623e2403491f9031d084606c8940831f3d7c1318265113d01a609d8067005a4a3c4758387008201a40c78f9f274e1dd40c28d670655063e09d8067070e1d940c78211097e1b6a108c18f010a04ec03383870eca22b409d806900823d7c47582111445063e09d8069043e4ec40c7432b85920d7c4a0421f91d601048e6894084231c3c4a04069827623ac7af826300ce00b494793b11f120e1c02082111ace087c09e80690a3e048e06e894080d304f427d8121065606143ca87530ea2131c29b8c4718d6048c20a911300d110563dd8853099e47d436f8c8c8247048c353432b87da0b24623822b1c960404486422b8bde17142e085a51852133c625412382464f642678c2e843f04ec033838704224ec43b29007010a1dec6f342118276019c01686810d2608443ba882e842304ec033802d0d021a4c41782110a2602149d88f89008223ac9478121070e08ac29785ef0306132420a821f149a1b342e28ccb19ce2824602821d0655087e0a8821f192a10ba20ac13b00ce084428980850a5e132494793b10d023e2411585ef005a1a4c417876702421e04a3f421182764ec47c4861311ba13ec108413b8d0204ec20a91e707120e2a20ac13b04fa479c1c4913b0d0209a417680cf01b203742f288ee881718449e543bf80e631c43888f1884d354e4188424780e6102a09dc13b23f21054134813b0eca146c09d8269048e3a74818437384ca523c1c0427184e23b7a199d237088109c6132946e84d31a041998373050a09c4134437382760dcc8fc804104ca31c455582f91a86497c6124373827647e4199813b0d0240c41df8268866701042388333223e0a141d4838904ca0baca47933309c50cce09d91f906e60ccc69a82f924fa2e62123c13b048e1a0481880850c1a08aa1b9c13b048e0dcc19987970a7f09946a08ce905f24ef4659433386e61a0409d82471ea20ccc8184373827618343079030848f180c1234333810a08aa123c149048d04ee0208373027a04ec199863317b90cce0208373027a447c6358373008204f409d83331ea21db429f826318f248dc7dd84c90a6e096c7a346818506493a1d8c8991a5d0cce1b98041027a04ec3408373008204f409d833307620ea40c283890cc10cce3ba84050f360ccc340c27305060e2a199c04107620ea40a281850eb20b2c1638a3306660ddc0688d77101615a209ec08513f218449d383ed121a3d6c723413b86e6447c635813b04c604f463c8c37271a311a09dc37307521d543ca83a907120ec40c2813b0cc30b2c34082c682770ec40c2837307521d547cf80410eb61014165879b02a204ec44b462da3e231ca29fc3a90eaa1e521b9c37304e60a0c1c5804106e60a1409e8265291e0fa41c044419a0a33821f4cd271a1a32cc9e68ce887032f7c5cb8d2d07020fa21c5c57f13210dce09e83b1075205141c4838b0882021429f82cb058e0d7c155862d06e62642316c3a90712021416382cb06be0aac3ac86ad07620514115453f87161104020847104ca523c1d4838905d602141d8814509c622ec4c844e398e21c4423cd46f1dc511061d487590d5a40c21c5c3a90762048409e85ef06f22ea4020948f0e7e0e2a1f4cbdf24c22a621c5c3e9150504f60a494cf075609cc3ad838b027a14e4318904b0a8a4f4220ac28528d90926132871104910ff6316893f22690fb606c81511e650fa6670926117910f5e3888265052b523c124cc711de5091e48d83aa84233e6c457418f98fe31ac639895716b5054606c80cd06ed048e35391f1099e329a020c44100f60ff404280410c1a091c1228975201e06641ae8211114a43ca020c07b010a0ff40a888eb00ce00b4020827f23f901061f48151276201ec20e804111d60ff422080671ebe4a3c1248263031e048c00c889e84ff32547bc82c8831f01ec04283fd1062063a091c12302a2010447583fd00f611040338f5f251e09249d8841d07d209fc7af8263052909fe1fe92ad04fd0dd63538d3484ff048c0a893b111d60ff403d84410082019c7af928f04920fa4131889e824705449d8812300ce0fa4016877d05321dec417866104fe1dfa14acc71052a1cf468a853f19410a5669f92751a6109262a1847882a301ec042844107fa05449cd95051f420e141fa813504920dd41eb829521c10f5e0a892090796048c220950504e60ff47d0813507ca0dd403d83f504920fa413183852736021414a8c7107ad0f962bf802e87af1d0c447429586e2464414a8acc86eb01ec1fe8779054a0e0c882424982a20fa414c801b04910a56164818307ae0fb2124c8c1082905460a8836304fa0f920a8c72906ea01ec14a8123088209a404281510f1e15fc1f4840909c6098c1248d4318e243843a144e38e5201ec04283fd07ca0d7427143e58e52048c2208269005a399403d808502a21e3c01583fd058225841f247438e4e1cf41e38bdf1a52553c69642499fba092239ed2750d4e32948f884cf19ad1ca6091844104d2) (q (ReplayFast.packedGroup 6 0x5841d6826320ae17bc3d182491fee035c2b484c918d60b4462340d798c2311c63580d7186d05860078449088e1e740348405223e034c01290570f4604841d38145030a0d8433080af09a615a41158c4680d316e4034414184ca523a069c02501a6047e304905681a7034c0078149004a1e7408f82cf04fa0eb208fc14904e2034c29c8765023e1dec17f82cf075a1d741398696823f003c0a480d30a7200943ce876505fe0b3c1d6848f0e621c3436382c9151205840d9811e81a70524138800f0f46112421d80d305fe536c0a0904a81a70524069427d85761ce2138c2850d5a1d641d642498e66368c79942478c1a1e8c3ce8cb4804b0094020800f088e1124123860b0279091e020800f088e08d621d8265155609946a08be7184a4cfc5d341ab93a600ba033c905192500960128067001e1e743078f4682735194486406780ce0104007843b08e20f5a033c025001e10ec0338a5b2061034e17f85d4804b0104007843b0f3a034c1318285004a10143db813908e21c441584025801e034c142802483272f7c1698a98827331f49ec8c7281a7034c09c83ad0eb213dc0078139075a064c38887550876010413284710f3a1edc3c8824682730104007843b08e206ac0a482650e2204e488f88dd0c2631c4a478f128273003c21d814901a6112411a857f027108d600781ab01a6455c29b876d18f23eec63541ab801e064e21d879d080a064a069c00f0f3a034c0d5800f0f3a034c2028711088e447c020843b08e2052427d87b718fa31e45398c6b0eda0e0469241aba58a0eb20c9d333206105069b1839b27a1034e020800f087611c4132948f01a64ccc03440d384ca1c4463887851e2101a60078025887640c2007c00f004a1864034838723d2003a034c0250eca01a43d48cf080d301a4388804104ca11c414a4069801e034c034413b9f763502034c02500ce003c31d81a7028208e40f2920b0322021481840678f521012012c00f01a60092016c0dd122d0096007802500ce00b413e8367183a4074161402d80ce01a409d802d0313184482b413b89be3cf2016c00f008211c409d806900ce00b417581890326099446d8d350356132425b84b509b6269411a8d3d0d061a8435286b51e1e3b8473586ed05ea2a8a11ac47108f106ae007804100d209941a58189005a0bac21184711a6a2f9c67481ab099e09c20d5cbf716ca29dc99f8cac8313003c0338069008209941a5948f20ae3e7c2f7875505560eaa034c00f00ce0d0406a903080cf04ec020806700d2062426d87b70eda09220c4c13b00ce003c11a80690536150c2d99155031250940d585110ca506262a185b322aa0c940c442b19a660ec4779429b8eda0104124c4711de508d60078c2d00ce109c034804104ca523c5f18be117961a0c5e9876f06b216947d182b10e8d06262b183aa80d304ec00781930276019c52d800f20621a4c32091bd053612d42b04067805a01042388067096a130499a8235031201a4199827d082a0922199c04100ce130425a9335046a0624007829b0a2230b413284bf06be0ccc29383ed0ca6509220ac415075101a6007804104ca523c1ac8068882b1d543308527279501a65f18bd30ede30b45e585a517c201a48f982b182422faa0c4c23500ce130425a9335001e30b4020829b097e04ec15884710eda3c347888c6b0c6a18ac35c86b7033a10640c442b180821eda11ac067098212d499a800f0276144c81885170982008420287750f361b5415186a902822fcc11a919d05623ada033c415001e019c20b844106661054033800f082e1844220c02b005a251c1a5804104ca1aa41af4417882a003c09d8192882b003c0d3800f0082019c25c87650e7613ec3d28b370f65019e033800f23d20c963ad832480cf12dc9e7806687033c3434f8ebc86e71b7c20b40678276131403391bd223e003c25b8c2d008214dc3db84710eda311c6358fbb18623c32033c00f096e13140208265027611c4a478067266a064c63882f91e290d7ea47853f07010d662f7833386661e520c9d1e123d1019e61693350c26019a09dc00f004a003c09d84bf03260a6e25e80248277003c09d864106b20a6c5ee8e7b004a136c213903085a317142dd85be85370d6409d800f06be447c38887751ea20a6c73d82d106e6102c2804373801e04ec1ac835f0e221dd473d84b9097635dc2c5942486bf0104007813b0f663ce21acc13b001e150c01243419f3e0cce3aa91ea832718d4a12862b0b16441a09dc193223e04ec007868123d21d6c3aa8759166e102c27d84c7132d0aae090806884232f646098451171d064e09d800f23d2069c3ad875904223e2c0c983588423010400786a90276084413281a717e6098c2f782ab010a181c1b9852f09920cca155d1e90eb21aa41c4875b0282069c3b2835909f61cec7c9882324161054164819106820aac386823480cf064c0334211801e47a43ad86a9008204ec1af808504224e741518e3328490d7e02087b3001e069c8f4813b0eca0d7c39d87a4882b26bc2e3435f8eb21d6c1acc4c700490cae3498358843f0cdc1bb42119e2e1c6482a8f328277003c8f4875502763e7c2c292db0e221d546bb413b801e069c01284b700ce003c01284b7185a184c04288a080d32f2c7d18bd280cf14ac818400f80821a0409d88eb00ce01a410f800f096a) (ReplayFast.packedGroup 6 0xb0e079907e856312b429841278726049a0d5ca2b1646006c66a86e303550aae2678c4685430c8c3e1429d888a4c2a14ad33305050a3e4c08eae84fb2374309827c850b03a480f4161809e0582141c019281509fe31881b70d8109f61fb8f0684e708dc2534271810a555a130c63f1591094e029839684930b2c1cb804d0d61091e21c8ca284830fcc7094235892a0352115c24102721e8c33c41ab82521c4a0cbcf6f15b1064e0cd90cb032d063e00c878682cf1934492873482c309a42f280cf05d9053617184ca828b18bc313413d81262a0a09dc1ff1eb904d65d98e7681af1e6ca1f40c580a20a3a032ca83151617c4548404196e62e042f88b8c8057287c50385f11429003e3b2800f005610ec1c3816107d61de415289b51f425414086827318ca019471e912d065500ae0078041080205841c28779054a26d43de883d19ea059423a81cb06861b52007c00f0806447c015876502c20e143bb813b029220f42058135145a1e540c280c50bee035a09dc00f02c21ddc2018e1f1f41003e0078161079600ac09d88f9014605841f5800f079604ec01588f90876541414182731f420e1c7b886331cca043c0328543045504ee007838726de09f4007843b02c227941e5950504c60fac7d08121070e01047b8819d1f1a051409d813c828b003c7c6843b02c2541413983eb1f420f2c1c3802b1ee2043c03285430506399413e8c710e2227943b28fd7028a2e4c0a683d91e9a44a20a6c18f0c1a17820a2c00f02c20fac21d8fa107965414139896327420a841ee816d04fd04ee1af813b1312348c9ec8d1a801f003c0b083eb0056059c0a2827305060e9c1c5414582ce05340b083cb070a0fac0158135028a0f9414e82490ea209840c982fa82cf00ac0a6804102c20fac7d091a90f3a09cc14182cf07ca2894158414d84fa05340b38161070a0fac1e5802b008215fc09a814504a600ba0c9cfb70695059e0b083eb04fa46a40a6c263050a1b4a09dca07142a47d450f40d78356096a039c01f015d00ae015800f8802003a035c3430531003e904800e805701cc035802b08023d7c007828504c609f444f87770816035a035c02b087610041c3928f001e0aac0b3827d080200ac21d8f5f00e6003c41b828500820e1c8f38f71251e06dc247819d024209cc3b2813d00d60214306827f085e2aac09d821703320f648968532827707149ab8a3a80d713ec03583be80e710047c4802b88020b0c015800f0eee102a015c2c30802003c13e8073024200ac3d186310c5e2794a82826304e60ccc1af835909920214624852f0f3614444f3402b80e6100400783850eca00ac09d8273050a0a0c11a413b8eca1004007838500e600ac161804104920a7409d814d0eae20f4138414d998e25a43ae413b9e7a1ab426f875705fd00ae13e8401001e0f2c039812105861d4c3a88cc70a6e0bfc25b802b266a098c0a681931d3a0cca015c0730ea6331c17f8545005614dc1618401001e0f2c13e9505029a471c0c9824701b204ea0c9c3e90325091e3ce860d048e0a5217fccc70a8e3eac06d91dd0c4d04ee3a987a3209606e429b88971d3a31c409d81928587100400782ff0eee447c1c28765064a0b0c1398283046a1e6c51642359cca08d473b42c38802003c17f8777070a0c94020950504921e743d1829d05424b3441e817105860f82192c00f07023e8217fc27d0802003c0a682ff00d60c941a0813504fa0534200800f05fe20f41c280410eca54143d18361053a0a84161837507c24514a1f8e7686eb0a8414e87a300d613ec1df8753198e00bc2a2948c86c3100400795050f4609f40a682ff00d613ec1df8341008209243a98cc706c20f748a2816d02ca189c160858315110d863d1829906860cd444d434b82da0f721a0c27d0802003c0a682ff00d646a4192c263064a31a217fc83d070a1d9414286e7026a153c1b09122832734b46948193276d05360a48401001e3e843ce8a2d00e7100400783cb23520a14131827d00e6053417f8e9d07d20d2a17fc26300d60bfa0a6c401001e46a413e8285050609cc131814d09920bfe1928d3480e7100400791a9050a098c13e8073068234d2039c27d0802003c8d48285050609cc1318fa10f46053417f8629099201cc1ba4333866634d21c0c79d14590d863a987550ea20ea43d186af198e46644c0435f99f6334c8fa8d1486670ccc1acc6a50e821a0c2e18cda869732845148a9903260bf21a0c325066732a49ec8d3f19624e346724193832634b2192c6a5246e1a0c69b413d9846305c09e8c1a845738d431241678c5e1eb40b3864f0c9a08aa181ca8903c50bee18187fc859f0ab477342c39cca0a62158c16319ea40848cd42ab88da4e52124c38507c640cc124416782ce2f6a14cd449298a189a13ec29904f909261c283df008246a47af902704910a6e68385f319c5094e14e82c302a252a4813825304c10a5606f8233226d09f60b0801b281509c673b829d28aa0982124c3b907c508d64b48cc684572a2439a41618802003a09ecc1f113a298a069c09305f501f6275807c80d310bc23b842f041a10d2012cc17069a2a62007c00f00d20094655800f00d201042248447027a08d2034c5b9001e10ec03491f9206101a6012800f0f3a01a47cf875502c20eb413e800f00d2447c22480d30f3a10140128f9f0eaa)))) (q (q (ReplayFast.packedGroup 6 0x3ffc2ad828482273b3c765857102261f5c3ee8fff10d2170476080ff0ac5044e76780010b8e3b2425e860b1c4203fc07e8ec11d420c8c18e8ed31d7e44942a4803d265618cc7588e7902260954451461b90c618667ff91108c17030c2fbcecb0ae244442f0c7c70baf21d432545d3837e3a3a2e3cecb0ae2000c43188611ffe21642e38ec101f603fc2b18e548b8f3b2c2e38e5526da3b148888e9f1c41171e07b96011c410a165858ec480073b2c07085990a9a395407d82851d8100067658ecf0ae2000472a80f701f603e476082851c423a8476580e100ba218c42f8fff017a000c84345c1850a3b2a000cecb1d9e15c407080d1010e0004741805f03fe222c3f4885f10fe16642a88ec50c9217748a98ecc80033b2c767857101c2034406780011d4203f4aec8e211d8200cc84387d110d20a16ad68ed0810738840198ecb0ae254c2000c0871d963b3c2b880cf0b8202f402e80011c4203fc76080831d920a142e2c2ef05ee0bcc758916b1d7d020e02e8e2101063d622e0cecb01c21f1c42f85990aa215347628ec91eb2149486f8e208b7715ec76445b98fc215fe0f8857d82f63a0a2bdc1bf0c423a3a2b2d02b007a0bbc1798eb1067b0cf475f4563a22238821aec3f106b907a634d81e88a9f3994a2b802e8a8b0a0414a453f8daa1b642c493ea8a732a2477345318b4618aa295cbd7165d0f8e21380ad0c82112c140830707c6509c18b40a985c202a2192c481042e0c9206ad02901a9147ea2381e48a37273c0948b728a2f418c5a68d75137d14462ed85108a272ecc48445119e12214442285fa89f30704084808900c615f4191956b01910eae1d58b2089ef022c88744e381d640b482044db81ce209a15ac50709b60ad415d83ff1d723b447f78f0a89b738ac35a8e28899b1c7c2cd44cb84ca2e8a263c8050341130646e861320a1129e2c5867a892b1e0c3b58c54891f06ac23ac26307073c9c3c143598eea330a144c40d070508d65728145a00a2f0206bd413121e0dc411a80d70c42504c86c814483670a2413c802e828b08d406b941308ea06cc8ee9145282605142a38f5b06b111d611a80d70c361884a09847488f3041c9ac4475a69219d21acc2bb0572064211ac0d7028a0d14a0986ad0d620a5434892db105a1cc48ca87af08ea13e411a8bb3176a04541ac8c2508fe1214108821d1d4911d635692db2826151c06d9195105a237c3ac86b101ae188423a8f7301aa506c0dc83af012111d614a86b1099234345838f7519d10d663a88759296e507206bc0d706b21ab2015ca210055035ea0987571f56035c1fe435986b2504c8924359a8261cc42a3879b0b06189c2da8674829725c421b41458f5a1ce43988a250b0a4b6c35586ad00b20514317862106b22f6a0a2c14b028a09d473241b3836619d2236c0f30b3e089c1a4847e8893018c04685750fc5111e9ff8b2c8883028c174443b8146528a146c255001e0a32211c40723dd0dce37e8372875b0eb437844198816105e9d4936c882b2cfc63f440b8ada152c81b440581ea3ec483082ef0a9226ba201c7f71096179c2bd956526bd100601c9087161603ac75142ab98d60aac61b43ed8c6a225a1f5c58b0fc90fa6763857b1d9d0f962e784e51c310f8e183802f0512256a1ebc757116a24121e9c2cd1e950f2e6a0946f268a34f21dfc7891586345a1dec76b16090d763468aa1054a50bc2c483bd06ba1c5a1dec2a50d1a1de43b08f87285e2f14a7c43bb8eee4af4999868d0ebe0a949828f87077312d433a43b18b46048464943ad8a6e1582035c9b9136a0f7472f806b217d0eae59786df164d0dd6042800f0ef20a941ba955d04e2301c4f88515242a531c29743a994e609ac57243a78f360ef21cdd3010b9d0e5e364802e871718f42b043838c123d421c0c60915810dd63bc82a519ea0e0c712827086db036406d871a86d30c4480e82c086c318ec11c909a86b304044b3434ba09e40fa0d6c1ad08690d0684194e486670a7c9e9432b8cb63792139c445080e09ca192d019099a402a17fd0d529b6004217dc85721790b763e4807483570a540d5826500360b7467e416182c20c5a0d5c00f03560bec64c88ab19210bee0d582fb0c6e099400d82ff0f0e0eec54d93fe85ff006c16e8ae885f7003c0d5826500360eec17d82ff27fe04a43c1876b19010bfe573940715d10bee4d889f506d24ffa0d5c00f05f609940d5801b07764ffc264812105fe1e0c3c3876b0bde175c2e986370eb633cc4608a17211e27f217fc01b0776133c9bd42fb84ca006ca068782835706ac132801b28121e0a176c683212506ae0d58295182a006417d81ab06560bb41b188cd06650bb619282ff0356003c2038333119a42941a283d3054a0d0493e8a5d05da27421a0cb310e5a2c62199c1ab10660bea195cc990bea3242192c2fb064a17d49b58d00864b06ac9b58d1c85ff0dac0d582fb064a0dc419585f5080e4a84534927d04d62d6c17f862c86574b0c549432586e2003c4668ae485f71e1c00d86e5152e500a122c40706c64a820d5c24526fe0a5417d8f7b03550bee12289c126fe3dec00d82fb1e361e1a17fc37129f50916705829506da08ae12284070f620214306822a85f74b0c9ff8a85025226aa176c26b0126394a093c695024d047e206811e8097101c02542cf801e431a02dc04f00b5) (q (ReplayFast.packedGroup 6 0x3dc07d80f91c423b04750805d0cb601fc2aa8ec3093a11f4190845d101e143c101867d122101fe76580031d9e03e4750865b01ee0384741882b10263ffc112400380023b2c12b8ea1022e000c762807f1c42100401c87c70f92200c3ea838f1d1e0204871806f1caa03ec760847d03423b0c085810281030204089438f80063b1412b807f1c4210043e388571d960e1631082fa8103000c762825700fe388420087c710ae3a84765857b05f501fe03f800304ae3a8400080cd01ee395404081bf03863a3c73c811b228601240a9818523a902060018ec51d9603dc72a807f0002095c750811721c61f4c40180810aaa10a474194ef1d1d020607f807f04ae020419d407f8376000c7628ecb00fe388488b811280ff06ec0018ec50002095c75081171d96038407f80f71d8239542a890e30fb21f7440a88691ff23b4c26d908d1d85000e001807f1c410cee7608ea11d8612744ee411783e607c476181038aaa3a0a001c2571d423b2c03681171d0607c40818ecd0cba08943e687d1102a21a49a180031d9215ec1e78e5480073b2c2b6800285cb4094747410384ae3a8408b8e8303e201b402e80011d9603849da8ec70ade040c07d8ec120823ffc8628ebf04ba0b9404680891d923a3c08d801085cb000403682571d424ed4763810301f63b0402e81171d0607c4765856f01c241047ff90c51d7e0b9419d8ec285cb01b412b8ea1276a3b1c08180fb1d823b2c2b7805d09a21f1c112411780da017412b8ea100023b2c07080cd0aaa045c0b48ec3071e0b9473c819b006a4ed48438ec70f8e15bc08180fb00223b04764808d09a10b9600080cd022e05a41c2838f071a155476182571d4205c49718ecd05ca06ec666956e85cb07cc8758eca84af168476280d1019e24b476080cd123e395407e8e211d96095c2a4854d26c63b2212bd1110f921f5401980010eaa1d6c07080cf1b8640ac01e809705de0bcc1428eb103763afc747825700b20b3c17281c112e213941c390731cf1168606880cf125a3b04066891f1caa03f471080010eaa1d6c76580e11b8615442d08e8f222e40ac0e082ef05ee39e4758811100aa389c16784a90d324c7a2d0c0cd019e034448f8e551d9615444968ec101fa3884815828580021d643aa875b019e370c17782f305090bee9b68ec8850b25f475f4225a08238820d1c1bb0137003c0a940018002044a004c5351eb100060d180d10002033c04d8ea1125a3b040048e210b8a40aa110c56d1d91068e0008ecb0a9215342a88ec926c63b1204dc0091c4200cc04d8ecd00023b2c32e93e70f921f343e887d5102a21a47118e8f0346153411041a39d96038404b85990ada16ea004c09b1d9a000476580e101ee03f472a8ea10cba00247628551034615ec764856d05f64db20d1c0f71caa3b2c0048ec50aa2026c76680fd1d42197407f8ec101c2438c3ee8869050a1682004c0091d3e3b1a004c0f71caa021c07e8ea101fe3b0404d8ecd00023b2c07080090a9a3b243108e8f037e07bc0d18ef7034239e408584f8834715bc031865d101a202440188690192203c811834904490026765856f01fa3a8407b8e5501363b34000845f10c621847f888590faa4cac73c81a3001214242e3c5df09f305b474141a381ee395407e85d31d41026e0008ecb01c2026c76385c71caa068c07f80fd1d823a8427c8ec50aa200fc7688725112a218442c87d50ba513e60d180fd1d4203fc76085c71caa3b2c04d8ec70002038402685290c3615242a68ec9096e188427e8e8f0b9607bc73c84f90c5a3b4a30dc1a30b8e395404d8ec7000203f47508ecb0ade038489f86550b3221843ea932b030a39e20d1c0010b8e034404d8ec7020642a475041039caa388401982170c32040c3eb88071026216c1a2911103461f1a2fbc54d08a73a3c110c6211d91068e0438ecb0ade018c07085d30a9a3b243108e8f037e07bc11081a308a6222a2e9c0e1012e3f9c2dd45c781ee03e47108ea120823b2c000809b1d8e03e475080fb1d8215bc07080d10f9e1f4441c88690b8e167c32a8feb05263b0a2e3c0fb1d8217061428eca8a1f113c23e84d1093a242a04dc09b0227044c72a409b81a2000476893b51d8a3b2c070855101363b0407f8e210c361334769850f29aa3b24a64871d1e7d13362b984cc8a1f3b147658551000203846e191310c3a3b242b685990caa44fa04dc001276a3b1476585511b86034476883450e4a17042938e210136143c2b98ec91da6535430e91308b8343c43ff8c7d0d961cd204dcecb01c23b448888725244900060008ecb1d9e196c75080fd02020b22000cecf00023b1c0898e5501363a8407e80838b82020c76445c181fa38840198ecb0ae24bcc76580d10a9215445758ec48137021c0318ecb0ae203840fa809b05861f8c30c8e2101fe0a14760409b8b8e3b2c2b885f71c4203fc7608321063a3b0c75f85c110c221643ea809b1d9212c42a6853a81373b2c07080cf0c5a00f4758825522d64174177842b0ba6026a316c5490aa2449425b8ec48bef07d42fb460b9d92153430d85988b8f3b4c2e38ec102023a840fa80ff0bee38822e3c08700c63b2c19187230bda0b0c4318ea11ffe03f42b142858e4a3b42089c0fb01ee0b22000cecb1d9e15c400085c71d9212f40898e5501ee03ec7108ec1064617047698863224a) (ReplayFast.packedGroup 6 0x4fc10b928a827f01147628157021a0e3a063c0f30695011601c8ecd1d96031c76786570ae204fc75080451d0605b47108b0b0e2a1f440dd886903ba40da022c5710cae17740af80f310e221fc43288170b320114415413f9d96031c767857100723b3432b816b1d0617740ff864902fe21e47108fff161503e60bf8e20818f031c750817f00720ee476540c7899200e403780c71d0605b429a40c780de031c0428e20818f055401c821700ab01b40cc40399d9601bc00085ef030606140b88ea11c423a0c02e83a51d8e148c7628ed116161f1c3e78fff10ae20e402a8ecf070a3a3c04480391d821c9407c8feb1caa3b0c027835512263b4a02acb0b0fa221a43e6881501e6196c2b8882b206e01160dd81dc80732c2c3e488190f8e1fdc01c8ec703e201740798dc30112042c76a8fd50ee6031c05e888b0ae615b47698ec9226612f41e887b9049600bc02a813f1d62077402243d1895e17a2063cb0b0f8e1fdc7ea87d110d21f3440a803903e2000418d80c707a23b0c236865b1d9e161c12c43d18002115c1939351037606fc72a830508e50e960c18ea102e23a0c0f881851c42017476580f30ade16542f38ecf074a015c1e88e8f0112102c40387e3023a3b042148e55037e53ba08ec001023a0c8476989131d8510a60c28e2100ba060c75081711d0607c476580f30b2a179c76783a500ae0f4474780890ade102c3f182c720821f1c3fb8fd5068a07c47fb81bb2bba138a205d0b51c410f467688e2100ba18841078ec9216a0f3e2b7800110c6112418d80df0b163b4c26684f7064615242a68ebf1d82492c72a43a5830a141c297806e870f3d8c7f0425781e6196c201880f1055077600085490aa2179472a406f874a01bc0c18ea080df01bc0ee83871d8a00042a485e51caa077e2a88eca83bb31541c38ec503ba12ac12b41dd874a061471083871d8a00e407590870f9220642f781211f461352037c3a5030a38841e783871d8a06ec765806f222e3952037c1bb03ba074c0ef8e8f17ba02240f78c7d030a03cc710805d00722c2c03787c70f9a11ec40a82230b22222c18d83491d824e1c16343cf874a055c30943a582ae0e9446e8ecc874b3b341c38ec5074a3b2c62a83b90b8e3b1c7a890f08773388458587c710ae4db47648583107e519432943a59d9e1df476683a507723a821d2c16b07490ee61c38ec50cb214447638f591d920ee47108eb31d950ee60b683a59d06177462a4387874a055c76683871d8e13240908ecb18aa177c2ec8e8302d63a8432e85c318750e960c28e2102ae060c75081711d06184c1c38ec71d9616542f38ecf074a31f476887250e3e3b0476983371c650e9641687a70b164a5c4f3438780ae055c6e190b1070e0e3c677868d28561dd446e86f4871f003cab743878266055c02b90b1096a00bc1dc84d2867b015c858810f176612d427e833d0c82074c4109544867b015c858800f22c50b062ee90e71d9d008e01191d4850b2c2c3e888690816068a0abc023050a055c76382c11eb23ed2160d0e923a9055e0118ecd1d960a1462a85df1d0605ac750865d18c1046e88887cd0fa22054434811b0bb6177c7678e8302d63a8432e8e230bee117a08dd1110f9a21143e387f7023617e4764865d0cae3a84767816b0c42055c741428580463e2c011919302863b440118ecb0002139c2e485cd09ba41e42928e551c4203a488887d110d20a14a6a95e51d923b4c2a684cc850b388488887cd108a18a476685b71b86145452182851d9e195c13285fc850b20fc09c41618cba3a82011c607004615240b040239d96172c76285b7030a388401c8b0b0f92206401184d504af3b1c25681a39eb23b220b0c5cb1d8a3b2c2db81a31d8e06147ac8e211d9200e4585854b095a05820d1c5cb1d8a3b2c2db80010956050c0c285e51c42395401c8b0b0aa2058698a87c882af3b54747411b94224442089d2551d05044606282c6820738840448dc30912125c7618ec106424482080c927059103fe19b8585214503f60749567012d03e62a887d710c6224401e8ff905de0bcc758833d1da503de0bb8e82810715cc2b88ed3130a3b3a040c551111901fe76986ef1d9100ce2a68598800701740fa85710f964312000c07f00663a3c0408e55037e07047508e7901fa0404000805505810006000807f00663a3c0408e55038239e408880031242068a040c00300021d6c01986270c661e8c4908e8f00fe06ec07c8ea1037a39e408895152ae60e941c3838902c100ce03f81bb1d96000c76785710002033408d842903723b0c21682011d7e00cc72a80f701f603e47108ec11d423ff432d847d102a1382019c00100fe06ec2148ec3023603340dc842d1d7e000c76782011d9615c407080331d8203fc710805d0c325402019c00100fe06ec08d80cd037210b475f808b08523b0c19380031d9e080476580e10066388407e8ea10cb602040ab40339d96000c76785710066448203fcecb00063b3c03f8e5502063a8407e8e210106195c766811302ee3a0c14294ef04ae3a3a142c619100d095e0808ec101fa388414280708227000c767800103f607fc1008e8f1d063b0c1e8920a8107040c75080fd00fe395400180831d9d040e0018ecf03ea3b2c32d80e1044602060018ecf03ea3b2c32d85710bae203a03fcecb00063b3c2b8800101c2))) (q (ReplayFast.packedGroup 6 0x3c0a986370b9e1d4c3ad86770b0e02143ff405580060152022c0e51d8a000c01f80330002370c0228ecf0cde08243348ecb03ba05fc710810f026639542b984730bca3b4c19c830f1d1255d41cd805a808b011474780031d9a442c7b087cd01f203947628b0b1d9501160728ec5008a3b3c04d817f1c423b2c2b88132813701140018677006501160aa80e5000600fc01986210c3e3b248ef80450332012404d404581ca3b14019865502fe3b2c20c8e20804701140728022808b00fc08d8e5502ae0114741415782ae00cc31c80031d9a039476285070bbe315476585610a5a0e1c747817f0c4219f20abc001007e179472a811b9d96000c76680e51d8a00fc01986550ade077407481330b323884431816d1fe23c1474140e5806618bc76580e51d8e000c766803f000215bc08d886310be3ffc0ad8ec9030a39548888e2102da05fc7418ea10bbe07c40ab41858ab6179208dc0e51d8e046c0c280030ade00cc32a81a31c4203bc2cc85490a66506a0d1c0e51d8e046c0c280031d9a05fc750845f0a920214a0d4185807e003c839415b80063b3401f80330caa3fc47ff8ef90bbe171c7418e2102d6444475083b91ca9046e2db8ec702b63884077822100063b340c2811b1ca9056e2db8ec700063b342b780330caa171c62a85f910d621bc768884b10c656b477c850d1d823b241ff86ef02fe5012072c0031d9a12d40728e210a4a05b40a1ce8305823152072cecb01ca395408785490a9a050a093c71f1da1043e88887d110d21f3440a87c90faa038c01986550b3215c42b9856d1d9e3b4c76486210aca3a3c7608e2301063a82072cecb01ca3884077834b0309039601f84b500ae039401780010bca11cc00180331b8614940bf838f1c4a19dca6b8f6b0b92524c0e58bb7024e40c2072c4b500ae000c766803f006619540008029020a04340878e831d1e07dc0728e5508e61794765814d0582056c4008869030a38840bf88d50cee1404a1e9492830b00fc76580010bca00cc32a80ef030505362928e2101de0e92072c10d1d06043c74781f70112017c25a80031d9a00046e1814d0a4a388476580e3222203943e381bf0fee3a848858ecf0412161c89980df1da60c6c886414d821a3a0c0878e8f03ee04140018ecd00661954160815b0ff63d8440987cd1c463a840bf8562800700cc0eb8003029a061476285cb096a506c31c8f40830b3b2c0a681d7030a3884099856d0345000e0198001007e179431c81d7000617fc2e58e30800700cc000803f0bca18e40eb80030ac2013e3068f588007000c02781d7096a148c7558cee800700cc000803f0bca18e423981851c42370c7fb830903be0c3c7608ebf1d9e19cc70d8ecb00063a820ebc033030a388432a8ec7029a3b2c2b780ef02663b142e581d70a921664110c40b10c5077e333866b061d075e0998ec501de00fc0198655000241e4a0d8e55096e182a0a6c60d006504ce01f80330caa0774585904f206d00fe0998ec51d9600fc72a81d71d42074c74781ef006619540dd80f30446204c7ff8b0b1c42204440294ef09f1050e46f8ec8826700fc72a81d71d42074c74781ef037600cc32a8ecb01e6088c4098fff044a3b2c0998ec70ade00fc72a81d71d4200cc32a81bb01e606140a68ecc826700fc72a81d7009e00cc25a81df1c42061429286772926050c09988212161077e01f8e5503ae3a840e98e8f03de00cc32a81bb1d9603cc82141838a92156c1108598807f00cc0dd8655007e38840c18ea11d96057e071911102be1f34767881518cd073675f85af1d81060e01f81bb039a3a3c1aa80e51c4104fe0fb87f71006222c7ea92290636116c1d9840f08de3b0a072c1f722221f1c40194ee807f060c7658033007e3b1407281851d9a023c31d81bb0caa085c33f879d03ce04fc763856f029b13e40f8882b0bbe055c407413f8a4a050c19e403f806600fc072c0e5027d00fe0a68e830376077c01f806f02da38820a6c033007e06ec32a81df012e1f6440a882b027f08e4750406fa222038c88a4045821a003cab940398636037a019c0391d9a01140378ecb00661974750817f0a650116765803300723b3432e8ea1027e0f447674033808a3b14765806f006605ac741814d0ade3b1c29280830591053609f8ecf006600e4766814d0bbe3b1c1e8c587107d0536019813f1d9e00046e1814d1d8e0f440fe81f71d863a3c0e689b70c2e12220a6c13f1d9e08240228ec500ae3b2c0378001096a14942c38e2101de037c18d92551d1e043c0e69139136e053401743d180723b347658f6502ae1f1c1e895b31c410f460bf803380de0214019415790961fdc284801502b500ce7658ea101e604fc76780451d8a38840ab83b91caa44440af87d110d215ec764856d00650ee607980010bca0e962a4855b1d9215b487641579c423b2c750813f1d9e06ec0af81571ca9057e07991110f921f343ea8815245a388c22941578376388401c8ecd1d96074c74781ef21d504fe01c8ecd1d9604fc0dd81571d0605b471083a502be3a821d2c15706ab05ac741415f83ea43aa0abcecb0ae200e4766865706aa38840af815686ab04fc0dd8ecb008a3b1403785251d8e095c0c1c17f1d4104fe765857100723b3432b813f1d4205ac741815f02ae03e20afc5dd03fe21d4324415781de421209fc03900de) (q (ReplayFast.packedGroup 6 0xec764854d012e1f5c3f7812f002a000c73c803b1d963b34764854d00de388402685b701d2025c3ee88690ada023c2cc86570be23b3c6448ec7096a1494a4984fd1ea24a0c49d40819d9603a40018e790076020471080e51d9242dc91640e58102388400a8ecb01d2000c047810d1d8e00143e387f7100604cc75080e51d9e4d7c07b40e5800603a404780e5000904ce76580031cf203e4767810f8c423bdc74740818bde00542648ecb01d2000c73c804d0a52062c750817b1d060204763856f021e3b2425b813303e200ec87c8c4f0a924d52099c0d71d9603a432d8ecf0b06188474781330b2631f2099c05f000639e401d8001012e3f7c0cf831b04b23b0a087c0e90076153404b90ef0fae1fec82d85e30b7d020600a818b1d4205ec74181f11d96000c73c93b51d9e043432d8ec90a9a43e200acecb1d8a438c3e988570fae1fbc88b8e21000639e401d80151d9a0204096810f1d8e149c7ac82fa821f438c3eb88471fe21f4c2a8808700c6043c25586c309ae1ed4093c26727b102060018e79020e15f200ad0e30fae1fbc07485bd21a2005404040d79d9603a40018e790076035c76681271d8a16f487180810fae005415441278e3a3b2c0018e790076049c764854d0ada03f2093c127096a035c766871d1d96000c73c803b02663b3c32b857101fa55a42a48e21009a14949ad4133824e035c7668ecb02663a8432e815f1c4204e62928f588267049c00083c10266388429291cd23a104ce88880e58c420394747412781ae3b3438e8ecb01d2000c73c803b1d8e15bc07e85490a9a3b2425b81271d423eac7658ec70ade3b3438e8ecf0cae55a42cf8e2110be100c0b98e82824f15bc0018e79007603f42a68ec901d219748118865102a088c71181f51d1e04463108ece821f15bc08840d7821e1c7476580e9000639e401d80d71d8e149c7ac8ec90a9a15b404b87d30fba215c434859d024e062c9da8ea10cb63b3a093c5271eb23b24765936d1d89046e0c58ea081af1c7476580031cf200ec2b780d71d8a04462a880fc81af3b2c2b7871d000639e401d80d71d92153407e40d7821e05ec741818b1d4214a402684b71d9615bc38e80031cf200ec07e82570a923b3c27f84fd0b06187406b8c930525043e38e8ecb000639e401d8e21222e3b14888806f0f8e1f442a6880310d23b240868ec7021e3b3c3108e8f1dee0394750410fa06a100c07b8ea0821b148c7ac40f9800639e40e1865b02bd03c604380031cf2000408381ff1fca526418d87f912ce1f549958ea081cb000c73c81c102121f1c3e488030faa06840018e79038200040fd81f91d9e3b0c2c18933124e073204dc33706863b0476180f12119016e08385e7267a4d7a022c0231d8e3b4462a804500aa3b3c2c583ff0dae31ca02ac5db0bce15f476640459d9615bc7688001008a1c7438f87251da63b0419b81d101bd011602284b7097619547658c7d0f5a015427d85490c72122c0f185970ace062c1b38a8910ca213c75081ed102a06ec079822280ab1ce415d86ac808b3b4402686551d96140427e86990a92011402a859710c6221400c86ea80ab013476880011d961c7c3928ed31d820cdc15d80df1d560db2022c04d09fa3b44765804518fa1c7c3928ed31d820aec7558710808b18e43d687310916062c25340239d96008c25a80450a4a2984a118ed31da247e400c871f1a85011601184b50caa3b2c0018e791c4200d407780450a32036c2b58ed125e20122027c1272ad101167658e2101de000c73c80350caa000429190871da21f1c3e687d10fee20544348045009215ac2b980df1efa3b4a024c0010b3e56b438f8ec1057e3b4a022cecd0caa000c73c80331d9e19dc7a482051d0500ce0018e79042608241078e831d423a3c0de882a8047195476580031cf23b14011803303da01147108b0b01de1f3440a80490ae23b3c336820f1d423a3c0de822280933b447658e2116161f444348655206e56b42a485511d82044472a404583da3b1432a8ecb000639e42938f591d9202342b6854b03163a840bd80f321f23a0c72a805f246206ec4158fc91022205c42c8869090e1674380871d03a23b4a019c0231d8a195476580330cda3b3c2b8804503163882022cb0b08321f44764886920e240da019c0231d8a19547658ea10066149c7ac857d1d8a3b2c764854b0ada02340798655000639e4000805f03e243e472a9231037620ac7e48811102e0c6c42c886901be121c2ce85890e023b4a019ce210832013c7644023800639e476280431d963b342de80231d06041c0228ea10cee07c438281bd00663a3a022d3e300463a0c7628ecb1d9a000c73c85bd1eb230e476485dd0a963b3c61386690ac1008e01181731d8a3b2c32a8e21007f14d414240239d8a3b2c76680031cf216f40218677004618ec33f879d03ca00ce31092ef1d91008e33b8ea11d8a3b340018e790b7a066c01193e313c5008e0018e790002070c0de8e551d1e011c058862f0c421582001c001007e000c0728ec500463b1c0198e83021a3b2c0ee91d502da388408781331caa15c42b684732ae63b3c764816b097a09dc09c40339d9600cc710804500463b1c0728ec51b8604cc2b991331da500ce022808500463b1c019800302fe19dc2c390fa808b05540118ec701ca000c01f80331b86011402a8e210092) (ReplayFast.packedGroup 6 0x156c0588583263500362ad8aea80173b2c000855b134a014c05884b709fa3a0434c85b7000639e40058e21006a06ec17780ef210e1f247df87c1025e041400981b304de3ac2005c0530002156c05889a5001212dc29484fd1d02180c304943d01aa0a0c3c28eca8013000c01f8e55001a011c00b80091d8a156c29280fc801300840dd800b1d1e002476781fb000639e40848ecd099216f491a8ecb0cae1c1475082391995008600b803f1caa003402380091d9e002c7478ecd000639e400080b10ab643dc7658ec50cae16f401085f90bfa17743be80231d0600ac0b981bd1d4100860018e79021221b44358fbf0fee43447a481bd1d0605cc7504017807e3954006804700123b3c76680031cf2000476385db002e02c42a4855b1d963b147f08b0312a9005e0048ecf1d9a3b1c2ed83e9000639e40058e8f021206ec765865709d100360048ecf0a6e00ec7654009800639e401f8e551d9a00342a4855b1d963b1400b8e2116161f2440c895500123b1a00bc00d007e395400b80ad000639e4766855b1d8a16f4021854900163a3c08480211d62009c86887f510923b4434f84d8804f000c73c81bd1d4208240018e79037a3a847588ecd1d8a16f487b80011da21ac48a0869f0032334a010c00d007e395400b80ad000639e4765855d00163a3c0008dc31fee0c3c7608ed10e4a00840de8ea1078219bc7a2836b012d0086760803f1caa00347658ed10e4a005c05680031cf23b342ad8ec50b7a43dc0008027140a3a840f1836b1e8a0f0200bc0031cf23b3401f8e55001a156c76285bd00863b2c87b854900163a3c0848001004202bc0dd90d1004e1fac3f987f50fe23a844148803107221243e683c109b21354585831b0d32005c710803905760a347608ebf1da203d416b872509020d5a01cc003007e3954006855b21ee3b140008e7900163a3c08485491d96008405781bb1d9a434402185bd0fea212426c8eb10d3e3b42010c0031cf23b342de8043008e01447108eb116161f2440c8fbf09b204c413590a514cd003600680211f5500369b18ec5000639e40058e8f021200fc72a8ecd000202c40dd90d10fd6200c0138ea1034202e40fb87ed0019009e0018e791d9a002c747810903de1c14765400d9d0605cc710400b82223b2c01f8e551d9a14dc0018e790cae009c03f81cf1d4207d402d80f30446204c40788170ff621bc4348f491d06082c0058ec50ab640d40248546801703cc32b81f50446205c434881310de1fbc4078537000639e400090d1206a002c0068049007202f203fc027007e395429b8ecb00763b340018e79228e156c76290f70b7a02144f14027807e395429b8ecb0076011c76686570ae2000c73c80010376451c2a4855b1d8a010c2de807f0b32218c7f887fb108e21bc7848f4909aa17f47638e83095209942c09145004e25dc51e407f9d963b3429b803b000639e432b857101e63a840b98e830bba04ea01dce2101de00ea02dc659000639e425484b7097a3b1476385bd0bb602ea01fc0031cf200fc0378ea0807f000c73c803f1d1e070400a403f8a6e016c01f811080b7016c09c8ec50b023b340018e791d9600542a881c11d1e05cc741811101d215c42ee80f080b73b1c76680031cf23b2c00a81c11d1e05cc74186211d9e195c2b781ff00b501c60018e7900df070c00a403f9c42038c01dcecd1d92000c73c8e21006a3b2c32b8571210e55a43e387cd10962114024803b1d8a3c2401f8ec68093212c32b8ec90b0216147638ed30bb61c7c90f86bd0f0617ea01dcecd1d96195c7108571000639e401a90870fa221a42cc85490f8e1fdc7a48e830f9a211402e8001238600ec06f831b20de3a3c08a804909f646647ac8c451d8e0a542ed85fa809338847668ecb000639e401a90870f8e1fdc7a48e8300761f4443486570ae214cc0248ed08077000c73c820504160b94750401581ca0b24072807105de388400a807f00b2000c73c808102123a3c0838e830016041406b8ecb01d200ec000806f222215347ff8ec91302188412a8ecf1d7e15c407c8ea101fe16347698ec3040213da072c07f01ae3b2c76882bb1d821c9404bc08518f901fe0018e790102041c74181091d1e082c06b8ecb011e000475882c7012e0bbc34e82f71d820cc41bb847b010a3b440018e7902f605cc7668ea10cba31f4114871f0a9a01fa04bced1058e3ac40018e790102041c741801301ae3b2c074803b012a1f5c40d886f04da09bc092808502f63b3463e86e502e605842fe407180e23882040c015000639e401d808101ca12dc04b8e2100de44442a487c91f7e04bc2db8113058e016429984fc8227000c73c803b01ca025c710907100dd025e00a80e50272025a07ec4b726b5025e765801501023b3407280031cf200ec76380970a9203f409787f510e64d8c76785db0cae17e207ec0970a923b1c00a80811d9a039425b80fd0bb63eac76740fd9d9603a404080e5002a12dc763856f012e152407e8ed102261c7c8928ed282273b2c763856f01023b34074859f10c621bc00c85fa81fb3b34000865d0cae17c47508ecf0782188418d8e8f02e6044a04bcecb1d8e15bc0408ecd01ca03a40018e790076000404b80fd0fae1f747f887ef10d204bc2cc845f0cae17c47508ecf0a1a0f04768872507fe0cdc76040e581023b2c07480031cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x222c40790dd1d95009e01380711ca900ee02e803a804f0034761832f03e60024764808d000639e40138e2100ba00d47ec403b9f5e4f9a013c0271d8a0034761832f00163b34767802b1d8e018c76581f300123b24046800101e61974a7e8fc910d200e60dd818320f100ae29290e8804f002c76680091d92000c73c85bd0046152c765402380123b2425680031cf2010c976401781e63b2a006c00b1d9a3b3c0048ec9000639e40008ecb00e203cc32e8e5512263b4c0068e21006a10649f395691d8a1f1c3e8872300a620a44348ec1030602cc92580c505de3afc758824f05b100360058ecd1d96000476780711caa244c76980f30cba003476380091d9212c4768871f241a3fc44319022801b00044898ed3042a00247648587001a037c495831b066a3afc76085ed0e46219c158887d1d8a1c1c25a852521f90036004800101ce085449592ae8017000c73c8ecf004e388401a80eb210e1f4443487c710061fdc7ff802300123b240058ec70aea018c0468ecb00e23954029800d1d06041c0f881591116005c10782151d1e3b0c22d90aa801b3b3c01180711caa014c765800d18aa002c76380091d9215d425880031cf2009c710803501d6421c3e3884b0a161dbc3e888691ffe018c2f7808d1b86084c00b81ef022e07cc7478ec3022a482c1ec90af005e092c2d587b4802f002476485750962212c2858063011a0004445831b023a037c760858b1da613dc3818ebf002e166a013c023001a002c76380031cf20004036857f1d9601c472a8039005606ec0de90791d1e152410780091d92194c2c58fe7004e0d0201cc603008900ae0388e551d9603cc00680230afe013403680091d92002c76384b10aea018c10b808d00563a3c10780390b163b4c01d8ec1056a3b44a728ff1079d00ee1918723080900e6079806d00123b24258857500c6023400080df06361f843f480c91f92216442a88150a76142c04d8593056a1014760402b800205ec0268003033a00ac83c80b3079a02d439d8f730a2500ae76580031cf23a0c083806d00123b242ba80630a92157c0158039004e039c761833b1f9e36cc75f4039a9ca131c426402b8a920674765806d00123b24258808d000650c40f28445087e00ac76980271fe60c6c19482e91d7d00ae0738ec307ba1eda013c0091d9212c4031808d1da60ad42768ec080470024764800b1d8e15d42588ec5004221843e480230a16018c10b808d1d96100407994c91c4216e438e86b306361c0c8e98ed280472134010c0091d920084765400d801a0024764800b1d8e12c42ba8063000639e400085291d96388476880f3006a421c20587c7100e212c3fb850b07fe244c76181f32a023afc744820f04263a3c7418109037a42ac9a88f2302b100360058ec500123b24765854b01e63b1c768852f001a3a3c1078013082e2252010c85926d9004e00087250e3e3b044208ed2801b00247648ecb0a9603cc0018e79008612c42ba8063011a000408481bd002a3954009911b099a00347608ed31d620cdc48993131d86210c7e787b51d7e092c18282e6802706f40f78109098e2182006c0091d92446c15d8ec080170024764808d000639e49da8ec5008612b476580f30ada152c00585271c423b44585931f0f8e1f4434f880310ae21a4758838522363a3c7608301021207bc85590390a0a0b5475f400b80064ed42c38519097e002cafd80228017161c28c84bf21e20024006800b10b9003600193b511e6184a005c79b252d00260018e79001a3a84004806f1ca900260108ecb001a3a840098ecf0cb615c40058ec701e615240048f590b32149c0638e208027002c763800d1d42002400180271cf1002e0068ea100423b2c2a480031cf2002c76280391d1e022408481ef037a00ec01f80130056000418d80df042a3b0c19383211d820c1403982e6807f000c73c800d1d4200e474781bd03de0424044801300560084765855d0a92002c7628001254a079421f803b0636037c10a8ec3065e0c9c79b8ed2807715bc255806301e6010c44587e320c23f343f588431fe204b426b81270d8500e6310801380423b2c0058ec50ade003475080f30a923b3c32d859910c6031c7f880131c4100ae2a08020804f3d6431085271d1e40947104021804e38844d791470042003400186210c6a0f32013cecb00163b14010800d1d42000c73c8b0b0f8e200c0874021801a3a8476580f300163b14767857103ea196c01082230376451c71085e1161500860058ec50012204c7ff8b0b1c4200841488ec68043002c76288131ffe2c2c7108ff11d9e004e02a8fe0801b002c762800900023b2c0068e2100ba03bc58587c7100600440098ec70b0205dc741802101be0f044b381ed040e3b3c74792671d8615c4837845b034900860048ecb001a004c763858102ee3a0c0058ec51c422c2c7ff80d91d963884077805d0002040476181fd0592020c49795011d7d004e004801301ed005e2a4924a802715bc004801100163b140068e2116161f1c3fb8fff01de0174000935f1d9e18841e08e8f063602240fb87e28023000c73c810701ed00360c58008801700240018e79001639540868ec71d96005407481c303823a84747818b1c4200143e381771d06100c088400b896e00242ad8053001600343038502801b00042ad89a5060e004400680530002) (q (ReplayFast.packedGroup 6 0xba015c0230a86150421e8029003a0e545da94ad124a1ce43d682928047008c31993490c4a16cc9a780ab072d009e21e8315063215a41708c448047003c0484021909e0b2419982ca802f2e8c36f8b96802b10e416f84630865004e0ce844f25f90046320844b015a07a424d400d96360eaa005c0ed241e00dc83440099a7a523c7768ef08007033c19b9150800300040018e7900123b240058ea1001a00547108035002e3b1425a8ecb01de421c3e48fbf002215242a68e55134a3cc40dd81db00a63c047478109025e16dc28183070a9d004600a8e21000639e401a8ecb01de421c3e8886900123b242b68ed100223b340058ea10b32166c32b8ecf0412004a00bc0031cf20054710803500420b72008c011002a388400680091d92148c76580171d89004676580091d9200447628015002e3882008c0031cf200547108035001a12d428c8a611d9615ac2c38ed31d9e00447668657009d004600684b50a322984677800b1d4200440bb800d0b0e3b3c00a8e211d9603bc769856b0d66000c73c803500123b240468e8303fe009c0118ec1064640e2013c0151c4203bc76980091d92023475f92af06524b9c43e870a804700342c38ecf1d0607fc00a8e2101de3b4c06d80dd00ba002c75080091d9202340018e7900461f1c7ff87f710063f1423c8ec30766124480a846f0d763a3a011c0151c4203bc001932d1cf10056006800b1d4200547668023096a14940b98142804700547668ecb00123b240018e791d8a010c2de92ee802b002c08d400d9d963b1c006800b1d4200540b98e2100123b240018e79006a03bc84387c710ae008c76280271caa3cc42a48fe6804f3b1c0048ec90a9a3f9a00ac0271c4206ec01580151caa3b2c02980231d8900ae0138e2100163a8411c800b1d420034102802b001a04640018e79006a06ec0058ea100123b2476384b100c6023400a8e55039e3a3c765810901de008c8438ec50f8e12e43da824b005d00ae0dd800b1d4200541f681cf1ca9009e0058ea102e60036763800b1d423a0c013800d0bbe062c766400d801a3a0c0048ec91d8e00ac77c403388563fa2015c0031cf2041c0048ec9096215d4000884d10a221647b0853d02ba4d7c76a895d07663b3c7478ec31226405495740279c4200340018e79006a00247648ec71d9603bc84387c710ae3f9a011c0091d92005e58587c710ae4db2006ce831d9615240018e79020e00247648ec70962018c0058ea1011a00042a6854b1caa3b140298f31134a3c040dd81db1d1e07dc00680ef01ea3884760818b060a0c347668ebf1d62177c7b2824f0f7d00360fb80031cf2041c00684c70ff100360fb80031cf2041c0048ec91d8e15d4031800b1d420234a4c935f0bbe3b3c76682090316388401a9087020604fc3e3400b8002002c0fa8ecb00e203cc32d8e5500463b14013854920f206ec1118813002e01c472a80231d8a0004013854900a602cc00684b509fe50f46774027801a002c765865b0c86085c013805f00ba3a0c710817b0cee248a013c00b1d96002476482b700e239540118ec5001a002c765865b01e60024764857703ea009c741802b002e275c769832306523b0475f803926961c740dd859d1cfe088a00bcec700123b242588fff1fe23b2c07980031cf2191400b932d1c4100ae0388e5500463b14029800b1d96196c07981f50c86002476480031cf2000440988630446089c7a781bb037a0d24057915b1d1e3b04182830d022a0a3c9808624804f01c472a80231d8a002c765865b01e607d40158ec100661c7401c8ed3004e1fec4098223044e06ec9a5832708fd009e0018e79020e008c762800d004e002a01cc31b00e239540118ec500a600046e1832f06523b0c75f924b060a157c73083768067000c73c810700463b140058ecb0cb603cc0048ec90aee07d42ce886310ca1fec40a81591e924d7c11383b31d9a3b1c23d845722a600b4761402b800639e408380231d8a00340058ecb0cb603cc0048ec90aee07d404682a11da617042ce88630ff6009e9af89d71d8d008e00680711caa002c765865b00123b242bb81f5000639e4256854b083238840078043099203cc2cc886310ca211c40a84d5044604a40dd923115b100360058ecb0cb603cc0048ec90aee000c73c80231d8e00347628043095a152c20c85991c42218c293884712a23b32006c0231d8e01c472a800b1d96196c0fa80031cf200042928e21001a053483d402380e239540058ecb0cb603cc0fa80091d92000425880271d8a008c76685db0c8a21447f8881510c600e486e402780123b24258800b1d96196c07985770a9610642cc8e2110c6005c7f88644804701c472a800b1d96196c07981f5000214a4205881310c600e4111401780aa002a006c03527ce40049a1400b80123b24005856d1d95002e0138ed3001a3b0c0f9800b1d9a3b3c0048ec9011a000c73c8001002e388401a80eb27ce00ec3e68327102a3a24019865d1d95005e0138ed3001a3b0c0058ecf042e000c0008017004600fc19380451d11008e0058ecd1d9e002476480031cf2018c7638ecb00563b142de854b004501161098194807f3b3c0138ed30b16003476181f300163b340048ec9011a000c73c80010fce20e40388e55008e00fc0dd81bd015e3a3c177820f01be0cdc41a8ec0807f07cc0048ec9011a) (ReplayFast.packedGroup 6 0x18e10d8265001e00640318121088e01a40318121001e0064036927504c61e0c9ff804d20cd01b603680630242003c00c878327fe0ef2036c0630242003c00c829504c601b41c18b0c80db17d41d18b1880d3018c090800f00324ffc0cb405f8032017a031c00f0032018c03485f518aa425c0d5826300da0e0c5969275160901b600c878307064f84833406980c6003c00c8b19091e17bc00c832d21ee4d1c3c584c9259231aa031c5ef11ad017e23a829480b7003c598405984c6013202bc63f0cc6197c10b85ef03d648d4047870880a70fcc1ba404d87ee09c2021c391200500c66358b5b00be016402d86b100623e94279827e8063010c1778a2d00b61ab43ab86b1126e0fe41dd876d0e222b042f7879b0eee20dc1cc8031003a3dcc1f1804d1b22115444b404d8086016c3588837126e0fe456085ef07761db438886ad05de00c40b1851c806313245d9895b0062014c02b804d1cd238ac78180051ad204aa021ca2d00b61ab4358893707f21e741dd87890eee0fd441b8399014626f4235806300862eccab7895b009a09241638f4307aa0642031c0431f49016e49b83f9145a1e7463e83f50eee0a044de844f17ea48cc539405980b60fd4516879d07f2016463e8bf5077631cc1c08bc106fa1e246238c791e963f441cf900505a627cc090826314e622f43588253062d017e63f801b0929016e63f8bc1200a098c14a405980b2098c0a24059926e0a5463f40558f123e141b388b880a3323c26486f90745013e1fc83ba80933eec393854b0d41011e1358a1c80770d8c221847b07ea36348fe8d6b174211841f882e1093e129424e8c770f6200ec0238019054e09f2023c71105de31c475d8ee91de606dc19084671c56021403c84c1008b2ecc356403b839e1c442d68629007606ac3c28c711e0500eea0788d4800b038c9118004804f229c9904023a0ee457a004c7ad0c5e002433d864f07b62b82010c51b1579002601d800900421eb4011873906023e1400786711c5a0dc4226838d055a17bc013860d18661d9c3c98c7e8077008c3d6866d1b1100263d6873900420ab41b882b90e622894013876104ca00ec8d8822f047a489c2c4870d001100ee0118021001e009c13182650c06183428b8ae280471eb401140278f5a183c011cacf1f3900863d680210c1e4722010c7ad0e62008c119824300423e740c5818d02ee180c7ce85ef052a52cc99987ad0e720b1c3588661289e38b41e284c9084214c42df8ce880471eb456740218ce219a47ce401f8046009c3ce800f0076011400f838d135200843108090804318cc0108560808b009c01187ad01460084319803b008e416401387ad0076008c3ce8043008a003c05183bf0f3a1eb404886210f4e1ebc132801f13520de429b8d27009e113c21982cd04ca34d48ae8048809f099451f8f8f1849011e04f85688077003c01080270076096a022c00f004223cc0a3802100760e2a010c633008a008402985668043011c31980270f3a011400780230f5a028c02183bf0f5e4d3c82c80fb019e1cd49758021009e0e4c1fb8068809f008c02280270f5a028c31990590f3a010c0688e6510ba0a3a023c0270f3a01143d6802300860efc0518f79008e0a34319934f20b2213c07d82c4808f3de400f8059009a4ee2022c00f0046009c3ce87af0a8200ec048801f00b2013431089a9071a011490c8432808b085423b8a8929e5010e01485208077009c3d6879d012215042a186210526257a013c023004e00ec31981b1087e1e943a78f708077013c02a861d004e008c3198043008a18842a0805b00761e9402382cf00a2016441d405b84aa2a5202ac02300a9013e01186330086024486040458c6601149a483be808b008c0138275152a0a1c7328427004e0a1c3198e2d12e20efc0db9155086e15040224027804618cc01387610d5a2b0c3ab87590ea21a4454a8135036e4d248aa84370a820854570402b8f4a1d3c21740278056008c013804f00ab18cc860404f836200eca60402b804e18cc02185410122188401d87a50056011e0488755086e011610a8538805718cc01380430122188401d87a50196150c2a08537004600ac5678539042a084c1f3843702961d641ca8ee7008e13ac27a956f009a0112023c7310df60de413282130c8618cc2b4884f146623cc023807d0a5e17bc28393a500923eec378926319f5012651b8b2d1fa23382023c759008b4c0c547403b8f421d3c21a402b8a82279a013c633004e00ec01540438eca4c3201dc4250c421e943b280908057009c2a185410c6600ac01d8651060500ee01180270c66150c015861d152a09747bc8541059a1cc44f386fb112e0a4ca5682130f42546c92e82650eea35049e28d3480570ff4048874d2619009e9a786330046009c0659059004e18cc3d280fb1dcd009e9a7874d275a008c319905f20b1008e319843d0046009c0f0802b06ce00ec18c8311014a3a2439b403b804e18cc21e802b0f4a008c01d8309269d00ee1b3874f087a0c5490b80a512261cca015c0270c661eb49a78023007602ac015861f10b900ee1b3803a807f3094693821d147d00eea2f8022805710f48aa875b1c723992013c023087a18cc31085410056009c01d87a4804f10f43a78367295a4bec21a892b014a009a01dc3670056150c7128039887a0c6418580ab05c2))) (q (ReplayFast.packedGroup 6 0x13342018ded0b1637a2043c7610eca531c330407f81b61e7c3a587490e9a145436c8bff0b160f14312407b880e1e7c3d087990e9a27c411884a1052601ae106862680af1c446388dec809f1d7c3888c711c11010e1598dea806302e4717805700620e0405c403180ae02e41fc80b900d6015c027806b0d32015c00783b3008600c456e406b808631cc03580b901563d442f7807b00fe332a03dc0b900ae01ac03d80ab054a3d442f78a2d0f363db45fa8c4702521b8203dc06b001e02e420485ef00864e8c56e807f187d01ae02180b90ebe01ac3d593a3053a27aa035cc6b00ae02e4007804318e627cc51682a51ea218d43ce8f6d00d605c40bb817b052e07acaae82c7061a02ea02bc0b900f64e8c5fa800f0172015c63e835900f5015e5728b5b06f60e7403d8ae5010e27cc02b80bd18d62d6c47083a880af2b9403d8c61010e27cc05e8c6b16b60dec05c8c370b260e7493d82630752048422594591782015c15584fb081a3bd202bc44b00ae190c9ba40bd96b60dec9f7807a810f2d6c1bd80b91fa20a24623407b808631ca031c637010d010e0318b5b0ee2010c63c868b001e2b9405c93690b462cdc62385a518a9010e4f9806316b6010c635807b18fa02e40078ae527f2047c623407b98f201ec35986df23c64e141b992bb009213243d185370ac230da021c0ab18f202e40218c7d0d661db4388806316b61dc44f9868b06f649ec37987471fa2048416685a3188e4aec9a386010a6e30dc630840d0b261da2031c3b3001e2b940188c790d1601ec35980b9126e31f4031876d23c60dcc02484c90f460eb461b407b817202f40218c7d00f629cc1a680c716b603144f9937d24dd031e34c83b3001e00c457240bd98d602e40558a73019224dc05e40ab801e2b9203dcbf5015601ec57240ab97ea29cc06380b9019231ac01880ab2529032603182ec818f02e43d58fac818b02e440e8e2f18c102f650c8b5a80931a1402440bb875208d205cc05f18fd02d6170827904d102c680282632a9e4ccc69e4033801e00ca057cd090dbe33ea056cc0d13be47d2048d3f9143d01565ef826b158d010e49b8e41001e1e9c9d287510d5a098c572906316b500ce02a802d806610f401694ad287a0d9ca2f843d02cd00ce3ac8908805b2424016801f094500b6016868f060e0af44c1402d95f602b421e80910f361e9c79d872f005a151463f402d8eae0dac01680d1060e393468882810d620c445fd8033008641e2056c757012202b43cd8624815b1a3421e87590c9a4682055c751136501ce1bc843680cf01cc03340a580e6080a04fc0730585026e03984ec812f01cc92c408f80e6222a046c0731fc5022e0398fb081131a34355868d0fbe1de49998bfd09be13c44bb917f0d1a1d84291867502323e9a043c3d707ca1742041c58b107d020604082f505ee3732040cdb505e636da03fcfd10e8a4ff2008c121002100ee140803a80e701cc02fc01900be1e1a039c07301062472039c08f011201cc0469161118901ce043808b22ee0234007808100fe01cc58c407f80fe1034046808f013625ac04b811f274e3e7c50c8ccb0bde1d446b4941512c9026e8b0808e812f25ac49b88f4811b38bc03f4089811e020c48e916112e60234483843d011201fa047c081118502369e0800f11d10226317944080ff020c48c8081117e022404381c922c204844b792b5129245d403f40819332020c7178081013e028a040c09707f2026c04b8081011202340438e631d3607540e983ef011d026e04b87770102027c04680870116026c22780a507f2398c76b81cf1e6a3aa41ef847d04ba529477240a581120234052409b8112023404d80a587f63a6a04dc08d0116026ca2583f91dad026e04683fb1ddd025e483891d01123a9c47e408f91fe4f044674081813e0204310891d1196023c043808b126e45dc4c9408f920e247423888fd08a202242068e9881030204044808b0836241a040c08f015a025c0ea81d3123a241c22888fd07de020204bc0a50155023e056809f0ebe021c79a8f372896110406c81af0c463fd43bb877502d253544c3808f0136025c0558e570d7e39aa055c91d120e114447e40979cda39c472785e717a5023e04f844105d6097c31a80cf0876023404581d503a6001c5ee80970d5e023c8ae80aa815b027c0568f37013e02c40578731132502c63d38993015f232c8df891c815b02240458e9712e602240458e511d261d7c32d86571d1a3a540ec808901161e3474840a5810e022c1fd8e5a813f027c1f180a481570224045890322da2cb2052c08d011625fc8ae898c813f25cc31a8e45011a021c4c991651261026e72c8e750d7e39ba04bd4a305d60e241d7408f810e022c463891522ee25e2041c9990106003c20487ab0ebe023c14e86111161023e21c87ab2a1a023c24c894e811f102430888d28107003c4838081a78223a203fc00f11c501f66c58d850e46363a03ccb2115fe2bc41684073a2c222a2038c9fb17ee087464b406fa78a3502017c02f12e2545a036c5b11a1901a6232843080cf0184a7340638dbe31f202fc26500be018c00c86a300d20a541318383161a0524145827b00cd01a602f80630bde00646838cfd259249d42648263240a3d5c09093ff1619017e351800f00be006414d8f1b0dc632fc96485bd27fd017e007805f1e35) (q (ReplayFast.packedGroup 6 0x19a03ac03100061d8c66585fd00e901ae0018d51001637040358763002e1d943af80210006540c81f87cd102a1e7c3cc8dd3080e277c23f935308b2364c242817d02ea088c33f8129163101d63068dda80d71d7c3b28763000635440058dc12a06010c6ed8dd302fa101c6c989df26a611fa02bc7610ebe1d8c5068cd2807b00dc00b80031bb235440058dc12a0600c43cc836104e61d7c0dd903f0f9a205401e8c11171a11fc22c8223090900f60018dd3037600d481f87c91f7e00f46c99353020e04bc0218ddb031a369c23f9350808717c44ac403d800605f40ba8ddb0cba369a01bc265002f000c1fb8dd2801b17cc4ac400b8016000c3b0875f0eca005c6ec8e01001a006402b8081006e09ac1788d311b9e0d3479083f1182d00de001800b002e380402b82af0f4201ac01e8310802f002c0218057006e00f43b0875f0eca01d400680191a7a01ec1fb9063002d01ee00c87650ec21d7c006800304d634c4392871f0e22377a03ac0031bba36fc1788dd0806f015c0058037007b0fdc79040378006002c3d08043062201ac6ee8dd1063a00f46df8037262e1c8c3888e0880d71d843af8019154d015e02180030595010e00582af1bd61d7c00c8056807b00f41578d52807b002c6b180190ebe1d840018d511aba1c94698898f0eca003407a87a10596353403a92d704d60c641888cbd1e42356c1e183c90ada35546a4832103fa022a005c03d1ac6000c0058043007a1acc3d08e01010e38243678df700f637ac157806a810f0a9404a400b854a010c01e808700161b3c7008e09012b02546df82af1bd5025601b875f0eca1c8c59883230ec21d8c98b882504d61f446988cd110d22e949bc85ec8017000c0439503053e010c01e86b30ec21d947008df717fe01ec2b786fb298e452c6df8037104a1f1c3e4884b0f8253946fe8cbd1ef2374405f800b1f7609ba043c03d1ac501ee297803080d70c646df8cbd006e20946fe908b20c9010e01e80031bb900f60218003007a0abc6e940438086000c01e8d511bb21acc6db95b90f9e0a9443d80868087000c01e8d511bb200c407786b30f421d7c3b1871f1bbe1b3c6ea852f0a6615bc2f78043055e452c6db95b9006e1f1c3e4914f10961f543e08dd7112632f42598d7306323de4035826f04da026404a86e527fa04f2021c0031ba600f6359807b00861c843928e030d9e37d4018852f0006540c04080372076453c3e48dfb0faa161465e8d79007a152457540438d6601ec1528043010f09943744043910e010a040cdbb055e379203dc031054a357439286b300f6500c6af8d5d0e4a000c3b087a10ebe1d943748d311102212c6a982af1a9a01d496b85230632356465e94e51ab501ee3cf87990ebe1d8c2f785330a2a45248b38fc70546037a03acd4d0d3e355a035c003010235cc6b682f11ae1013e00182c4802f1d843af801680871f44b00402b863e3f0c4124003800600c200dd1fb1375000e3cf874d0006006c2c080868037006c014c265003254b200dc01b0bde021400187990ebe00ac2c2873117fe14bc0278c71099232f40148fcb1aca380c6fc8d7d0b4e169409b402b803617bc04280030ec21d7c01585790b1614bc5ff84c91a7a010c7e580290b4a02ba021ce091bee1afc0218dca80571e7c3a68624805316fc7e5401b800638fc7c5879f0e9a1604312400380361d243a780291f8e183453a8003005605448979075202e0992015c00300521834042879f0f320d941198ab5042606641fb8264800700a43068a751f8e006c04283450f3e1d3c3d087990ebe000c1b28233156a084ca56819907ee523c23f8c2480071d2c3a4874f0f421d7c0a88377225e087c83a892f000631c480b842f291e37ca014c01b005201ac03a8a890ebe350c3af8d270ec21d7c69a875f06ca1d3c01583f71bd61b7c69e89fd124e01ea015c7490e9e1d343a586430ebe315c29b83450f3e1e843cc9401012e00ac166915d1a81025e3b2875f291e11fc048cad101222d1a03ac18f0ec6086a035c02900ea194c035826480eb006c014808500e9024650c8a6280ff4d4c6c340758ebe1e7c3a787a10f32194c6b0806b280237c4a47802b23ae24bc90580e11b3a4d4c6e482b31bd101ae1fb8de88053006c3cf87490e9e1d3406c802907ee11540b2829907c100a600d80850f3e1d3401482b3057201d410a806a80eb099403f87610e9e1e843af806d00ea084c10494ad041e523c6aa8dab1b2e36846e28db901d6410408580370f8e025c69a906b0fee1a1c1da85a91da901d63a787a10ebe37c46b08dc91b7a523c01b824d086201d490587c71b3a3f4c30a407f8ec60d143cf875f0eca1d343218627290e06d4132948f08fe30140568c108053033406c879f0e9a00a449689670c4d00a600d802900fe1d3c3d0875f1bc237a4a56814080ff1d3c3d0807b1bc208440da843080f70cac6d44029819a03640429119042a08343af87630eca354c6d48d951bd2367c6f290410cb61f1c3e68b1919961fdc2778fd51daa06ec65b809080371e843cc8407003627c411884a108d208ac03d401b880e37ac1b880850ec21d7c0148375003602ac69e8de30d6a1c446f6402986de0d8c03f802901571e7c3a694d5010f161c31240299aa6379412887d110d21f1c07780db1bd6378c2978087005242840b485491b2a) (ReplayFast.packedGroup 6 0x41e0d88239207900d601a8628820b0fc4018808502f2038c34586f3059a47f407041038136027c0a09232820316cc31540fb80ea014413580fa81fb4a7c07e8061001e03fe03a812900f503f67bd808a81f70194028949f012d03e6038927080d310e40344079887e01e207bcac11c9503ce30385ce81e3424401840efa7f2023a009c98900263e3a076c1212725039e007807481034f14072407186fa0dec040402d816a039c21e945b16260dac131800f003e039c2278065005a01c40d88f6906f203ae1ce807480f30e540d6407181ca01c49c6807881cf0d9c0734079999630147c7807880e301c424080ba81d3069c01640e7859a003c032802d01ca1a1424186f2816b00c400f86070c6216b48ea864709ba09fc1cb4011802201d2031c7b3087a180c7b580630c8e02d201cce2506ca00e2013c21d004d017e02f8cc881cb017c69a402180be0082011c05f0045015602f80548163017c058406d80be01b2037c05f00dd01c602f8070807f017c01f40e380be34f2070c05f0795035e02f8bd681ab017c3c240cd80be2efa065c05f18e1032602f83c6818f017c4ef40c580be2652061c05f17a102fe02f8baa817b017c60840bb80be2fda05bc05f143d02be02f8a3a815b017c56840ab80be2a42052c05f14c5027e02f8c248137017c6a1409980be32ca04bc05f17cd025602f8d0c8123017c693408f80be2e9a045c05f19d1021e02f8bc28107017c52f408180be2cea03fc05f179101f602f89d880f7017c51f407980be281a03bc05f19c9019602f8d40800b08747c7844f090a0d1400282e11d0a00c2025d28101bd010602f800f00ea0d8c028804b1a6a09ac0208ce900ca3e046ba8a3e80cb0104306803080a3017c555404b80be0dc4674804b18e21a34007805100e9010602f837119d2003c03a8c7100821a34028804b80be0dc463886fb1542003c03a8363024204a451f9333050e0aec025404180be003c1b1837100ea33a46388041024204a451f840700620dd400d404180be34d41b193f300620194135840706ea0e841bd804080eb017c599406b80be1e14781401d87e201aa00dc085046e101c0c8804b029e007400d406b88c210e44b64067845600c2014c7b1047e108a010c02119d200a40908129289a28fa014c02919d2349c8fa8d0c805318e40144011a00a406413180108007000c20f406180063bfa02ec00326e1015e00195f2809f000c45b40438006530201ec003236100de0018b16806b000c521402b80064ba2014c0031ecd009600187a480472ccc1be8be68043003c599401babc60e9a00cc4c9213a00c200bc43f045a50a2006d27b0762252a005c0b71589001621e921708660de40ce80230739000e0188085000a000c58f40058006002c00b801900ba540c01e8037207e1f1c3fb88750036085c0c0818d02ea00341a48005004a00846cc80611b390086001950300423d240148d8a804300846e4402983fe177492640259bfe366c702857103fe023a002c00b003200dc203801b030205d400b803d001a0d3401283f704ca00a401a82090f3e1d2c3a4875f0e9a020c41f88971eb60fac0e781bb18e200146be4025806e006c0ba818d0302101c1fb803d0032002ca99802904ca0092014c0032a06360c03e8d7f27ae01fa012c017007a002c00c80370036085c0c68175001a195401287250006540c81f87cd108a381c2fe879900620d8401b8057002e00f400580190036085c0ba800d004a1c942de800b000617ac35340258006540c6e38d9900434d4c240400d806e006c0c68181080e00c43cc875f0ec61d9460280211b1637fc021800d13be0d846084021806e101c001803d002e002c39285eb0ec21d7c3b28021182e222456840218eca0e0c569401b8006002c1628029002e00f401b806b00620fdc203804f0ebe006c13180210ec21d8c1af834d0ec61d843af87650746292c57f8b192132087403c82d1284226ea010c75f0eca09945689443168d006e01b84070062013c1fb803d0032005c0058021005201ac13180350ebe000ca818761004a0bbc033801b0056418c5cb401b82421d8c3b0875f0eca2bfc58c8043043a006c03c402ba7b222243928dc720c600aa035cb251b59019e81f87cf10721d7c3b18765180a2b441a8812901860c7c2718da4804b1d7c3b280250122098c3af8765069a27b452540258ec21d7c012404f8f3e1e6484d403d8006002c16483f7007a013a030c0a50901013e3af84ca807b000c00585eb0eca418c59840378006002c16440199aa600dc6a380190062061c29a4037809e00f401b404f803214d4018403d831a354a01bc121006e00646ab80170016353c18f80611aba352c04f8d61007a15242a585511ab63514018800b00061e7c3d082c5059214d4297817d097a18848b7922f1c4a27da01ec0371aba002c6a78061002e0c7c6a5809f1ac200640188003059214d41fb840702fa35240f8809b1aca4f5c6aa8c03076e2d1201bc0171aba1c946b140198042098c2648d5d002e1d843af8d630e4a006469f92371a610086005804e802f005c0018d51001637040018dd92a06374c0c3816f0302376c6c98da726a607c423f8076802f000c6c28dd91aa2002c6e09503207e1f3442287c70ebe1d8c3b28017006e00f4295802100d6281c6e9840713be01d42c88f8f08b2)))) (q (q (ReplayFast.packedGroup 6 0x22c0488017000e004400d868d134e1aac2648f750129006e004871d0035004600b801104c6019440f80090e3a001c0008445080e08dc04282cb068a0dbc020872b019200841be949d24c2067422783a7257d00865ec8593010d004600b800700121c7400084070022022400dc0cb01c1005e0218031001203949ec80e3002e0004029801180e24aa400d400981362a5c000c0090022000403b80af00b6035c9fa93f3099217bc8c980308003027c008808b0002039c03d941f012d0006008807b0042026400780090002008c072802580ea011c0284023801e022c012881f04c6008a012c09500ea105446440239aea01d2010c08b0012004403d8021012e507c0734021813e0004028834d0126034c1668021011e4fe491993b300e900861c69233089e4e8421b938900e900460048023004a004404f808b0132009c0289233089e00a404b843f071a0082014c09f004e0144032834d081e003c03a80fb01620392013c0030896025c0078075200a098c014834500ca009c072943d00660c42014c003012e003c03a901902424014131809f089618d4242821703d607940538065035e009c02280e4804f1a649de82f9009a00c2008c00f004e0044032800f004e009402882d300ea00a404f80371e3900a6032954f01c5009e0038096804b002404d4023800e0024011810300a1008e04f8141012e039c2258635064900260048023011602547ba85f101210026045800f00ea00240728023004a4fd480c900500f60484131826b00a246cc34d9044804b0024011809727ea005c03d4023801e008c0568025014a000c05f8027018e4062013c00f004600940528003015a3014a10804b01750096011800f015a13240138025017e00a48024027801e008c60280c7181e47d401780bc8047022c0738027004a008ca1080990097132426780e50d62548404b4023801e008c013404381ca09ac028402380a2001c26480230053098c13586b101c9008e011839c804f00a4045802f09920144007804300ea009c03d4043801e2c6405b80ab163a35d46bd80e4805f13249f180308053022c001800f00ea010c017802923ea030a017c00f00ea4064007802e8087000c0078075008600bc80c404396262f62013c129004d00f60ce85370c5500ee09088e680170484005403387a6038a005c00b024216b431891c30baa17bc30384c901aa15642a981c30a6e02dc04e86248017002c33240139ad60fd41b591fd01960194166803b0101003604a808b005e47d2005c5ad0c623212002c003048a00c2001c001000602d400240038c5e000a002c00f012200f404f801500f6004c076802e80030004036800480030e34000400580660194047800f002a027c03d800b01ca01d4006800501210006005801501ca027c03d8033013601941d9800f00ea010c16693c51e96032c37f8701054a0d6c227847f09020d3c10c808d0001010e00580e5002a027c03d8f69242e16b40ce844f08fe12041a2803f0c6e2a946498263062500ce019800f007900061fb80008067026c005806501ca10f4019837301c500ce00a807b001e01d40458d7500b200c2005c0e7001616dc01980428017005403d800b011500f601e808a8087022c00a843d0c6216b40318e2c807b005403a80ef00f500de131826b26660392017c0ff011500b61bd808e805748dc032402980fa04a403f4025802a010a00fc26b01cd005e00f801701ca00940478a1901cd00961c6800f007a018400b80e500ea027c04d8605143248cc17c8b2b011d00860d88430802f005402840078362005421f80070eae1d643a88036800f007c21f8635002a001c315875b086a3dc400a8f79059a1d4c01e86ad0a7e005a003c01f0042018421f8635004a00540038627035219bc0f386d1005210d40348971019e150c0594029887e4f547bf85431256257a003c01f004218d400a843f0eb616cc21a8f711352151c17180a91efe08f407281e7000e1aba010c061007a10fc31a801501b6193c31393ab0eae1d6c2c08585086a475c7b889a9059a013c3568016803f028c00ac1b10029005e07280cb00dd005600a863b087e49ac00a863b087e029c050801f0c9e005c328804a802f005431d8029014e007c32780a1087e085400b8b930202327200fd31b0c4e16cc0174017802a00a400b801f00ba039421f864f1f56542410a806511be2e4c26280df23ae0cfc3aa809b01321b7443b80cb0091007e0838015802a005c072843f036218d401640158c6a00543d9843f0049005631a81b10042007c21f80150eb616cc2da8431005e1b1436887c5091a124416540158c6a005421f862b0c4e237ca08858316c6048a00fc1b101720264015801f207a08dc3d940b98c6a06c4071801701ca10fc016809b0216032c1a9402d805a10cc21882cd0eb60194955862a804300ac00f87b3004201e684880b880d310fc21a8433042a480200bc0e9002e10fc0d88635021238b43d986510c9e19bc36881e70142037c16f8079086a2ecc3ad83930c5626043554017887e06c431a81091c5a005c2c1862b0eb616cc2da8431036600bc24980a70631005e08480290c6a06c400a823b087e037c0348465107e005c3ad8759072a0e4c21986d1061218ac4c086ae8217026c2c98090821318d40d8843f27564c6c3138757098600bc0d989d50d5d) (q (ReplayFast.packedGroup 4 0x1d430380f9238500160008011000e18f4004800504c63ddc2b0800b81ca13240154009800e150c008800708721504000892912e244040918921036a06dc01c4007801e004403a800d152e024404d8099005a001c000800b0011004600080f1000e2a5c000809101360264028807b21022fa4018400d80221de40068013048d003600d8a97001a035400b8053002100361f880110ef2000431885ad003a3ed4006885d0b16019402b8768803b0004008801b07e216b431880170ef200d41528c0719ea00746d78920803b16b431895370372175417f8260802f2a5c00b401b80222a5c1ae80010022424415283f1003a003c1b180750886006c131831106d20b34120844f21b6025a00ec0e500a20004007807504d6424400dd0050199004654b80650196005400880e50136026417c80488023005400880cb0e220004203955500d5005603c800080233dec000400d81b23e5a000c00101cd00261d0826300090006008807b012a022c000812923ea0242000c0011382000400a801d0732000407e801507460034004871d0106015400bc35d00ca032c082401580ce0002006c37d001a0e7c008800101fa017a006c01107320032008c011002a025ca90801100020d8c2228311059a436c8b6844f033a08dc22280c10f36147a008c00100c2) (ReplayFast.packedGroup 3 0x268af803d0aad001e177800700320014005803f012201ec07280150132031400b848100121bdc901858f0019002e00c807b002a026401880170002003c536909d042e002c04b848100220144003809305fa104c0e340119626003e002800100220144001800f012e01d42d68012802300641778010801700140018007001500660008e43006100460088017800a027a009d09f00010046007807b01ca009404d400da4060bf461586a5246e03d434482da801301ec02880990126001c002809f089e000400c809105fa0b348af819d0826003c04b807301d5001e028801f01c900160008f7b000200c4002800d001e))) (q (ReplayFast.packedGroup 2 0x3ccc07b8377121250c4853837f0325001604283471c8e034406d80f68007000420e80308003000400195550061000e00080310c6216b40798001000a006403d800b007e00c4001803b0389000e00b80150132006403d800b0122001400380510006025c00086310b5a1324004803f09020704208839f01cd) (q (ReplayFast.packedGroup 1 0x65608000801318440004007881a0002002c0010512182400240038002062400180010c2227e492d80851f161d4429a8e4729aa12d406e80d101b6) (ReplayFast.packedGroup 0 0x380310012000401880050005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39095 : (runProg 6 (evenMask 217) (s39095,get4 s39095 0) p39095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h84 h104 h107 h109 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5614,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2280,(R (R Z6682 u104 104) u116 116),Z2280,Z2280⟩⟩,⟨⟨(R u76 Z185 76),Z3793,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z903 84),Z5274,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5708 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7195,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z368 71),(R Z4374 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,(R (R Z5381 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1762,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1762,Z1762⟩,⟨Z2829,(R (R Z7759 u28 28) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z584 76),Z4698,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1248 57),(R Z5479 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),Z6110,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z779 u12 12),(R (R Z5041 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1476,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1476,Z1476⟩,⟨(R u109 Z2336 109),(R Z6808 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨Z287,Z3951,Z287,Z287⟩,⟨(R u84 Z948 84),(R Z5307 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1655,Z5741,Z1655,Z1655⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7413 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z440,(R (R Z4478 u36 36) u107 107),Z440,Z440⟩,⟨(R u7 Z1137 7),Z5406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1817 u107 107),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2885⟩,⟨⟨(R Z621 u45 45),Z4930,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2056 u36 36),Z6258,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z801 76),Z5193,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u126 Z1539 126),(R (R Z5668 u36 36) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2394 126),Z6894,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4118 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1017 84),(R Z5328 u36 36),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u65 Z1701 65),Z5768,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z7578 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u76 Z478 76),(R Z4575 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z1899 109),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z2945 57)⟩,⟨⟨Z657,Z4955,Z657,Z657⟩,⟨Z1370,(R (R (R Z5531 u36 36) u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6406,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z5243 u117 117),Z859,Z859⟩,⟨Z1580,(R (R (R Z5692 u36 36) u63 63) u127 127),Z1580,Z1580⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6990 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨Z1054,(R Z5360 u36 36),Z1054,Z1054⟩,⟨Z1743,(R Z5784 u117 117),Z1743,Z1743⟩,⟨Z2668,Z7653,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1217,Z5459,Z1217,Z1217⟩,⟨(R (R Z1971 u104 104) u118 118),Z6018,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z699,(R (R Z4990 u63 63) u127 127),Z699,Z699⟩,⟨Z1390,(R (R Z5576 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2200,(R Z6534 u28 28),Z2200,Z2200⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z5020 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1438 84),(R Z5619 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u76 Z2284 76),(R Z6710 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3800,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,(R (R Z5281 u107 107) u117 117),Z909,Z909⟩,⟨Z1635,(R (R Z5716 u63 63) u127 127),Z1635,Z1635⟩,⟨(R u57 Z2516 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4422 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,(R Z5387 u107 107),Z1108,Z1108⟩,⟨(R Z1787 u36 36),(R Z5814 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2850 u63 63),(R (R Z7766 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4714 u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u121 Z1270 121),(R Z5490 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2022 71),Z6142,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3103⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z784 u12 12),Z5045,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1485,(R (R Z5654 u36 36) u107 107),Z1485,Z1485⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6846 u28 28) u116 116),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩⟩,⟨⟨Z291,Z4059,Z291,Z291⟩,⟨Z961,(R (R Z5311 u63 63) u127 127),Z961,Z961⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨Z2596,(R Z7447 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z459,(R (R Z4498 u36 36) u117 117),Z459,Z459⟩,⟨(R u7 Z1145 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1859,Z5855,Z1859,Z1859⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z628,Z4935,Z628,Z628⟩,⟨Z1336,(R Z5509 u36 36),Z1336,Z1336⟩,⟨(R u57 Z2097 57),(R Z6310 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,(R Z5204 u117 117),Z808,Z808⟩,⟨(R u126 Z1545 126),(R (R Z5673 u36 36) u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2423 u45 45),Z6898,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 Z317 7),Z4246,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5339 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1712,Z5772,Z1712,Z1712⟩,⟨Z2655,(R Z7591 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z482 76),Z4583,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1191,(R (R Z5442 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4961,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨Z2171,Z6438,Z2171,Z2171⟩,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z881,(R (R Z5249 u36 36) u107 107),Z881,Z881⟩,⟨Z1585,(R Z5696 u36 36),Z1585,Z1585⟩,⟨Z2484,(R Z7000 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5364 u107 107),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1750,(R (R Z5788 u63 63) u127 127),Z1750,Z1750⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7696 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4659 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1222,(R Z5464 u107 107),Z1222,Z1222⟩,⟨(R (R Z1976 u104 104) u118 118),Z6034,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z703,(R Z4996 u36 36),Z703,Z703⟩,⟨Z1421,(R Z5588 u36 36),Z1421,Z1421⟩,⟨(R Z2210 u171 171),(R Z6558 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),(R (R Z5025 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1459,Z5636,Z1459,Z1459⟩,⟨(R u76 Z2288 76),Z6719,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨Z265,Z3824,Z265,Z265⟩,⟨Z935,Z5296,Z935,Z935⟩,⟨Z1640,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R Z7333 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4443,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u118 118),Z5398,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1792,(R Z5839 u117 117),Z1792,Z1792⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7790 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4722,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u121 Z1277 121),Z5494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,Z6174,Z2038,Z2038⟩,(R Z3119 u116 116)⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨(R u76 Z790 76),Z5049,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1496 u125 125),(R (R Z5659 u36 36) u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6886,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4075 u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z999 84),Z5317,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u1 Z1672 1),Z5750,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7491 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4551 u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1158 71),(R (R Z5416 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1868 u116 116),Z5860,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,⟨⟨(R u109 Z635 109),Z4941,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1340,(R Z5522 u36 36),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z6338,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z823 1),Z5212,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1554,(R (R Z5677 u36 36) u107 107),Z1554,Z1554⟩,⟨(R u109 Z2431 109),Z6920,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4266 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1030,Z5350,Z1030,Z1030⟩,⟨Z1731,Z5776,Z1731,Z1731⟩,⟨Z2659,(R (R Z7595 u28 28) u116 116),Z2659,Z2659⟩⟩,⟨⟨Z486,(R Z4594 u107 107),Z486,Z486⟩,⟨(R Z1203 u20 20),(R Z5447 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,(R u121 Z2955 121)⟩,⟨⟨Z681,(R (R Z4965 u63 63) u127 127),Z681,Z681⟩,⟨Z1379,(R Z5557 u107 107),Z1379,Z1379⟩,⟨Z2185,(R Z6486 u116 116),Z2185,Z2185⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3729,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z891 84),(R Z5255 u36 36),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1601 u127 127),(R Z5700 u36 36),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2493,Z7021,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z342 7),Z4331,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z5371,Z1077,Z1077⟩,⟨Z1754,(R Z5799 u107 107),Z1754,Z1754⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7739 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4670 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 Z1226 84),Z5470,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1986 7),Z6054,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z710 7),(R Z5000 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1425 84),(R Z5595 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2243,Z6590,Z2243,Z2243⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z761,Z5036,Z761,Z761⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5642 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2326 109),(R Z6754 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R Z942 u20 20),Z5301,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1650,(R (R Z5737 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2560,(R Z7353 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z428 65),Z4463,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u118 118),(R (R Z5402 u63 63) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1813 u107 107),Z5844,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2876 u127 127),(R Z7817 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4731 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1288,(R (R Z5498 u63 63) u127 127),Z1288,Z1288⟩,⟨(R Z2052 u36 36),(R Z6214 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z797 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u126 Z1530 126),(R (R Z5663 u36 36) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2388 126),Z6890,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4106 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z5322,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1694 65),(R Z5756 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R (R Z7529 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨Z472,Z4563,Z472,Z472⟩,⟨(R u71 Z1167 71),Z5428,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1877,Z5866,Z1877,Z1877⟩,(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,⟨⟨(R Z646 u69 69),(R Z4948 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5527 u36 36),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2140,Z6366,Z2140,Z2140⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),Z5219,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1559,(R Z5688 u36 36),Z1559,Z1559⟩,⟨Z2461,Z6968,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z330 71),Z4286,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R Z5356 u36 36),Z1046,Z1046⟩,⟨(R Z1738 u36 36),Z5780,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2663 u116 116),(R (R Z7647 u28 28) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4613 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1209 84),(R Z5452 u36 36),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6002,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2962 121)⟩,⟨⟨Z692,Z4977,Z692,Z692⟩,⟨Z1386,(R (R Z5571 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2191,(R Z6514 u104 104),Z2191,Z2191⟩,Z3376⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3753,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z897,(R (R Z5267 u63 63) u127 127),Z897,Z897⟩,⟨(R Z1605 u127 127),(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2503,(R Z7097 u28 28),Z2503,Z2503⟩⟩,⟨⟨(R u71 Z362 71),Z4362,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5377,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1758,(R Z5804 u107 107),Z1758,Z1758⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7751 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z580 76),Z4683,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1235,(R Z5475 u107 107),Z1235,Z1235⟩,⟨(R u7 Z1993 7),(R Z6082 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z719 7),(R Z5008 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1429 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6650,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1435 84),Z5615,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u76 Z2281 76),(R Z6686 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨(R u84 Z186 84),Z3794,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z904 84),Z5275,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5710,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R Z7217 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4407 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1104,(R Z5383 u107 107),Z1104,Z1104⟩,⟨Z1763,(R (R Z5811 u107 107) u117 117),Z1763,Z1763⟩,⟨Z2832,(R (R Z7762 u28 28) u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z585 76),Z4702,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u57 Z1251 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2018 71),Z6118,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z780 u12 12),Z5042,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1479,Z5650,Z1479,Z1479⟩,⟨(R u109 Z2339 109),Z6818,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨Z288,(R Z3959 u117 117),Z288,Z288⟩,⟨(R u84 Z950 84),(R Z5308 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1656,(R (R Z5742 u63 63) u127 127),Z1656,Z1656⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7418 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z446,(R Z4485 u36 36),Z446,Z446⟩,⟨(R u7 Z1139 7),(R (R Z5407 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1846,Z5850,Z1846,Z1846⟩,Z2888⟩,⟨⟨(R Z623 u45 45),Z4931,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5506,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,(R Z6286 u116 116),Z2083,Z2083⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u76 Z802 76),Z5195,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u126 Z1541 126),(R Z5669 u36 36),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4119 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5333,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u179 179),(R Z7588 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u76 Z479 76),Z4577,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1175 71),Z5437,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z1902 109),(R (R Z5872 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z2946 57)⟩,⟨⟨Z663,Z4956,Z663,Z663⟩,⟨Z1372,Z5540,Z1372,Z1372⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6410 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z5245,Z864,Z864⟩,⟨Z1581,(R Z5693 u36 36),Z1581,Z1581⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6995 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z335 7),Z4307,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1060,(R Z5361 u36 36),Z1060,Z1060⟩,⟨Z1744,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1744,Z1744⟩,⟨Z2671,Z7659,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z522 76),Z4650,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1219 84),(R Z5460 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1972 u104 104),(R Z6022 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z700,(R Z4992 u36 36),Z700,Z700⟩,⟨Z1391,(R (R Z5580 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2204,(R Z6542 u28 28),Z2204,Z2204⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3447,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),(R Z5022 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u76 Z1439 76),(R Z5622 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2285,Z6713,Z2285,Z2285⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z910,(R Z5283 u107 107),Z910,Z910⟩,⟨Z1637,(R Z5719 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z7256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4423 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1110,(R Z5388 u107 107),Z1110,Z1110⟩,⟨(R Z1788 u36 36),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2851 u63 63),(R (R Z7768 u28 28) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1271 121),Z5491,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2023 71),(R Z6150 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3104⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z785 76),(R (R Z5046 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1487,(R Z5656 u36 36),Z1487,Z1487⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6847 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩⟩,⟨⟨Z292,Z4062,Z292,Z292⟩,⟨Z969,(R (R Z5312 u63 63) u127 127),Z969,Z969⟩,⟨(R u1 Z1663 1),(R Z5747 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7450 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z460,(R Z4502 u36 36),Z460,Z460⟩,⟨(R u7 Z1146 7),(R Z5413 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5856 u63 63) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u109 Z629 109),(R (R Z4936 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1337,Z5519,Z1337,Z1337⟩,⟨(R u57 Z2099 57),Z6314,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z5206,Z811,Z811⟩,⟨(R u126 Z1546 126),(R (R Z5674 u36 36) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z6899 u116 116),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4251 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5341,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1718,(R (R Z5773 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2656,(R (R Z7592 u28 28) u104 104),Z2656,Z2656⟩⟩,⟨⟨Z483,(R (R Z4585 u63 63) u127 127),Z483,Z483⟩,⟨Z1196,(R Z5443 u36 36),Z1196,Z1196⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4962 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1376,(R (R Z5550 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2177,(R Z6442 u116 116),Z2177,Z2177⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3725,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z5251 u36 36),Z882,Z882⟩,⟨Z1590,(R (R (R Z5697 u36 36) u63 63) u127 127),Z1590,Z1590⟩,⟨Z2486,Z7002,Z2486,Z2486⟩⟩,⟨⟨(R u7 Z339 7),(R Z4322 u36 36),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5366,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1751,(R Z5796 u107 107),Z1751,Z1751⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7723 u104 104),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u76 Z573 76),Z4663,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1223,Z5467,Z1223,Z1223⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,(R u57 Z3021 57)⟩,⟨⟨Z704,(R Z4997 u36 36),Z704,Z704⟩,⟨(R u84 Z1422 84),(R (R Z5589 u36 36) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2212 u171 171),(R (R Z6562 u28 28) u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),(R Z5026 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1461,(R (R Z5637 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2289 u107 107),Z6720,(R Z2289 u107 107),(R Z2289 u107 107)⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨(R Z938 u20 20),(R (R Z5297 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1641,Z5732,Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z7338 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4446,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),(R Z5399 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1794,Z5840,Z1794,Z1794⟩,⟨(R (R Z2873 u117 117) u127 127),Z7793,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4727 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u121 Z1279 121),(R Z5495 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,Z6190,Z2044,Z2044⟩,Z3120⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z791 76),(R (R Z5050 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1497 u125 125),(R Z5660 u36 36),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6887,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4086 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1001 84),(R Z5318 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u1 Z1674 1),(R (R Z5752 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,(R Z7510 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u76 Z467 76),(R Z4554 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1161 71),(R (R Z5417 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5861 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R u109 Z638 109),Z4945,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1341,(R (R Z5523 u36 36) u107 107),Z1341,Z1341⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6342 u116 116),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z5215,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1555,(R (R Z5678 u36 36) u107 107),Z1555,Z1555⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6957 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4267 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,(R (R Z5351 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1732,Z5777,Z1732,Z1732⟩,⟨(R Z2660 u116 116),(R Z7596 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z491,(R Z4598 u107 107),Z491,Z491⟩,⟨(R Z1205 u20 20),(R Z5448 u36 36),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5990 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2956 121)⟩,⟨⟨Z683,Z4972,Z683,Z683⟩,⟨Z1381,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1381,Z1381⟩,⟨Z2186,(R Z6494 u28 28),Z2186,Z2186⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3732,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z892 84),(R (R (R Z5257 u36 36) u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1602 u127 127),(R (R (R Z5701 u36 36) u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2499,(R Z7027 u104 104),Z2499,Z2499⟩⟩,⟨⟨(R u7 Z343 7),(R Z4334 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,(R (R Z5372 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1755,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1755,Z1755⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7740 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4671 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1987 7),Z6058,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1426 76),(R Z5596 u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2245,Z6598,Z2245,Z2245⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z768,Z5037,Z768,Z768⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5645,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2330 109),(R Z6788 u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩⟩,⟨⟨Z271,Z3899,Z271,Z271⟩,⟨Z943,(R (R Z5302 u63 63) u127 127),Z943,Z943⟩,⟨Z1652,Z5738,Z1652,Z1652⟩,⟨Z2563,(R Z7356 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4466 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,Z5403,Z1129,Z1129⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7845 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z598 76),Z4922,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1296,Z5500,Z1296,Z1296⟩,⟨(R Z2053 u36 36),Z6218,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z5054,Z798,Z798⟩,⟨(R u126 Z1533 126),(R Z5665 u36 36),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2390 126),(R Z6891 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4107 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),Z5324,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1695 65),(R Z5758 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z7530 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z473,Z4566,Z473,Z473⟩,⟨(R u71 Z1169 71),Z5429,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1893 u45 45),(R (R Z5867 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2939 57)⟩,⟨⟨Z652,Z4950,Z652,Z652⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5528 u36 36) u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2145,(R Z6382 u104 104),Z2145,Z2145⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R u65 Z849 65),Z5220,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1564,(R (R Z5689 u36 36) u117 117),Z1564,Z1564⟩,⟨Z2463,(R Z6972 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z331 71),Z4290,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R Z5357 u36 36),Z1049,Z1049⟩,⟨Z1739,Z5781,Z1739,Z1739⟩,⟨(R Z2664 u116 116),(R Z7648 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4614 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1212,(R (R (R Z5453 u36 36) u63 63) u127 127),Z1212,Z1212⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,(R u121 Z2963 121)⟩,⟨⟨Z693,(R (R Z4978 u63 63) u127 127),Z693,Z693⟩,⟨Z1387,Z5572,Z1387,Z1387⟩,⟨Z2194,Z6518,Z2194,Z2194⟩,Z3378⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3754,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z899,(R Z5268 u107 107),Z899,Z899⟩,⟨Z1606,(R Z5705 u36 36),Z1606,Z1606⟩,⟨(R Z2504 u104 104),(R Z7158 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4365 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5378 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1759,(R Z5805 u107 107),Z1759,Z1759⟩,⟨Z2825,(R Z7753 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z581 76),Z4686,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u57 Z1239 57),(R Z5476 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1995 7),Z6090,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z720 7),Z5010,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u76 Z1430 76),(R Z5608 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6654 u104 104),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z5018,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u76 Z1436 76),(R (R Z5616 u63 63) u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2282,Z6690,Z2282,Z2282⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3795,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z905 84),(R (R Z5276 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5713 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z7253 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨Z1105,(R Z5384 u107 107),Z1105,Z1105⟩,⟨Z1764,(R (R Z5812 u107 107) u117 117),Z1764,Z1764⟩,⟨(R Z2847 u63 63),(R Z7763 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4706 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1265 121),Z5488,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),Z6126,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z782,(R Z5043 u117 117),Z782,Z782⟩,⟨Z1481,(R (R Z5652 u63 63) u127 127),Z1481,Z1481⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6841 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩⟩,⟨⟨Z289,Z3967,Z289,Z289⟩,⟨(R u84 Z952 84),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1657,(R Z5743 u117 117),Z1657,Z1657⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7439 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z450,(R Z4490 u36 36),Z450,Z450⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1848,(R (R Z5851 u63 63) u127 127),Z1848,Z1848⟩,Z2897⟩,⟨⟨(R Z625 u45 45),Z4932,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1322,(R (R Z5507 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z6298,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z803 76),Z5201,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u126 Z1542 126),(R Z5670 u36 36),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2406,(R Z6896 u104 104),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5334,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u65 Z1704 65),(R Z5770 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z7589 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u76 Z480 76),Z4579,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1182,Z5440,Z1182,Z1182⟩,⟨(R u109 Z1908 109),Z5954,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4957 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1373,Z5544,Z1373,Z1373⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6414,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,(R (R Z5246 u63 63) u127 127),Z869,Z869⟩,⟨Z1582,(R (R Z5694 u36 36) u117 117),Z1582,Z1582⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6997 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4309 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1070 u69 69),(R (R (R Z5362 u36 36) u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1746,Z5786,Z1746,Z1746⟩,⟨Z2677,(R Z7691 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z525 76),Z4651,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1220 84),Z5462,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6026,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z701,(R (R Z4993 u36 36) u107 107),Z701,Z701⟩,⟨Z1392,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1392,Z1392⟩,⟨Z2206,(R (R Z6550 u28 28) u104 104),Z2206,Z2206⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3449,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),(R Z5023 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5623 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u76 Z2286 76),Z6717,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3821,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,Z5292,Z915,Z915⟩,⟨Z1638,(R Z5720 u107 107),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z7295,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1114,Z1114⟩,⟨(R Z1790 u36 36),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2857,Z7775,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2024 u104 104),Z6158,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3116⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z787,(R Z5047 u117 117),Z787,Z787⟩,⟨Z1490,(R Z5657 u36 36),Z1490,Z1490⟩,⟨(R (R u109 Z2347 109) u125 125),Z6884,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨Z293,Z4067,Z293,Z293⟩,⟨(R u84 Z997 84),(R Z5315 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1666 1),(R Z5748 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7452 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4506 u36 36),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1148 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1866 u104 104),(R Z5858 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z631,Z4937,Z631,Z631⟩,⟨Z1338,(R (R Z5520 u63 63) u127 127),Z1338,Z1338⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6330 u104 104),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R (R Z5207 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1547,(R (R Z5675 u36 36) u107 107),Z1547,Z1547⟩,⟨(R Z2426 u63 63),Z6900,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4262,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,Z5345,Z1023,Z1023⟩,⟨Z1720,Z5774,Z1720,Z1720⟩,⟨Z2657,(R Z7593 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z484,(R (R Z4586 u63 63) u127 127),Z484,Z484⟩,⟨Z1197,(R Z5444 u36 36),Z1197,Z1197⟩,⟨Z1928,Z5974,Z1928,Z1928⟩,(R u121 Z2952 121)⟩,⟨⟨Z679,Z4963,Z679,Z679⟩,⟨Z1377,(R Z5553 u107 107),Z1377,Z1377⟩,⟨Z2180,Z6450,Z2180,Z2180⟩,Z3355⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨(R Z885 u20 20),(R Z5252 u36 36),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1591,(R (R Z5698 u36 36) u117 117),Z1591,Z1591⟩,⟨Z2487,Z7008,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z340 7),Z4329,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5367,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1752,(R Z5797 u107 107),Z1752,Z1752⟩,⟨Z2735,(R Z7734 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z574 76),Z4666,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1224,Z5468,Z1224,Z1224⟩,⟨(R u7 Z1981 7),Z6046,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z705,(R (R Z4998 u36 36) u117 117),Z705,Z705⟩,⟨(R u76 Z1423 76),(R Z5591 u36 36),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2213 u171 171),(R Z6566 u28 28),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),(R Z5027 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1464,(R Z5639 u117 117),Z1464,Z1464⟩,⟨(R u109 Z2323 109),(R Z6721 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨(R Z940 u20 20),Z5298,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1642,(R Z5734 u117 117),Z1642,Z1642⟩,⟨(R u121 Z2548 121),Z7339,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4447,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u118 118),Z5400,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1797,Z5841,Z1797,Z1797⟩,⟨(R Z2874 u117 117),(R Z7796 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4729 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1280 121),Z5496,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2046,(R Z6194 u28 28),Z2046,Z2046⟩,(R Z3121 u116 116)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z795 76),(R Z5051 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1498 u125 125),(R Z5661 u36 36),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6888,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4094,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1002 84),Z5320,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1689 65),(R Z5754 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z7520 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u76 Z469 76),Z4561,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1163 71),(R Z5419 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5862 u63 63) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u109 Z641 109),Z4946,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1355,(R Z5525 u36 36),Z1355,Z1355⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6354,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1556,(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),Z1556,Z1556⟩,⟨Z2454,(R Z6961 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z328 71),Z4274,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1034,(R Z5353 u36 36),Z1034,Z1034⟩,⟨(R Z1734 u36 36),(R (R Z5778 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2661 u116 116),(R Z7641 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z493,(R Z4602 u107 107),Z493,Z493⟩,⟨Z1206,(R Z5449 u36 36),Z1206,Z1206⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5994,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2957 121)⟩,⟨⟨Z686,Z4973,Z686,Z686⟩,⟨Z1384,Z5566,Z1384,Z1384⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3750,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z894 84),(R Z5264 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1603 u127 127),(R (R Z5702 u36 36) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2501 u104 104),Z7035,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u7 Z344 7),Z4343,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5375,Z1082,Z1082⟩,⟨Z1756,(R Z5802 u107 107),Z1756,Z1756⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7743 u28 28) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z578 76),Z4674,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1228,(R (R Z5472 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u7 Z1990 7),Z6066,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z714 7),Z5002,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1427,(R (R (R Z5597 u36 36) u63 63) u127 127),Z1427,Z1427⟩,⟨Z2248,(R Z6634 u104 104),Z2248,Z2248⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,(R Z5038 u117 117),Z774,Z774⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5646 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2332 109),Z6794,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨Z272,Z3911,Z272,Z272⟩,⟨(R u84 Z945 84),Z5305,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1653,(R Z5739 u117 117),Z1653,Z1653⟩,⟨Z2564,(R Z7358 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4467 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),(R Z5404 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1815 u107 107),(R (R Z5846 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2878⟩,⟨⟨Z599,(R Z4925 u36 36),Z599,Z599⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5502 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2054,Z6222,Z2054,Z2054⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3606,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z799,(R (R Z5055 u63 63) u127 127),Z799,Z799⟩,⟨(R u126 Z1535 126),(R Z5666 u36 36),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z6892,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4114,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1010 84),Z5325,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u65 Z1698 65),(R Z5759 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,Z7538,Z2630,Z2630⟩⟩,⟨⟨Z476,Z4570,Z476,Z476⟩,⟨(R u71 Z1171 71),(R (R Z5430 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1894,(R (R Z5868 u63 63) u127 127),Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨Z653,(R (R Z4951 u63 63) u127 127),Z653,Z653⟩,⟨Z1368,(R Z5529 u36 36),Z1368,Z1368⟩,⟨Z2151,Z6390,Z2151,Z2151⟩,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z5221 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1574,(R Z5690 u36 36),Z1574,Z1574⟩,⟨Z2472,(R Z6977 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z332 71),(R Z4298 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1050,(R Z5358 u36 36),Z1050,Z1050⟩,⟨Z1740,(R (R Z5782 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2665,(R Z7651 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R Z517 u12 12),(R Z4615 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u84 Z1213 84),Z5454,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1959,(R Z6010 u104 104),Z1959,Z1959⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z695,(R Z4979 u36 36),Z695,Z695⟩,⟨Z1388,Z5574,Z1388,Z1388⟩,⟨Z2196,(R Z6526 u116 116),Z2196,Z2196⟩,Z3380⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3756,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z901 84),Z5270,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,(R (R (R Z5706 u36 36) u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2505 u104 104),(R Z7163 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4367 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5379,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1760,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1760,Z1760⟩,⟨Z2826,(R (R Z7754 u28 28) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4690 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1242 57),(R (R Z5477 u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),Z6098,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R u7 Z722 7),(R (R Z5011 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1431 84),Z5610,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6666 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z5019,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5618 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u76 Z2283 76),(R Z6694 u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),(R Z5279 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1634,Z5714,Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z7254 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4419 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1107,(R (R Z5386 u107 107) u117 117),Z1107,Z1107⟩,⟨Z1765,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1765,Z1765⟩,⟨Z2848,(R (R Z7764 u28 28) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4707 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1268 121),Z5489,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2021 71),Z6134,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z783 u12 12),Z5044,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1484,(R Z5653 u36 36),Z1484,Z1484⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6844 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩⟩,⟨⟨Z290,Z4058,Z290,Z290⟩,⟨Z958,Z5310,Z958,Z958⟩,⟨Z1658,Z5744,Z1658,Z1658⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7443,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z457,(R Z4494 u36 36),Z457,Z457⟩,⟨(R u7 Z1143 7),Z5410,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1853,(R (R Z5852 u63 63) u127 127),Z1853,Z1853⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z626,(R Z4933 u117 117),Z626,Z626⟩,⟨Z1331,(R (R Z5508 u63 63) u127 127),Z1331,Z1331⟩,⟨(R u57 Z2091 57),Z6306,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z804,Z5202,Z804,Z804⟩,⟨(R u126 Z1544 126),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2408,Z6897,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z316 7),Z4231,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5338,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1706,Z5771,Z1706,Z1706⟩,⟨Z2652,(R Z7590 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z481 76),Z4582,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1184,Z5441,Z1184,Z1184⟩,⟨(R (R Z1920 u69 69) u117 117),Z5958,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4960,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1374,Z5548,Z1374,Z1374⟩,⟨Z2164,(R Z6430 u104 104),Z2164,Z2164⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,(R Z5248 u36 36),Z873,Z873⟩,⟨Z1584,(R Z5695 u36 36),Z1584,Z1584⟩,⟨Z2481,(R Z6998 u28 28),Z2481,Z2481⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4310 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5363,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1749,(R (R Z5787 u63 63) u127 127),Z1749,Z1749⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7693 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z531,(R Z4658 u117 117),Z531,Z531⟩,⟨(R u84 Z1221 84),(R (R Z5463 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6030,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3018⟩,⟨⟨Z702,(R Z4995 u36 36),Z702,Z702⟩,⟨Z1393,(R (R Z5586 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2207,(R Z6554 u28 28),Z2207,Z2207⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z5024 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1447,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z6718,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z917,(R Z5294 u117 117),Z917,Z917⟩,⟨Z1639,(R (R Z5721 u107 107) u117 117),Z1639,Z1639⟩,⟨(R u121 Z2541 121),(R Z7322 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4442,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1119,Z5397,Z1119,Z1119⟩,⟨Z1791,Z5838,Z1791,Z1791⟩,⟨Z2858,Z7776,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z592 76),Z4721,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u121 Z1276 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2032,Z6166,Z2032,Z2032⟩,(R Z3118 u116 116)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3524,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,Z5048,Z788,Z788⟩,⟨(R Z1495 u125 125),(R Z5658 u36 36),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6885,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4074 u36 36),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z998 84),Z5316,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1668 1),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2611 u118 118),(R Z7482 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4510 u36 36) u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1149 7),Z5415,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2913⟩,⟨⟨(R u109 Z632 109),(R Z4940 u36 36),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1339,(R Z5521 u36 36),Z1339,Z1339⟩,⟨(R u121 Z2117 121),Z6334,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R Z5210 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1553,(R (R (R Z5676 u36 36) u107 107) u117 117),Z1553,Z1553⟩,⟨(R u109 Z2429 109),Z6916,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u71 Z321 71),Z4263,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1027,Z5346,Z1027,Z1027⟩,⟨Z1729,(R Z5775 u117 117),Z1729,Z1729⟩,⟨Z2658,(R Z7594 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z485,(R (R Z4587 u63 63) u127 127),Z485,Z485⟩,⟨Z1202,(R (R Z5445 u36 36) u107 107),Z1202,Z1202⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,(R u121 Z2953 121)⟩,⟨⟨Z680,Z4964,Z680,Z680⟩,⟨Z1378,(R Z5556 u107 107),Z1378,Z1378⟩,⟨Z2183,(R Z6474 u104 104),Z2183,Z2183⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3727,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z887 u20 20),(R Z5253 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1600,(R Z5699 u36 36),Z1600,Z1600⟩,⟨Z2490,Z7019,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z341 7),Z4330,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,(R Z5369 u117 117),Z1076,Z1076⟩,⟨Z1753,(R (R Z5798 u107 107) u117 117),Z1753,Z1753⟩,⟨Z2738,(R Z7735 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u76 Z575 76),Z4667,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1225 84),(R Z5469 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1984 7),Z6050,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z707 7),(R Z4999 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1424,(R Z5593 u36 36),Z1424,Z1424⟩,⟨Z2242,(R Z6582 u104 104),Z2242,Z2242⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,(R (R (R Z5028 u63 63) u107 107) u127 127),Z758,Z758⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5641,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2325 109),Z6730,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z269,Z3866,Z269,Z269⟩,⟨(R Z941 u20 20),(R Z5299 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1646,Z5736,Z1646,Z1646⟩,⟨(R Z2556 u117 117),Z7340,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4454 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u118 118),Z5401,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1803,(R (R Z5842 u63 63) u127 127),Z1803,Z1803⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7808 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4730 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1282,Z5497,Z1282,Z1282⟩,⟨(R Z2051 u36 36),Z6198,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R Z3123 u116 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z796 76),(R Z5052 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1499 u125 125),(R (R (R Z5662 u36 36) u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),Z6889,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4098,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1004 84),Z5321,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1692 65),(R Z5755 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7527 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u76 Z470 76),Z4562,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1165 71),(R Z5422 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1871,(R Z5864 u117 117),Z1871,Z1871⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨(R u109 Z644 109),Z4947,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1358,(R Z5526 u36 36),Z1358,Z1358⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R Z5218 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1558,(R Z5687 u36 36),Z1558,Z1558⟩,⟨Z2459,Z6962,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z329 71),(R Z4278 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R (R Z5354 u36 36) u107 107),Z1044,Z1044⟩,⟨(R Z1735 u36 36),(R Z5779 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2662 u116 116),(R Z7646 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z512,(R (R Z4606 u107 107) u117 117),Z512,Z512⟩,⟨(R Z1207 u20 20),(R Z5451 u36 36),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5998,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2961 121)⟩,⟨⟨Z689,(R Z4975 u117 117),Z689,Z689⟩,⟨Z1385,(R Z5568 u117 117),Z1385,Z1385⟩,⟨Z2188,Z6510,Z2188,Z2188⟩,Z3375⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3752,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z895,Z5266,Z895,Z895⟩,⟨(R Z1604 u127 127),(R (R Z5703 u36 36) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2502 u104 104),Z7078,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5376,Z1088,Z1088⟩,⟨Z1757,(R (R Z5803 u107 107) u117 117),Z1757,Z1757⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7750 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u76 Z579 76),Z4682,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1232,(R Z5474 u107 107),Z1232,Z1232⟩,⟨(R u7 Z1992 7),Z6074,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z716 7),Z5006,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5606,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2254,(R Z6646 u116 116),Z2254,Z2254⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,Z5040,Z778,Z778⟩,⟨Z1475,(R Z5648 u117 117),Z1475,Z1475⟩,⟨(R u109 Z2334 109),Z6795,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨Z286,Z3935,Z286,Z286⟩,⟨(R u84 Z947 84),(R (R Z5306 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1654,Z5740,Z1654,Z1654⟩,⟨Z2576,(R Z7359 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z436,(R Z4474 u36 36),Z436,Z436⟩,⟨(R u7 Z1135 7),Z5405,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1816 u107 107),(R Z5848 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2884⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5503 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2055 u36 36),(R Z6254 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3611,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z800,(R (R Z5056 u63 63) u127 127),Z800,Z800⟩,⟨(R u126 Z1536 126),(R Z5667 u36 36),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z6893,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u65 Z1700 65),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7568 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u76 Z477 76),(R Z4574 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1172 71),(R Z5431 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1897 u45 45),(R Z5869 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z2941 57)⟩,⟨⟨Z654,(R Z4954 u36 36),Z654,Z654⟩,⟨Z1369,(R Z5530 u36 36),Z1369,Z1369⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6394 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z5233,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1577 u63 63),(R Z5691 u36 36),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6980 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4299 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1051,(R (R Z5359 u36 36) u117 117),Z1051,Z1051⟩,⟨Z1741,(R Z5783 u117 117),Z1741,Z1741⟩,⟨Z2667,Z7652,Z2667,Z2667⟩⟩,⟨⟨Z519,(R (R (R Z4618 u63 63) u107 107) u127 127),Z519,Z519⟩,⟨(R u84 Z1215 84),Z5458,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z696,Z4989,Z696,Z696⟩,⟨Z1389,Z5575,Z1389,Z1389⟩,⟨Z2198,Z6530,Z2198,Z2198⟩,Z3382⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3757,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z902 84),(R Z5273 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5707 u36 36) u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2506 u104 104),Z7167,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u71 Z366 71),Z4371,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5380,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1761,(R Z5808 u107 107),Z1761,Z1761⟩,⟨Z2828,(R Z7755 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4691 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u57 Z1245 57),(R Z5478 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3079⟩,⟨⟨(R u7 Z723 7),(R Z5012 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u76 Z1432 76),Z5611,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2279,(R Z6674 u104 104),Z2279,Z2279⟩,Z3428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39095 ok39095)
