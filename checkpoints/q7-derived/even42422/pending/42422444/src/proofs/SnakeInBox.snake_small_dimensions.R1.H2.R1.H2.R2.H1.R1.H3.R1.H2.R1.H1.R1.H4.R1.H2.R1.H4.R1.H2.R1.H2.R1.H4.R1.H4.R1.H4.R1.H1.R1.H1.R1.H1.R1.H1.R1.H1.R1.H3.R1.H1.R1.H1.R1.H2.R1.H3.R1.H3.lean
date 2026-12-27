import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s39106 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 936849886690279432) (lf 90117)) (node (lf 3557138469) (lf 1117015860944044043) (lf 3557138469) (lf 3557138469)) (node (lf 15638012101) (lf 8456339510) (lf 15638012101) (lf 15638012101)) (node (lf 7047258185) (lf 1130484879457419272) (lf 7047258185) (lf 7047258185))) (node (node (lf 1400971) (lf 3539315) (lf 999880487445200916) (lf 1400971)) (node (lf 11068532857727317475340) (lf 8412616103305648078876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 123157785346106) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 1130534358286712852) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 9060139060) (lf 7010555471708161441828) (lf 10403111059)) (node (lf 1387172460461703188) (lf 94565114150956) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 9150593976835685220424) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007277) (lf 1130496976098770982) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 954868683179196480) (lf 8191291225207982391364) (lf 18143888187405)) (node (lf 106115691389105) (lf 1008922871206674484) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 116556689129556) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 1103503968053215306) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3473749) (lf 8781587002582412951560) (lf 1204359)) (node (lf 30239724199971) (lf 136348770959466) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291179273090748661770) (lf 15033172022) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 101164197568520) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 774704907278172292) (lf 3506557) (lf 7674584207470803320854) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 981870487788011548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 680003) (lf 8412616123096857378880) (lf 680003) (lf 680003)) (node (lf 958549) (lf 1130534358420930582) (lf 958549) (lf 958549))) (node (node (lf 14295474325) (lf 126453166161972) (lf 8781442903887011250214) (lf 14295474325)) (node (lf 11585104751532957909018) (lf 9150566939844758159404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 116555346772044) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 1130500274902138922) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 1026930675263766600) (lf 1302559) (lf 1302559)) (node (lf 5570650179) (lf 123153758814260) (lf 5570650179) (lf 5570650179)) (node (lf 59930430971973) (lf 14630600794) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195179) (lf 7010393326728413020168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8781316788803793485836) (lf 2483134469)) (node (lf 7046733833) (lf 774704904928591900) (lf 7046733833) (lf 7046733833)) (node (lf 51132727140421) (lf 136347898544182) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 666609718516678668) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 85771235541020) (lf 6272631660065350516762) (lf 1433759)) (node (lf 12819243183) (lf 10470015004) (lf 12819243183) (lf 12819243183)) (node (lf 14295802005) (lf 954868682575216704) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 137999849668640) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220745) (lf 119855827861558) (lf 8781695105466144456742) (lf 1220745)) (node (lf 12953559213) (lf 11543756844) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 125351439925324) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 1130517867491098672) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 9329000524) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 981886979388424246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 15033417824) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 7231817306008113594376) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3441003) (lf 882806691430170636) (lf 1237127)) (node (lf 783720904639398026) (lf 10469425180) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 954865381221695546) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 1130514566540247052) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 101166478606368) (lf 11879456909)) (node (lf 864788446912544912) (lf 11543167020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843401) (lf 136352327729216) (lf 1843401) (lf 1843401)) (node (lf 1007707) (lf 1130494776941264932) (lf 1007707) (lf 1007707))) (node (node (lf 102814874558611) (lf 900822189115768890) (lf 936853188446388286) (lf 102814874558611)) (node (lf 96114251527134608588390430) (lf 105560230330420) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690051105) (lf 119860995244116) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326223) (lf 138004682702958) (lf 3326223) (lf 3326223))) (node (node (lf 3422904355) (lf 1008926172627337306) (lf 3422904355) (lf 3422904355)) (node (lf 1468229558850879554) (lf 12885426230) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 135805324288167) (lf 137998105485324) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 7231871349203642138632) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 7231979435594699227144) (lf 155659)) (node (lf 55528894341157) (lf 15301640203) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399305) (lf 116555346772022) (lf 14027399305) (lf 14027399305)) (node (lf 136904835915977) (lf 134699301470216) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143932933) (lf 3424633) (lf 8191102047635353419796) (lf 42333143932933)) (node (lf 130304007577771) (lf 1026906483658948636) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329751240) (lf 1026922978078392378) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023651) (lf 1130494776001740822) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 109960223064116) (lf 936849888569327652) (lf 14161240211)) (node (lf 34638307581975) (lf 8043735273822407524396) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1026930674659786824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1941693) (lf 134702523793446) (lf 1941693) (lf 1941693))) (node (node (lf 10478164980977407000588) (lf 1035933476740448320) (lf 8191291228506517274698) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 1117009263874179124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913024035) (lf 8412724223781565628506) (lf 6913024035) (lf 6913024035)) (node (lf 3522845) (lf 1103503968455868496) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3408215) (lf 666609712812425228) (lf 1335435)) (node (lf 1035923583015338118) (lf 16644104312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 125351439925302) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133265261609002) (lf 1103489669972656136) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9961593105864873607178) (lf 3408255) (lf 8191102048734865047574) (lf 9961593105864873607178)) (node (lf 3288719403) (lf 8486511165991677591580) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 954868679756578880) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 765696606900404250) (lf 2007253) (lf 2007253))) (node (node (lf 2080563219) (lf 1138740) (lf 936849888703545382) (lf 2080563219)) (node (lf 105015911276715) (lf 1008900881645305900) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1008926169741606988) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 1130514568553513002) (lf 3195139) (lf 3195139))) (node (node (lf 6375612447) (lf 13422911560) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 125352782102580) (lf 15235326147) (lf 15235326147)) (node (lf 107598678058756990325784612) (lf 14630764634) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391789) (lf 7231790284410349322248) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 6272586616372495335436) (lf 4630814725)) (node (lf 1400875) (lf 85767007666204) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 8043645209526441345082) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324303) (lf 1130485979237498892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 85771235721244) (lf 8191102050933888303130) (lf 1187857)) (node (lf 16040452267) (lf 954857684640104492) (lf 16040452267) (lf 16040452267)) (node (lf 679959) (lf 119859653066816) (lf 679959) (lf 679959)) (node (lf 1693419988264583272) (lf 16845832224) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269787) (lf 125353386082358) (lf 1044936280029069354) (lf 1269787)) (node (lf 35738356244535) (lf 116553870131252) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523604047) (lf 15435874380) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 1130534360165761072) (lf 3326217) (lf 3326217))) (node (node (lf 10625612834976808796176) (lf 981901273039798283) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 102261695397942) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1117018059967381604) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 999873890375434248) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899086345) (lf 3162479) (lf 7674728317161321299980) (lf 4899086345)) (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 102261695545402) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 1130534357749841932) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 94567328546860) (lf 1044942872669356064) (lf 14027202705)) (node (lf 105564995944592) (lf 8043618180232095678508) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 1008916274136842312) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 134702523777060) (lf 1007725) (lf 1007725))) (node (node (lf 120409073901723) (lf 981886982677020730) (lf 909834889216999492) (lf 120409073901723)) (node (lf 864796144299262110) (lf 1008916274136809524) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348640) (lf 8486511196778003169364) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277077) (lf 1103496270666399806) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 14630469643) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 1008916274136809526) (lf 4899512329) (lf 4899512329)) (node (lf 1108013067185963174) (lf 137999716098084) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473729) (lf 8560036922513145774088) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 8560145008904202862600) (lf 548899)) (node (lf 125355869642914) (lf 15435874315) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 1026940568519524406) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 747672312786239496) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 8191291198819703324692) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8265096193911231774748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 12483117114) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056371) (lf 138001058545686) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122323) (lf 9328754740) (lf 8560226089090658467876) (lf 46732801122323)) (node (lf 16711688377) (lf 116559775957036) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 109959619362888) (lf 1810525) (lf 1810525)) (node (lf 69826975227967) (lf 1103489671985922086) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 103914386137229) (lf 105562176995392) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119024) (lf 119853881704500) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 9150593986731289870426) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 1103512764549021776) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3391835) (lf 6493920523659648335884) (lf 1597603)) (node (lf 3288653861) (lf 1032203) (lf 3288653861) (lf 3288653861)) (node (lf 981897982089117834) (lf 15435874358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742821) (lf 936823497538797576) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 3539327) (lf 999900282413105174) (lf 1433745)) (node (lf 3154468903) (lf 125354795368476) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 1035933474257207360) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 1130507970409906202) (lf 991351) (lf 991351))) (node (node (lf 86871553228934) (lf 8456142859) (lf 8191210143922015158310) (lf 86871553228934)) (node (lf 9224227824150620029098) (lf 125355869110316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 1117012562409111628) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 1130534359763107882) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 116553870311435) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150531) (lf 136347495776308) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425541) (lf 1026943868799320160) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522861) (lf 7231799291609604079624) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 765688905285763084) (lf 13221568645)) (node (lf 58827831861283) (lf 1035913683047710748) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939107644646129676) (lf 864793390150582330) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503516619794991923246) (lf 1130493675819008012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 981870490002604060) (lf 7674611231267590848538) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 94565113954348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1540295950055653398) (lf 1008911878103760960) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 16712130745) (lf 138002265882656) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738740763) (lf 7113981963) (lf 936849889374634032) (lf 50031738740763)) (node (lf 35738356211743) (lf 7113982004) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269373646) (lf 8456585292) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260685) (lf 134703329247300) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225552) (lf 116557293109332) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954873085387358340) (lf 900825483422728246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913024039) (lf 15435907174) (lf 6913024039) (lf 6913024039)) (node (lf 3391803) (lf 7010501413119470108680) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900799099506311300) (lf 3309935) (lf 7231799298206673846292) (lf 900799099506311300)) (node (lf 59926403964965) (lf 7379562406379015110684) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 116560715481146) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 1130494775867523092) (lf 1007699) (lf 1007699))) (node (node (lf 1812111379) (lf 954857688331354156) (lf 828753601907441700) (lf 1812111379)) (node (lf 3557187619) (lf 864785691555921964) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905947) (lf 116561655005256) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105595) (lf 1130514568150859812) (lf 2105595) (lf 2105595))) (node (node (lf 8043618172539944263818) (lf 102263641948218) (lf 936859785516154954) (lf 8043618172539944263818)) (node (lf 105565935485086) (lf 116553870311476) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212113) (lf 1026937270387376212) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 1130534361105285182) (lf 3277079) (lf 3277079))) (node (node (lf 15235080355) (lf 119855828156506) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 116553870311478) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 138000521404464) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 7674611221371986198536) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 8191237149027105013768) (lf 1204357)) (node (lf 1368103) (lf 126452293746699) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1117012562409111606) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084331) (lf 1130496974085505032) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 6125012669280108625942) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 12483280954) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1103496267982045206) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981046450943836164) (lf 119856096297012) (lf 8191120071929467584550) (lf 10182981046450943836164)) (node (lf 34638576115739) (lf 8412697176895033917484) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 981901273039798348) (lf 6241869853) (lf 6241869853)) (node (lf 14093884496544902529086) (lf 1130525563401519142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873428) (lf 981894675969933323) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5033730115) (lf 1026943867054456884) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 1026940570264436826) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 7453151215494289850380) (lf 1409359877)) (node (lf 7046832167) (lf 774704901304713244) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921869) (lf 136347495776310) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1103509461182251016) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 1105931) (lf 747682203089240090) (lf 1695883)) (node (lf 7449468967) (lf 1035913684658733084) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 8043735284817523802176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800631) (lf 1130525562596212762) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416376969) (lf 5100716043) (lf 8781559997477323096102) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 11543593004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 123152416637004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 1103489672657010736) (lf 3416479) (lf 3416479))) (node (node (lf 12819095707) (lf 123151745384459) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 136347898544180) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 15033253984) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326257) (lf 6051225685288554807304) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 7674593209172499939340) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1008892084880850972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 663631) (lf 8043681238323460374586) (lf 663631) (lf 663631)) (node (lf 16040902830) (lf 1103478675124649996) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288604689) (lf 85771235967004) (lf 936838887815544864) (lf 3288604689)) (node (lf 4362477585) (lf 94563100704812) (lf 4362477585) (lf 4362477585)) (node (lf 16711852233) (lf 126456722931776) (lf 16711852233) (lf 16711852233)) (node (lf 9445854497302812360888) (lf 138003608223776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957989897477251082) (lf 136348502523958) (lf 8560172052492199690288) (lf 85232590957989897477251082)) (node (lf 69823216705583) (lf 102261695397940) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160269275294) (lf 8265123246295321624660) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211535) (lf 138002669437008) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 14228217940) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 1008911876090232886) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407277777123) (lf 1032298) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522875) (lf 6272640657369000624136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3391859) (lf 7010456383720266088468) (lf 352267)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 981886980462428218) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 1130514567077117972) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 94567328989228) (lf 8781397866791225835556) (lf 10134659219)) (node (lf 3691405331) (lf 900814490588217388) (lf 3691405331) (lf 3691405331)) (node (lf 104576584825608357357961242) (lf 9150566955237920948296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105589) (lf 1130525563267301412) (lf 2105589) (lf 2105589))) (node (node (lf 18143888236565) (lf 1116994971498381370) (lf 1044957171689521246) (lf 18143888236565)) (node (lf 175926223028272) (lf 7114162228) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821457) (lf 126458065109076) (lf 17248821457) (lf 17248821457)) (node (lf 3244315) (lf 1103509465208782916) (lf 3244315) (lf 3244315))) (node (node (lf 1351717) (lf 1035951068926492768) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077006856) (lf 126450682921014) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121032807) (lf 138003608412254) (lf 8121032807) (lf 8121032807)) (node (lf 3227975) (lf 7674638242969750470664) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 999900281473581064) (lf 155653)) (node (lf 6778363941) (lf 123154363039840) (lf 6778363941) (lf 6778363941)) (node (lf 13490495625) (lf 981901273039798326) (lf 13490495625) (lf 13490495625)) (node (lf 8121032777) (lf 1103464381204840456) (lf 8121032777) (lf 8121032777))) (node (node (lf 1663115) (lf 3252619) (lf 7674584206371291693076) (lf 1663115)) (node (lf 11068532859376786243596) (lf 109961632350236) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502292496) (lf 1008908579568877626) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007251) (lf 1130488178931875862) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 3624304651) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 11543347244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 8486529204579442917448) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007261) (lf 1103478676869480486) (lf 2007261) (lf 2007261))) (node (node (lf 51129505521685) (lf 981890281211904064) (lf 8560226106682844512324) (lf 51129505521685)) (node (lf 141300197744817) (lf 1026937269984591924) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806339) (lf 136353669906516) (lf 6778806339) (lf 6778806339)) (node (lf 3440925) (lf 1130525565817438282) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3490133) (lf 8560289124092278980616) (lf 1335431)) (node (lf 10847144912193109418018) (lf 9060728938) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385855918090) (lf 1117015860944044086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 138001058430984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 3539325) (lf 828753600967917590) (lf 253969)) (node (lf 8707709974640019669132) (lf 119857237147676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 679955) (lf 900825485704495168) (lf 679955) (lf 679955)) (node (lf 958517) (lf 137999044313114) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 9329000500) (lf 855785095410728998) (lf 117108525670533)) (node (lf 11585104751532957843482) (lf 981879285223211052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 14227767372) (lf 6241820701) (lf 6241820701)) (node (lf 141303889002688) (lf 138001058709546) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214846491) (lf 1035937874518523976) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 125351439925300) (lf 6644392003) (lf 6644392003)) (node (lf 57731139018789) (lf 1117012562409242714) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244331) (lf 7231754255613330292744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 5682272791614206427148) (lf 4630618117)) (node (lf 7046832137) (lf 94568469331996) (lf 7046832137) (lf 7046832137)) (node (lf 59928820162629) (lf 7379562422871689527354) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324327) (lf 1103463281961631756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 900805692213133323) (lf 6493992588950267789338) (lf 1695903)) (node (lf 16040468655) (lf 94561624293420) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 8265123235300205346880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16645021926) (lf 138000118136864) (lf 16645021926) (lf 16645021926))) (node (node (lf 1515669) (lf 119856096297014) (lf 828759099868315690) (lf 1515669)) (node (lf 12953559197) (lf 105557411676212) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701855) (lf 15301640268) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459926) (lf 1105996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907571876035) (lf 1008908577555300406) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 1117015861346893920) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 7674539163777948139528) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3457387) (lf 909828289194442764) (lf 1368199)) (node (lf 837765199746654346) (lf 85770363125788) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731147) (lf 981886979388571706) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 936825696562053132) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 85770967695388) (lf 114361557975072) (lf 14026940557)) (node (lf 105564995961004) (lf 1116987273641377836) (lf 105564995961004) (lf 105564995961004)) (node (lf 2040033) (lf 12885934144) (lf 2040033) (lf 2040033)) (node (lf 1007675) (lf 1130496975964553252) (lf 1007675) (lf 1007675))) (node (node (lf 120407060603027) (lf 900822184887795723) (lf 999903583229689918) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 12885426228) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332689952801) (lf 9150566961834990714964) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 1103489673596534846) (lf 3178773) (lf 3178773))) (node (node (lf 6644129827) (lf 1035947770391609434) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 1116998268757737526) (lf 1646665) (lf 1646665)) (node (lf 1108016365787996386) (lf 137998776573974) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375425) (lf 7453232278088559411208) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 7453340364479616499720) (lf 548875)) (node (lf 125905692565667) (lf 15301959780) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035209) (lf 14227767350) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 137997836353544) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217805837) (lf 3449251) (lf 936849887495585812) (lf 42334217805837)) (node (lf 95119232770189) (lf 85769021128732) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 1035930175990972474) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 1130496975025029142) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 109955995041803) (lf 1044936279626416164) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 8412670155297269645356) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029609626) (lf 126457259802696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1810621) (lf 101166210834470) (lf 1810621) (lf 1810621))) (node (node (lf 86322065875085) (lf 12885426187) (lf 8560289160376162697290) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 116556688949300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 8486511200076538052698) (lf 7181459523) (lf 7181459523)) (node (lf 3178785) (lf 1130525566220091472) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3424599) (lf 6051198665889813790732) (lf 1597579)) (node (lf 126455045701766) (lf 16643981323) (lf 126455045701766) (lf 126455045701766)) (node (lf 113263322349706) (lf 15301640246) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288167125515646877738) (lf 1130511267736879112) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187979) (lf 3441023) (lf 882806692101259286) (lf 1187979)) (node (lf 3288719399) (lf 1008892085552283676) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 981890277923455040) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1130496975293464602) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 136348502523956) (lf 999900283486847014) (lf 3691175955)) (node (lf 105015911276699) (lf 123156845821996) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1026940568519524428) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 1130517867088445482) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 15435874356) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1117012562812010586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 7674512142180183867400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 6493947545257412608012) (lf 9463472261)) (node (lf 32438747504683) (lf 954848888547082268) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947140) (lf 8265006138411358617658) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324271) (lf 1130488178260787212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1140957193) (lf 954848891969896476) (lf 8560036932408750424090) (lf 1140957193)) (node (lf 12819226791) (lf 981879282806980652) (lf 12819226791) (lf 12819226791)) (node (lf 974943) (lf 981890280339488832) (lf 974943) (lf 974943)) (node (lf 206716307161204) (lf 138001460477984) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 32437539397651) (lf 126452897726518) (lf 8560172049193664806954) (lf 32437539397651)) (node (lf 35738356244527) (lf 119852807667764) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664121374) (lf 126452293746764) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178765) (lf 104465953628222) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 1008922874092453972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571875973) (lf 12482723894) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 125352782151780) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 6125057697579801018376) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188989885118226436) (lf 3211631) (lf 8560172032700990390284) (lf 1188989885118226436)) (node (lf 26941055131685) (lf 837755299711893532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 12482871354) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 1130485979774369812) (lf 974931) (lf 974931))) (node (node (lf 936845489248239752) (lf 900814492534374444) (lf 1044949469739221024) (lf 936845489248239752)) (node (lf 1466419) (lf 837764095804915756) (lf 1466419) (lf 1466419)) (node (lf 52233044189267) (lf 13422395464) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007709) (lf 138001058660388) (lf 1007709) (lf 1007709))) (node (node (lf 120409073868947) (lf 1026922976333217803) (lf 936856486981271620) (lf 120409073868947)) (node (lf 105565935583406) (lf 1026930672914726964) (lf 105565935583406) (lf 105565935583406)) (node (lf 12986944728738600452128) (lf 1008922871877861460) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162391) (lf 1130517868430622782) (lf 3162391) (lf 3162391))) (node (node (lf 15235063971) (lf 14630871130) (lf 15235063971) (lf 15235063971)) (node (lf 7047094345) (lf 109958276907062) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 134701181263908) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522881) (lf 8781397851398063046664) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 9518817198302440800260) (lf 3211601) (lf 8781505937789120135176) (lf 9518817198302440800260)) (node (lf 1026915284114751620) (lf 15436177510) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 1035947767908483126) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093896) (lf 1103473177297993736) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 8560226080294565445652) (lf 81000834017453136398098442)) (node (lf 130304007577765) (lf 8412670146501176623132) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329702032) (lf 1116994970223198266) (lf 123159329702032) (lf 123159329702032)) (node (lf 1859795) (lf 1130507970141470742) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 116557292929076) (lf 828755801064947750) (lf 46732801187861)) (node (lf 16644571321) (lf 9150539918246993887276) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 136352864600136) (lf 6510321755) (lf 6510321755)) (node (lf 69826975096895) (lf 1130514568285077542) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 121506572181645) (lf 105561572507659) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620096901296) (lf 14630469684) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369789603) (lf 1008926171754922074) (lf 15369789603) (lf 15369789603)) (node (lf 3326241) (lf 1130534362313244752) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 828743704692031500) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1138814) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 1117019159478976566) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1130517864806744072) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 9060122635) (lf 1044936278686892054) (lf 1695889)) (node (lf 4228243499) (lf 1026906485403975708) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 105560230428736) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1130511268944838682) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 102263641554998) (lf 8560145025396877279270) (lf 10134659209)) (node (lf 9224227824150620029082) (lf 9150611975841031946284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 119855223881804) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 134702523875376) (lf 3293443) (lf 3293443))) (node (node (lf 6375596055) (lf 116557561364556) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 8456585268) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474425509) (lf 1035951066711900256) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178801) (lf 7453160220494521352200) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 855760899175350284) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 10469408796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 105565599039546) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503584176538181550126) (lf 1103473177566429196) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731785) (lf 1008892087498440732) (lf 999900282681540634) (lf 2214731785)) (node (lf 1450033) (lf 11543150636) (lf 1450033) (lf 1450033)) (node (lf 15101239497) (lf 125357211287616) (lf 15101239497) (lf 15101239497)) (node (lf 17249018089) (lf 134704133701664) (lf 17249018089) (lf 17249018089))) (node (node (lf 50031738707987) (lf 9329000502) (lf 1044936280431722544) (lf 50031738707987)) (node (lf 69823350956087) (lf 442420) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708908190) (lf 16643981388) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293453) (lf 138002266783818) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516209168) (lf 116555346771979) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026930679425286276) (lf 105558217064502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 136354877866086) (lf 7986864231) (lf 7986864231)) (node (lf 3440955) (lf 7231862342004387381256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3342703) (lf 7674521155976508391444) (lf 1138699)) (node (lf 59926403964941) (lf 8043645193033766928412) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 954865384040333370) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 1130496974890811412) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 1035922481355735084) (lf 7010510435711887654948) (lf 1812127763)) (node (lf 3557187603) (lf 8412580083304722071596) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 9150539933640156676168) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056429) (lf 1103496268921569316) (lf 2056429) (lf 2056429))) (node (node (lf 8043618171440365453450) (lf 102263910383674) (lf 999913478834339920) (lf 8043618171440365453450)) (node (lf 105015844126878) (lf 119852807847988) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321425) (lf 125358553464916) (lf 15101321425) (lf 15101321425)) (node (lf 3293463) (lf 1103496271069052996) (lf 3293463) (lf 3293463))) (node (node (lf 12013887651) (lf 119855223881739) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 119852807847990) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 138001460928574) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227973) (lf 828759097586614280) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8560172030501967134728) (lf 1335429)) (node (lf 3691307043) (lf 126453166358630) (lf 3691307043) (lf 3691307043)) (node (lf 58829979639883) (lf 119855223881782) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930565173323) (lf 1103478674856214536) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 702640716170477700) (lf 3416479) (lf 828747003898052630) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 954848891365916700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 1116994970625966138) (lf 5704933443) (lf 5704933443)) (node (lf 2007157) (lf 1130517865746268182) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 123154362794036) (lf 828759099599880230) (lf 10537312403)) (node (lf 34638576050203) (lf 8486484153190006341676) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 1008922871206674508) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 1103509463195516966) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282651873420) (lf 1008916276754251848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 123152416636980) (lf 614467) (lf 614467)) (node (lf 57731139264581) (lf 1035947768177016922) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309863) (lf 1103512766159634536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 7674512144379207122956) (lf 2483101701)) (node (lf 7046750217) (lf 7084324429206577840156) (lf 7046750217) (lf 7046750217)) (node (lf 51132458688581) (lf 8456585270) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 1130531058946473992) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302663) (lf 136348502523915) (lf 765696601867157530) (lf 1302663)) (node (lf 7449600047) (lf 10469851164) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509764628) (lf 8412670166292385923136) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 974951) (lf 1130531060154433562) (lf 974951) (lf 974951))) (node (node (lf 1237129) (lf 116557292929078) (lf 8191291208715307974694) (lf 1237129)) (node (lf 12953559227) (lf 1116987273641803820) (lf 12953559227) (lf 12953559227)) (node (lf 6510338127) (lf 15033172044) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 1130514568956166192) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 123154631229516) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 864793387331960886) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 1117015860944126048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 6125012661583527231496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 828755799320117260) (lf 13221666949)) (node (lf 102816082665643) (lf 1026906483658768412) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 900822187169611834) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 1130500272888872972) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436088337) (lf 10469212171) (lf 101166210138144) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 1008900880973873196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745097) (lf 1035933475868033088) (lf 1745097) (lf 1745097)) (node (lf 2056315) (lf 138004279394336) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897410068490) (lf 136348770959414) (lf 8560226095687728234544) (lf 85232590957989897410068490)) (node (lf 69823216705567) (lf 12482723892) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610177917086) (lf 8412697198885266473044) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244303) (lf 134705074077790) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 1117009264881107028) (lf 2886000675) (lf 2886000675)) (node (lf 598083) (lf 1026926274868150326) (lf 598083) (lf 598083)) (node (lf 128108608643239) (lf 136347898544234) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244351) (lf 6494001586253917896712) (lf 3244351) (lf 3244351)))) (node (node (node (lf 614411) (lf 3424627) (lf 765693303332274196) (lf 614411)) (node (lf 11068262641749675245580) (lf 864776898818342940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395977) (lf 119859250413626) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 1103496267847827476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 11543085067) (lf 828755800930730020) (lf 10403094675)) (node (lf 12550824099) (lf 109962706092076) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 981894678385999944) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105581) (lf 1103509463061299236) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 102263642112058) (lf 1071984267011932264) (lf 18143888236557)) (node (lf 175926223028256) (lf 622644) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 1035944470984310868) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277083) (lf 1130531062973005892) (lf 3277083) (lf 3277083))) (node (node (lf 3557072931) (lf 15033491552) (lf 3557072931) (lf 3557072931)) (node (lf 14027399365) (lf 7114162230) (lf 14027399365) (lf 14027399365)) (node (lf 7047274569) (lf 138004682154094) (lf 7047274569) (lf 7047274569)) (node (lf 3293511) (lf 8560081958509419560968) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 1044936277747367944) (lf 286725)) (node (lf 3557072901) (lf 123154631475296) (lf 3557072901) (lf 3557072901)) (node (lf 128106595131529) (lf 1008922871206674486) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 1130485978969063432) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3375481) (lf 828753600833699860) (lf 1155085)) (node (lf 97318390292645) (lf 954848888547278876) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502259728) (lf 1026922976736215098) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 137998775877654) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 102258474123275) (lf 8560081973902582349860) (lf 14161207443)) (node (lf 1387172460461588500) (lf 1116987273641558060) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 125357748158536) (lf 120410684874907) (lf 120410684874907)) (node (lf 2007229) (lf 1130500274633703462) (lf 2007229) (lf 2007229))) (node (node (lf 51129505521677) (lf 1008911878707740736) (lf 8560289157077627813956) (lf 51129505521677)) (node (lf 106115557171377) (lf 116555346772020) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806307) (lf 14228111444) (lf 6778806307) (lf 6778806307)) (node (lf 3473693) (lf 1130531063375659082) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3539285) (lf 5534689831825006821388) (lf 1597575)) (node (lf 127005338427555) (lf 8456585227) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291233317385788735498) (lf 123153758814262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 1103486371437723656) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385041) (lf 3359103) (lf 7010510428015306260502) (lf 385041)) (node (lf 8707709976289488437388) (lf 981870489130188828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 109964048269376) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 1130493676758532122) (lf 2040053) (lf 2040053))) (node (node (lf 954848892909928580) (lf 1105972) (lf 882806693175001126) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 8412724198492798189612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 1117009263874179148) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 1130507971483648042) (lf 3162371) (lf 3162371))) (node (node (lf 2214846487) (lf 109960223342664) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 15301640244) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 119855224012890) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260715) (lf 7674476113383164837896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 6051225687487578062860) (lf 2483200005)) (node (lf 1333122667527847972) (lf 774704906270769180) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388872717) (lf 864793388137316410) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 666609718919331852) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 900805696709787676) (lf 6272640667264605274138) (lf 1695919)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 778323) (lf 8486484164185122619456) (lf 778323) (lf 778323)) (node (lf 2039929) (lf 138000520839200) (lf 2039929) (lf 2039929))) (node (node (lf 1515657) (lf 123154362794038) (lf 855785095679164458) (lf 1515657)) (node (lf 12684992669) (lf 109955995058228) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 1117018059967332428) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 1103509463866605616) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293663) (lf 622603) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182403) (lf 1026922976333217846) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 126459138850916) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 882780298318970888) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3506539) (lf 936849886958714892) (lf 1122313)) (node (lf 837764100167843978) (lf 7084387479601361141788) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 778319) (lf 1008908577555447866) (lf 778319) (lf 778319)) (node (lf 958547) (lf 1130517865075179532) (lf 958547) (lf 958547))) (node (node (lf 11879456905) (lf 85770362912779) (lf 127555697704992) (lf 11879456905)) (node (lf 97318457409680) (lf 94566456148012) (lf 97318457409680) (lf 97318457409680)) (node (lf 2040009) (lf 1116998269160849472) (lf 2040009) (lf 2040009)) (node (lf 2056411) (lf 1103478676735262756) (lf 2056411) (lf 2056411))) (node (node (lf 120409073885339) (lf 954865381221548043) (lf 1044939579503476798) (lf 120409073885339)) (node (lf 106115691405487) (lf 109956263641140) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332555735073) (lf 981901275455766612) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195157) (lf 1130511271360757822) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 119853881704459) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 105561572507702) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 137999045009434) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408193) (lf 7674593206973476683784) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 7674701293364533772296) (lf 286739)) (node (lf 125905692565637) (lf 125353386295396) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 116556688949302) (lf 15638012041) (lf 15638012041)) (node (lf 136355080093924) (lf 1103472077786349576) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 1044936278552674324) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 10469605404) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912791167120) (lf 126456320278586) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023603) (lf 1130500273559961622) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 109960491499572) (lf 8560145024297365651492) (lf 1220629)) (node (lf 11437512784544503578662) (lf 8486457131592242069548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 13422641224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445858999802391134396) (lf 138001058676774) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 103914386186389) (lf 1116998269764829248) (lf 8560289163674697580624) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 1008926169741606964) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181459491) (lf 1008926170412744794) (lf 7181459491) (lf 7181459491)) (node (lf 3211553) (lf 1103509466014089296) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3490135) (lf 6124985642184786214924) (lf 1335443)) (node (lf 126455515504774) (lf 16644137080) (lf 126455515504774) (lf 126455515504774)) (node (lf 119860593516682) (lf 125352782102582) (lf 119860593516682) (lf 119860593516682)) (node (lf 109412288176132714901618730) (lf 1130514566271811592) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187975) (lf 3473791) (lf 909828289865531414) (lf 1187975)) (node (lf 4228259887) (lf 123155772080156) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1008911876090331200) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 1130500273828397082) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691241495) (lf 136348770959412) (lf 1044936279760633894) (lf 3691241495)) (node (lf 105015911211163) (lf 1008900882987483180) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 119853881704524) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 1130525563669954602) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 109960223506504) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 126452293746740) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 1026943867457142880) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457325) (lf 8191020976244990836744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 828747003226963980) (lf 10000343173)) (node (lf 58827831877675) (lf 1008892084880834588) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344237589254090412032012) (lf 8412580091001303466042) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291535) (lf 137998104789004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731789) (lf 954848888546885643) (lf 6494019610548032061466) (lf 2214731789)) (node (lf 16040452263) (lf 1008900880973856812) (lf 16040452263) (lf 16040452263)) (node (lf 778263) (lf 1008911876761583680) (lf 778263) (lf 778263)) (node (lf 206716307144808) (lf 134703328296992) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 50029725442067) (lf 126453166161974) (lf 855785096081817648) (lf 50029725442067)) (node (lf 69823350956091) (lf 123151745204276) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 868428) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 134702926594110) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225564) (lf 1026937272333533268) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182341) (lf 1116994970222805046) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 136354743648356) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 6493992579054663139336) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9731907717) (lf 3244399) (lf 8560226075896518934540) (lf 9731907717)) (node (lf 26941055131661) (lf 102265050841116) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 102263037722682) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 1130488178797658132) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 900814492802809900) (lf 6272640672762163413028) (lf 1204243)) (node (lf 3691421747) (lf 102266124582956) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 1117002666804346952) (lf 52233044189211) (lf 52233044189211)) (node (lf 893021) (lf 1130507971080994852) (lf 893021) (lf 893021))) (node (node (lf 6862900449933387776138) (lf 1035930177937129530) (lf 999906881764573252) (lf 6862900449933387776138)) (node (lf 105565935583390) (lf 13422362676) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401323032608) (lf 123159530176596) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3211543) (lf 1130525565012131902) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 1117012562409111563) (lf 11476983971) (lf 11476983971)) (node (lf 5436416009) (lf 13422362678) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365720846502) (lf 137999850315814) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3547567) (lf 7010528434717234380808) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7453367386077380771848) (lf 1106053)) (node (lf 125355399856260) (lf 1117019160754192486) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060803) (lf 119853881704502) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080077512) (lf 1130494775062216712) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293082253) (lf 3219847) (lf 8560289130689348747284) (lf 95118293082253)) (node (lf 130304007577741) (lf 8486457122796149047324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 102263037968442) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1130511268676403222) (lf 1859763) (lf 1859763))) (node (node (lf 46732801122309) (lf 116553870114827) (lf 7010528451209908797478) (lf 46732801122309)) (node (lf 1531963) (lf 954857687458938924) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 13422805064) (lf 6241869909) (lf 6241869909)) (node (lf 69826438225983) (lf 1103496269055787046) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846763051944411276) (lf 954873081225707592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 1117012562409111604) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1026940568922259546) (lf 15504007363) (lf 15504007363)) (node (lf 3211559) (lf 1103509466953613406) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3473755) (lf 7010429357724455305228) (lf 1089541)) (node (lf 7046750245) (lf 136348502573176) (lf 7046750245) (lf 7046750245)) (node (lf 51132727140427) (lf 126452293746742) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 1103503963624030216) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 9060139019) (lf 7674728322658879438870) (lf 1302667)) (node (lf 7449468971) (lf 1035913683316555804) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879364) (lf 12885524544) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523800679) (lf 1130514567479771162) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376981) (lf 102263909990454) (lf 7674728331454972461094) (lf 12416376981)) (node (lf 9224227824150619963546) (lf 1026915281496997932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1026943867054456908) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 138001058758704) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 119852807847947) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 16643981364) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132933) (lf 126458870415456) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244337) (lf 7674521149379438624776) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 828752500785184780) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 85767007682588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 1130494775330652172) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473609) (lf 1008892084880637963) (lf 7674701303260138422298) (lf 3288473609)) (node (lf 4362477615) (lf 1116987273641361452) (lf 4362477615) (lf 4362477615)) (node (lf 16711950549) (lf 1026926276613275712) (lf 16711950549) (lf 16711950549)) (node (lf 17249018041) (lf 138002668584992) (lf 17249018041) (lf 17249018041))) (node (node (lf 85231410240267290920763402) (lf 442379) (lf 1071957878195994672) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 8456159284) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269373598) (lf 1032268) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326221) (lf 134704134553680) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 116557561544788) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 954868679756480566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 15436071014) (lf 7449927719) (lf 7449927719)) (node (lf 3473723) (lf 7674584199774221926408) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106507) (lf 3482023) (lf 6125012668180596998164) (lf 106507)) (node (lf 26941055082509) (lf 8486367050803601473564) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8265123232001670463546) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 1130500273425743892) (lf 811091) (lf 811091))) (node (node (lf 3422773267) (lf 1035922481624170540) (lf 7674593222366639472676) (lf 3422773267)) (node (lf 3959873587) (lf 864785693569187884) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 981894677043822664) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056413) (lf 1130517866685792292) (lf 2056413) (lf 2056413))) (node (node (lf 8043618172539877081226) (lf 12482723851) (lf 1044949475108126800) (lf 8043618172539877081226)) (node (lf 1581121) (lf 123151745384500) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 9150611997831264501844) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162395) (lf 1103503967650562116) (lf 3162395) (lf 3162395))) (node (node (lf 15235113123) (lf 119856096591962) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 123151745384502) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274597) (lf 138002266234954) (lf 7047274597) (lf 7047274597)) (node (lf 3162439) (lf 7010555456314998652936) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 8191291192222633558024) (lf 1597573)) (node (lf 3691372583) (lf 868363) (lf 3691372583) (lf 3691372583)) (node (lf 58829979607107) (lf 1026943867054456886) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 1130500272620437512) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 774698310208405636) (lf 3441021) (lf 999881586956828694) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 8265123215508996046876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 900825483691229248) (lf 5704933395) (lf 5704933395)) (node (lf 991349) (lf 1130525562327777302) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 125351036878859) (lf 7674638259462424887334) (lf 117108525670547)) (node (lf 32439015923739) (lf 981879283881033772) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321741) (lf 1026937269984591948) (lf 6510321741) (lf 6510321741)) (node (lf 17249018081) (lf 1130531060959739942) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 1008916274136809483) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 15033172020) (lf 680003) (lf 680003)) (node (lf 59930162520133) (lf 126458467762266) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457321) (lf 1130534363923857512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 8191020978444014092300) (lf 4630585349)) (node (lf 3288637449) (lf 8043555121041219354652) (lf 3288637449) (lf 3288637449)) (node (lf 59928551710789) (lf 16643981366) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 1103512759717183496) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 85771235524636) (lf 855768595756744730) (lf 1433735)) (node (lf 11879702699) (lf 85770363551772) (lf 11879702699) (lf 11879702699)) (node (lf 14295916741) (lf 954868681233039424) (lf 14295916741) (lf 14295916741)) (node (lf 7986798647) (lf 1130534358689366042) (lf 7986798647) (lf 7986798647))) (node (node (lf 1515671) (lf 116553870131211) (lf 8560226090190170095654) (lf 1515671)) (node (lf 12685107373) (lf 94566456573996) (lf 12685107373) (lf 12685107373)) (node (lf 8523620447) (lf 1117015860944044108) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 1103496269726875696) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 125351037075467) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 900822184887795766) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003074085041039229124) (lf 123153758896224) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391797) (lf 6493947543058389352456) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 7674611223571009454092) (lf 13221798021)) (node (lf 102815948431523) (lf 1035913683047727132) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 109963645616186) (lf 7449747535) (lf 7449747535)) (node (lf 16040706222) (lf 138001058463756) (lf 16040706222) (lf 16040706222))) (node (node (lf 5436219409) (lf 10470121500) (lf 936839987327189024) (lf 5436219409)) (node (lf 106114751783085) (lf 1026915279751790636) (lf 106114751783085) (lf 106114751783085)) (node (lf 2040021) (lf 12885770304) (lf 2040021) (lf 2040021)) (node (lf 1040507) (lf 138004682096672) (lf 1040507) (lf 1040507))) (node (node (lf 102815008792731) (lf 9060728886) (lf 882809992917844030) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 1026926274868150324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 8486484175180238897236) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 138003608961118) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 116557293273172) (lf 3422871587) (lf 3422871587)) (node (lf 647241) (lf 1035933474257109046) (lf 647241) (lf 647241)) (node (lf 135805726957799) (lf 16644030584) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277119) (lf 828753600028393480) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155211) (lf 3473779) (lf 101165002129428) (lf 1155211)) (node (lf 11068532859376786292772) (lf 900805692481929244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750395921) (lf 981886981804605498) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 1130517865612050452) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 11543863340) (lf 7010528450110397169700) (lf 12013707411)) (node (lf 12550824083) (lf 954857684640301100) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 8412724213885960978504) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105565) (lf 1103512761596231716) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521691) (lf 102263910547514) (lf 7674755369545411149892) (lf 51129505521691)) (node (lf 175926222913568) (lf 136347495530548) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 14227947604) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 1130534361507938372) (lf 3293467) (lf 3293467))) (node (node (lf 29140078338083) (lf 15033171979) (lf 29140078338083) (lf 29140078338083)) (node (lf 128107132035269) (lf 622646) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 1103458883646619656) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 855785093397463048) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 1071957875511640072) (lf 548869)) (node (lf 6778429477) (lf 1035953267949748324) (lf 6778429477) (lf 6778429477)) (node (lf 15638077641) (lf 1026937269984591926) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 1130488177992351752) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 42334217707533) (lf 3408249) (lf 7674593213570546450452) (lf 42334217707533)) (node (lf 97318390292621) (lf 1008892084881031196) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 125356808634426) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 1130493676490096662) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 105557411659787) (lf 855785095276511268) (lf 12013756563)) (node (lf 34638307680295) (lf 94566456328236) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 9150611991234194735176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1941725) (lf 101166210785318) (lf 1941725) (lf 1941725))) (node (node (lf 10478164982626875817996) (lf 1035933476472012864) (lf 8781695121958818873412) (lf 10478164982626875817996)) (node (lf 141300197695665) (lf 14227767348) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 1117009264277127252) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 1130534361910591562) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3359063) (lf 5682263784414951669772) (lf 1204363)) (node (lf 95668720124038) (lf 9329164394) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410416439491) (lf 1035953265466703926) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176133265261609034) (lf 1130507969201946632) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385035) (lf 3383707) (lf 7674593214670058078230) (lf 385035)) (node (lf 1433647) (lf 8412724189696705167388) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 900825487046672448) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 1130494776270176282) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 425995) (lf 909828290939273254) (lf 1237015)) (node (lf 105016045559979) (lf 8486511174787770613804) (lf 105016045559979) (lf 105016045559979)) (node (lf 105180088500219139439820828) (lf 116556688949324) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3187075) (lf 1130511270018580522) (lf 3187075) (lf 3187075))) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1117018059967332404) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 136354072559706) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309867) (lf 5534689829625983565832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 6125012663782550487052) (lf 4630683653)) (node (lf 1333122667527831560) (lf 85765531271196) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928820162573) (lf 7822284280641524072506) (lf 59928820162573) (lf 59928820162573)) (node (lf 61030076833839) (lf 1130484879725854732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 85767007469579) (lf 828753601236353050) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 94563100688428) (lf 12819226795) (lf 12819226795)) (node (lf 6376022039) (lf 981890278997311552) (lf 6376022039) (lf 6376022039)) (node (lf 1693419988264583272) (lf 16443179040) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101165137297544) (lf 123151745204235) (lf 909828291207708714) (lf 101165137297544)) (node (lf 1564735) (lf 5100716084) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 125352782102604) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260681) (lf 1130531061630828592) (lf 3260681) (lf 3260681))) (node (node (lf 53330676293661) (lf 981901276059746388) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 1035930175722176566) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 15301689444) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 936823494652723208) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899020805) (lf 3539307) (lf 1044936278015803404) (lf 4899020805)) (node (lf 837765199679471754) (lf 837755297698627612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 909391) (lf 1035930175722324026) (lf 909391) (lf 909391)) (node (lf 1007735) (lf 1130525561656688652) (lf 1007735) (lf 1007735))) (node (node (lf 14026940553) (lf 85771236130844) (lf 936856480001851424) (lf 14026940553)) (node (lf 105564995960976) (lf 7084387488397454164012) (lf 105564995960976) (lf 105564995960976)) (node (lf 136354475966664) (lf 954873077803089992) (lf 136354475966664) (lf 136354475966664)) (node (lf 2056379) (lf 1130500274499485732) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776339) (lf 981886982408585274) (lf 1071961177267748926) (lf 102815008776339)) (node (lf 106115691405471) (lf 954873077803057204) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348688) (lf 8412724220483030745172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227925) (lf 1130514569895690302) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 119856096428122) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 109956263641142) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999206) (lf 16845283360) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440961) (lf 8191102041038283653128) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 8191210127429340741640) (lf 548883)) (node (lf 94569074278532) (lf 126453166194790) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 1008926169741606966) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108541542600) (lf 1130493675550572552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 7674728321559367811092) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 85770363306012) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751184) (lf 1035930177333149754) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056419) (lf 134702523662358) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465171) (lf 5100699659) (lf 8560172045895129923620) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 954857686116761644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 1117002666804592712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975227999) (lf 1130507971215212582) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 121506572230797) (lf 1116998270033264704) (lf 8781695128555888640080) (lf 121506572230797)) (node (lf 1153027620231151792) (lf 1026940568519524404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504023779) (lf 123159932829786) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 1130531063778312272) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3359067) (lf 6272559594774731063308) (lf 1597587)) (node (lf 1035923583015338118) (lf 1106046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860392116362) (lf 126450951569462) (lf 119860392116362) (lf 119860392116362)) (node (lf 1941613) (lf 1103496267042521096) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 3506559) (lf 936849887629803542) (lf 1302673)) (node (lf 7449485359) (lf 1026906484061798428) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1026926274868248640) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 138001058578458) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252030385236402194) (lf 9060728884) (lf 1071957877524906022) (lf 1252030385236402194)) (node (lf 102816351084699) (lf 1026915280154820652) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 14630469708) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1130531061228175402) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 109959619084299) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 868404) (lf 1613893) (lf 1613893)) (node (lf 130307766132963) (lf 125359358771296) (lf 130307766132963) (lf 130307766132963)) (node (lf 3506477) (lf 7010438362724686807048) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 7010456379322219577356) (lf 11074084997)) (node (lf 58827831894059) (lf 1026906483658752028) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114947084) (lf 8486367067296275890234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 1103472078054785036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 954848892238331932) (lf 828755800259641370) (lf 3288473613)) (node (lf 16040583343) (lf 1026915279751774252) (lf 16040583343) (lf 16040583343)) (node (lf 974871) (lf 123158187999296) (lf 974871) (lf 974871)) (node (lf 16712130793) (lf 138001863180320) (lf 16712130793) (lf 16712130793))) (node (node (lf 50031738724379) (lf 9060565046) (lf 882806693846089776) (lf 50031738724379)) (node (lf 35738356211759) (lf 125351036895284) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 136347495776332) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 138001461477438) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 1035944471588290644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276696404162) (lf 102263037575222) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927779) (lf 15301853284) (lf 7449927779) (lf 7449927779)) (node (lf 3359035) (lf 828752500516749320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490069641) (lf 3285391) (lf 5682272796012252938260) (lf 13490069641)) (node (lf 24741897609229) (lf 837755301054070812) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 954865382698156090) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 137998641659924) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 94567328743468) (lf 6494001601647080685604) (lf 1543675923)) (node (lf 3959857203) (lf 837764097147093036) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 8265096218100487585864) (lf 51133398212635) (lf 51133398212635)) (node (lf 1711434936395595868) (lf 1103489671851704356) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8043492070650799079562) (lf 1035930178205564986) (lf 1044942878038360132) (lf 8043492070650799079562)) (node (lf 864796144299262110) (lf 1117002666804314164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321437) (lf 9150593983432754987092) (lf 15101321437) (lf 15101321437)) (node (lf 3227927) (lf 1130531062570352702) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 1117012563684425818) (lf 12013854883) (lf 12013854883)) (node (lf 7047028745) (lf 109959619084342) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 138000118751274) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7231889363602151653384) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7674728314962298044424) (lf 1138821)) (node (lf 125355869642884) (lf 126452897923174) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829040083011) (lf 14630469686) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030211084363) (lf 1103475376321282056) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293049477) (lf 3375485) (lf 693636808134836246) (lf 95118293049477)) (node (lf 103915460010125) (lf 954848890023739420) (lf 103915460010125) (lf 103915460010125)) (node (lf 696403) (lf 136351925076026) (lf 696403) (lf 696403)) (node (lf 1728691) (lf 1130514567211335702) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 116557561364532) (lf 7453250308979743342630) (lf 10182836931262867980292)) (node (lf 34638576115755) (lf 8265123224305089069100) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 1117002667207360584) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544902529118) (lf 1130517866820010022) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990878240020267148) (lf 954873081494143048) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 119855223881780) (lf 565315) (lf 565315)) (node (lf 15504007331) (lf 125358956118106) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 1130531064717836382) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3490139) (lf 7231790286609372577804) (lf 872488965)) (node (lf 3288653833) (lf 136348771008632) (lf 3288653833) (lf 3288653833)) (node (lf 59928820162635) (lf 868406) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 1130525561388253192) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433739) (lf 102263641554955) (lf 8560226081394077073430) (lf 1433739)) (node (lf 4228243495) (lf 126454307012636) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 105561572606016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040503) (lf 1130517866014703642) (lf 1040503) (lf 1040503))) (node (node (lf 1237141) (lf 109960223064118) (lf 8191237165519779430438) (lf 1237141)) (node (lf 9224218816401005428890) (lf 126455380754476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338139) (lf 1035951066443415628) (lf 6510338139) (lf 6510338139)) (node (lf 3350935) (lf 1130507971886301232) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 119856096297036) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1032244) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132901) (lf 1035951068054077536) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 8191029983444245594120) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 828753600296828940) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 954848888547098652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 864793391492759610) (lf 5436465227) (lf 5436465227)) (node (lf 16040902862) (lf 1130496974353940492) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957257) (lf 1008892087766876188) (lf 7674755346455666966554) (lf 5435957257)) (node (lf 4362477613) (lf 94566456131628) (lf 4362477613) (lf 4362477613)) (node (lf 1843413) (lf 1035933474525855808) (lf 1843413) (lf 1843413)) (node (lf 16712016057) (lf 134705073340448) (lf 16712016057) (lf 16712016057))) (node (node (lf 85232590831888008332066826) (lf 1138742) (lf 7674728336952530599984) (lf 85232590831888008332066826)) (node (lf 69823216705591) (lf 864793387331960884) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708908190) (lf 136347898544204) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 114361558327376) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 981890277923356726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798886) (lf 16643981418) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 8560027915313891016712) (lf 3506491) (lf 3506491)))) (node (node (node (lf 221195) (lf 3359091) (lf 6272586620770541846548) (lf 221195)) (node (lf 59926672416805) (lf 864776897476165660) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978771065200842) (lf 8486484160886587736122) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 811059) (lf 1130507970007253012) (lf 811059) (lf 811059))) (node (node (lf 5570256915) (lf 94565113888779) (lf 8560036937906308562980) (lf 5570256915)) (node (lf 3691405347) (lf 105564659515436) (lf 3691405347) (lf 3691405347)) (node (lf 104576584825608357357961290) (lf 119860189937736) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056381) (lf 1103503965503078436) (lf 2056381) (lf 2056381))) (node (node (lf 1286173) (lf 12483387450) (lf 1071971072872398928) (lf 1286173)) (node (lf 35738356162593) (lf 125351037075508) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305041) (lf 1026937271729553492) (lf 15101305041) (lf 15101305041)) (node (lf 3195163) (lf 1130525565414785092) (lf 3195163) (lf 3195163))) (node (node (lf 8338730055520019054755) (lf 1035951068658057312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 125351037075510) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 138002668888144) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211591) (lf 7231916385199915925512) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 8560226073697495678984) (lf 1138823)) (node (lf 6912663591) (lf 1138794) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 123152416636982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 134702523547656) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 774704907479523466) (lf 3473789) (lf 6272631657866327261206) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 8486484144393913319452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 745555) (lf 7822320312737077985344) (lf 745555) (lf 745555)) (node (lf 958565) (lf 1130531059885998102) (lf 958565) (lf 958565))) (node (node (lf 10537312389) (lf 126452897726516) (lf 8560081975002093977638) (lf 10537312389)) (node (lf 11585104751532957909034) (lf 119858310889516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 1035944469373550668) (lf 6510321693) (lf 6510321693)) (node (lf 17249018049) (lf 1130534359494672422) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651824268) (lf 1008916277022687304) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 811075) (lf 1117015860944044084) (lf 811075) (lf 811075)) (node (lf 55531981545509) (lf 1035947769519194202) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162411) (lf 5460866824533992112136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 7046832165) (lf 8412490002516081475612) (lf 7046832165) (lf 7046832165)) (node (lf 42336231399437) (lf 1032246) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906668716) (lf 1130534357481406472) (lf 15906668716) (lf 15906668716))) (node (node (lf 1695879) (lf 85770967105564) (lf 6125057707475405668378) (lf 1695879)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 14832804037) (lf 116561118134336) (lf 14832804037) (lf 14832804037)) (node (lf 974903) (lf 137999715434528) (lf 974903) (lf 974903))) (node (node (lf 12416360585) (lf 116557561364534) (lf 8560289140584953397286) (lf 12416360585)) (node (lf 12685107357) (lf 136350985551916) (lf 12685107357) (lf 12685107357)) (node (lf 6510338079) (lf 123153758814284) (lf 6510338079) (lf 6510338079)) (node (lf 3383707) (lf 936845487771353136) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 7114162187) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 102259682132022) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 136354475212896) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 7010456377123196321800) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3391851) (lf 828759097855049740) (lf 1122439)) (node (lf 6862972516324592599178) (lf 85769020948508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 647243) (lf 900822188511789114) (lf 647243) (lf 647243)) (node (lf 131407076245678) (lf 1130507969470382092) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1116978478555529244) (lf 999890383049900064) (lf 9731940489)) (node (lf 106114751766673) (lf 94565113970732) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950537) (lf 105561572851776) (lf 16711950537) (lf 16711950537)) (node (lf 1007723) (lf 1103473179177041956) (lf 1007723) (lf 1007723))) (node (node (lf 120407194837147) (lf 864793392365174842) (lf 909831590682116158) (lf 120407194837147)) (node (lf 96114251527134608856825886) (lf 1035933474257109044) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690051153) (lf 981901274113589332) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293455) (lf 134705745166440) (lf 3293455) (lf 3293455))) (node (node (lf 6644097059) (lf 116556688949259) (lf 6644097059) (lf 6644097059)) (node (lf 843849) (lf 105560230330422) (lf 843849) (lf 843849)) (node (lf 131407277777063) (lf 134699302215688) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 7010510420318724866056) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1269899) (lf 3506547) (lf 855765297221861396) (lf 1269899)) (node (lf 11068532859376786292748) (lf 8265042150715703230492) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 101553310987325458780586000) (lf 1008908578226700346) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 1130525562193559572) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 828759099465662500) (lf 14161191059)) (node (lf 1387172460461703204) (lf 1026915279751970860) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 123158724870216) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105533) (lf 1130534359360454692) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 900825487650652224) (lf 8560199085085080240196) (lf 15944730714125)) (node (lf 106115691421881) (lf 8456339508) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 1117009263874359380) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 1130517869235929162) (lf 3375389) (lf 3375389))) (node (node (lf 55528894275619) (lf 15033524320) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912455598217) (lf 136347495530550) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032805) (lf 1130480481410842632) (lf 8121032805) (lf 8121032805)) (node (lf 3457353) (lf 882806691161735176) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p39106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a26373807300ee01e47538f0103724a22977c0d91d811c9e3958e891ec2119c15780a90eae1c9c3c58ec10dce1b941b5837503a215742a884cd1e314bb63118f12a5d71b94266855b1e314ba606e80a8a5cf0bfc9008320a5cb229c3e752e381860dca970c6e525bf020c21652dd81b2035470552d78d1e1a1c2f292d71db54b6e35182ff242a1b2296cc1a503563a8a96bc5cb1ba14b561358e50a5a7175478952d1912a1d32967c5d51d4d46c633d86ef236221da966c73f0e354b2e34e873f242d4b2607192c780aa0262962d2bb25794b0e44a87a0a583068c0bd80a9011e4afe3ab88930e954af603e804b01314aee37b86f5257304cc0cc52b78dee1bd4025804d03394aae23592aa8e6f1ff405487370ec14ad63ad80a8a5670e5c958c0a907c21d6c957c8830ff14ab60ea8266a55701f4954c6e508594a9e372855aa54b1b9c03b80791d5a3c84944c7cd058e4a1e0168266a477068c0d28ead24763a32937c623073613cc212525380fe48ea395cf61250e1caa8e2c04f238928f606e845d0f6d1cae93792450596018c37b86f50dce1b941b98227016a030c0d081c1037200c40ea81e5033610c4944872b1d8a3ab472d8ee71e423d0c79d817b09e609bc51e472ba52e4a94929872b04d609b47285253855e3b447308eb51f0603640bd846924a54a9637b86f503361b9472b8ee31d563b0c7948f2d04ea05ec2798a3ca51306f405a924525123a2a943c2cb00c648a494352a38dee1bc4373839306d54a6e94d80a8a543220c3b7529f99c633743218cd8a53b1dbc441875aa5371cc43ae47b781521d7c16d87358e6a1eda94cc6231d2d4a5e03b80791d554a5602a820ea527224c3b55291840e2b4a91cd2390e814a1e943928f85964a3603182268ef721bc3bd472b856a01e437284630c462c7412a87a10e561d6405480d91d4613cc76c528b85964942944c02d249e00c437280c3038206f42188e8d1d0e3a0c74b8e9d04d6188c2798b1ca50f006c37b86f3059601f4942829d24620272942c6e703da099a941c37503914a063fa878aa4ff1b9c1c0836a8e631cc43b8812ea4fb0b04928527b86ea0daa93cc2cb06e549de03e809aa4eb06ac09752738c0e0852938c8950eed49be37b86f30dce0a841528081058e49aa936c2a524d7079c133526988e2156a3fac8930fe9499e3bb9265912a1d62931c78b039549860e4925f8152497691c878aa4b71b9c372925980fe05c291bd23702f601f473452578dee1bc4373836b24ab0dcc1608392a4a703cc05487570eb21c9c395878b0eee072c29b8156a4a31b9c1b9524f83721f32926c76b11261d02925c78d249322543b252479f32133475052458dce085e0408216a487036c7c9479b8e6a1e6a91fc4f3247d4906454885f9136217a91fc42d1f0d48ee37386e52475085e16382628423084400d8216a47b01fc91d4f61a4663d8291dc10102e948e64498756a46f05dc0bc817b1d0239a491ac053013148ce37380bb017a0dca7b0cf6105960b0478f8f49046e48cc71f4f618dce0dac9198e3f1ec20e047a48237047a3c7c9148efea46705147b052318dce48be05780b106e548b6031922b859648a60f28226a44f1bcc347867f009e01442e15225a34a1b1a911c01d0062083a910c05107fd487e35a921d8e321cfe452873f2437225c37747cd8dce1b941b6c07f02e90dae1b680c106d51cf639e87cc8e730c843e787d10e7e1ce43dd88850f920bfc36482350619480690087cea43307bc0f88698a42f1ab490251f3a3e61f3a90ac8872427226c3de473b91121cec3f38378a4171c9c40884808ad71bbc2b5920b11311f8e39f87e2a4231ae438d520f86f60c3c906c7e30f8f229c3e3520b91362112904c1c706f5481e0908198a40b1b7438d47bf8f7e0dec39d87e6a4072294900c8a70f7547fe18091c98dde47243df51fd8d3a1b2a8fdc2ed043e0c3243dc87b0cf547e63c1881f9116207a417c82f114e1dfa8fbc81b23eb229c41751f3914e22128f8c67b1066222c43d4827914e209a8f7c6e706660cd417d8260a3db222c3df51eb83ea0b2413051e986861c328f3c2c504c1479636391e38ace124e444888b108d122624480b30925478635c83530619477e35084970969477600c802f07a1476e0f481e723ad476619991d70102079c1638260866f1b9c19e8336a3af1b9c19b51d5815e02cc2a951d386821c328e8c86f0ee1473e05c80bf0065473634f85ad23971bbc42891c9911622720f5c1e903d61a628e3c475018d120e22b8482907b224c41e51c580be102c03851c388da12428e0c6e7192946fe02f80e500e146f602f840500e146ee44988108aeb0b0c32f45718aea15c438645559c5a13cc71b442981060e9421445518aaa030c2a843ff80be039c1ff8070885311ac21451b98dde0de444c889b0fc9465e44e873b0f7e226439c8887232d46de28b86e1083218cc8dac4f723671bbc41791b1914e225a8d7c69d0d92169c8d6c887109f226c42751ab84fa1bbc3d68875113d46a63708517083213f28d3c51309f1469644291a3914e2292084c10902dd4686349868b0bd2178c8cfc2cd044d467634e86030d99466e34e86b30d9512a625384a90065466634e91978d9619b417f51958dc60bd41a4831ea32707b4162822ea323144c3708537093e13da363c69d0d8d) (ReplayFast.packedGroup 6 0xc2476082bf045a4a143e782270b8e3b0c75f802d006207545d9820102ea095406187a1086219746a888951da23b74209886b0ca9379e054923900d51ef69528ea31bce39bc929835b1d091b2e00c804b033e05ca1adc0ef0dee1c6c5ef933d0de20d1c1c6883118760d6c1ac89510db604bc188877116a230e443782ef0d5a1b2c3d2888711361ef43e882ff064a07ec1008254a54b4a9438d51c1a382307a92fd25f039d4b5e437875ca54b1bdc5ef933d0de20d1c92bc143071948ee5118357129d48ae37b86f1027e0e328e0c6f70dea1bc41c7857b1e6b0b0c9904c93818606ec74e871516b3197475048318dce2f248e086b90dca31e438d8bdf267a0d1c36d8f3506222d6464986a3245631bc24c85150d96221c44d88310a8a13e2915d1c10dca1b9c63c86db09ae1b2c63f849f0a8a221c9a591a69e6b1bdc378838c98b70c441c647cf857e48a2393c4930ad11c6e38d87270dca1b9c7a78c7923821f3c63f85390aa23db23e7c6e716b21a8c27184e10626324c62d86030f9d25c61188eec8e4f3cd4373871b17922d641b5897312e21c9c91581b906e60b0416782cb0d461a3c3439351043e322c2f285ef0f9f1b943738c7923820c443e78c92a4571b943738c7923821bdc37a8e6d033229ac0898c6f09ae4ca463f47278dee1bcc9838eaf24fe3ab49158ea5040208c43938ea7053a0b2c942522ba60e49fc756922b1d4e08dc09f8e06a4631bdc37a80c1015e4d4c17047cf8e72221445388a50a8a485a38dc71b16a21c6c36d82ef06421f3c3ec88a70fda1eec44288b1247648c461c523b8d4630ec33f868f0de61ab436482ff0bde17fc0fc85bf185148c661d86db09c64cdc60f47398d5a1b2238dd33b0db61b9c17a871b03f21ce41b58df325ce2d8239cc7391e9e3cd692b81b91d5d1ce638d8f3526761b94373934924620e0439c8373016e031415382c705960b3c9a88f6104364b64929924f005a0064017820f042a10c4134923b1d8a3b4411b92d71c1616e48e28ecf1daa10cc6a6523ba6a23d840a2923b25ba08dc70c8e05034a4bca91dd2a524763c842338e1d04aa034c97f52d99ec21bdc37a8ea31d5a3aac06c82371c0e4b6402792f3027e09a413681990132392a39cd3491e6a06e40e08eb90d721b9436d8738a6931c6c79a86b90dca1b6c75893551e6e4d5c0dd8f6d0e730c449a48739269d4d5e03f86e50dce05d40b886f70dea00b400c80fb26a6083a9aac6f70de20b4c1c753538522067a9a8c1351e094d36454934b913620c238dcf350d720bd436d934b269a1a8c19087cf0fa61f64453888b0fda1eec3e588b105fe0c34103821f26a24d2438d53518db6484433f868f0de64d4c9a886e50a8a366a9a9c6e50a8a36529a8c6050b7d4d3679a86db26a248449a688a8a6a31b949a7c54517214d2e35c86db0d3a1ce49a586c9110e4d3644d87d126454d2e33f868f0de617bc2ff85bf17451ce634e82f50e713cd617a86db1e6a376c34e86b30e722eca79ac2f517661a8c99d8cdf0db61b9c19087cf114e1eec1888f4f1d5e06e41b982cb05822ecc7868f3504620bfa99dc6e706ea0dac61b8dd90db60bd419087d311161f2c3e788a70f7637cc99d91e104620bfc5d753499bb61b942a28da29113222c44453478ebe02a29a2ceb124a63a4a994c55126514d0e416884b115d207644d881ca6831a8c1778300a67f10c47b3533984ce3c925efc3750dce2f7c99c91c0a67b1b9c6288bdf97be0d241ab8cde97bf30ec1a68bdea6774c8c3f1c3790fc61f3a99cc35317914cde35b853d0e354cd617782fea6674b847b353319ece118c7b8532d80fe1b9c996532f83720dca996c26504c600b406087cca65703ec0ba5197a32e1bba994c5391d71494e0db9252a64b01fc37286e726494c9e03f86e50dce00dc01c8e5f1cee4c9607d818b02e54c8e17a835706414c86237865ca63f229c45292168ecb1d9444a8742a63b1a7417783210f9e229c44286c8a6373aac3118eb48aab1554703531988ea197298bc72705a64a8a98ac46f018d4c4e15482ab1e014c4623a8556a61f0e6c009530d859e1972983c0fb249d1c9e1698727260e04d291ac0af016a48d2985d30b261a391c0bc8e4aa61b06040bd8e6ca61739bc751817f1c994c26373831106d51c9e3939307859e1b9c97ec373059e3b6e061865c8e4f1c9c7b082190d1e1a1c5a086430bda2cda393c7271db6068437286e7163a2bac118815125fa4b6609c92d8a5fb1b9c57583470db61f340168019041e37a456882ef25cd1c9e76d81a10e4e4b643e6802d0032083c97a52d9a5b23a0c0d18e848e4f3b6c0d086e50dce494c1b980c50e4e06bc0d1855b1db149160d08ec30346069475592531d153b6e11c823704623d849228edb028a386423392fc8e631cc4982c75d0f3202a432682229db7032496e80dd01b23b6c76a91c51d7d4c0e3118ed0a603095497fc0a924ca1e82979c07905561edc16d86490f6609543cfc8930f3d4b5697992d51cad4bf67b082af00f21b9c93d87b6a5f7076c2ea8222a5f3220c3cb52f7825e3a2a97ac231046e383a979c27504da3b8a978c2311d7d4bbe3c7928991061d12393c2371c0d04d67b082af0e561b9c23392ef25121c9c0de92531d4e0dac7608375034604d4738817924c11c9e395928925de3a2439381a51d81)) (q (ReplayFast.packedGroup 6 0x19847a44e6d86ea08bc37b86f503364e6c73680770dee1bd4117819b034239b49ad8233046e1dbc441877901e605dc06092a902ae055427989511dce3d0c12481c126cd2546060937512a23be477181c127063bb2736c22f018208dc1198e6ca73b133475c4e6d9cda3ab2954c6f70dea08bc0cd80c1046e08cc9548ef112a23cea954c0c3016a4aa29cdc22f02ee034c0d080c3016a1b94753807701e64d6c3b8876f10de220c3ae877902aa055c9cd842d1e254e6e03b81a109e63c640e08f0f17be0d2c20d80a8882f0acc1548f36845f08bc0dd84171e32191477c93651e5a052410280c3018202ec05a86e50482089c7cb8031246210c47cc93998c463e0a9cbc03d07ea01aa9c7c2bb1e61191606080bb245108be2668417029208140dd81b924a606847448e851d263a749b280d308ca3a2c03c82b301521d6c44187f9045e3a5c3118ea124623a7c32282431d1908be06180c1017602d4372843100620e541d2822f1d2a171c9c6c3e907c14e2e2e38228a703158c24252e786ea0b9a918c0c30182177c3304645a4a6105c74493651d16052410280c3018202ec05a86e50f9e21ac1168e87006209042188e9f1d2e177c3118ea0882f052410281bb0372494c0d080c3018202d437286e7271619147428e931d3a034c15b846525ce4e3c91880a91c921d5c3ac875b006e224c44a88830e961ca43cb82331d0e4d8c74581db082e088c0b985c702ee19840468ea1049a1c545e752e7a4a6191411b8e8c8c8b0194973864501a64b747624645a5ce4e2c0dc8149040a06ec0d080c3018208dc1198f371e863b14773864510de1dc43c89381271a4e4637286e718360d345e053818f221dc40d080b50dca1b9c09780ed0a6e05cc0bb81caa5cf030405782e704664e4c9c581bb0342030c060837527220adc97393971dc63be49ba8e510cba01d49c08eff0e2a0d829cbc1bb26c63cb49b181a1018602bc06082e50cba0a447988e5708d21c5403a80a906c21d7443787dca72b3b0c9b18ebea72702bc06080d301963afc7378e4ca5cf0adc9c58149040a06ec0d080c30182191443787710f221f741b092e7271b068405a86e50dce4e329c8d38b029208140dd81b90342030c06080b50dca1b9c7658eed01a64d8c792864510de1dc43c8938d825e0724076938ca7174e2c9c8525d815249740e853918372494c9c8823725054e4692992311c9200dc0dd8e9d08ca06e474982b71d0a034c0d080c1271e02a43ac88950e521d5c449878b0e96052410280af016a1b94373821b082e05cc0bb81c9011a0dd4735c26905c1105e9298e85018602d4372802f01da03ec21880131cd63a5c20b8181011d48c692981bb1d3a11940dc8e93056e3a1406981a101824e3c054875711261e2c99282331d0e48c438d538f80f201d474593751c914e2e184938aa71b05dc0b9538b837206ec9c4c4cd1ed94e1e23080a8a5073cdc1848e8ca46305dc92981a11d0e3a1494192308c8b0ac40ed80790eba1e6405482230b8e191433084651f314e1637382c1265d4e0e07981ab00f20c6c184815526b64a843bc526b97be3142932c0130152499439447a790821e9a773c6e71dce3c84040926aa7031f7c420875f08ca02a29bed37d1d794d8e0f39362a6ff158c22d91baa6fb0c6c798537b88623cea3f9c8830fe54de615e8f008ffb1f843fe5377854e03849ba8f0105663c3c1c082e6a6eb01f4373828704c54dce22a84671e3e4dc6161865ca57f4afc054536f80aa0a2c9b6c1e7041d4dae44a93698eb202a2933c31b0152499c0aa51bb815212148dd87568ecb00e4069817900d61d9408b53679e420c6c79b536581020d6a9b1c6e701020a14132536182ee07229afd2ef03914d76944874ea6b703cc09753598636094a9abc513093e14dc27c53558a6e36c29a9c0630f9d4d3e32e8f48a50b0304942534980f2094a96bd2d701511ce634e873882e301fc37b86f50dca1b9c15f82e1015e03840b8933b8f9a03ec0cf532985ae0df2983c2d719b94bce1a6837886b71b9c1ad52e79db21c5432e8edca5b322a4963c89b0fa14a9606981a5039204bc950878ea50b02bc173523b81c239ba8e0c8190fc21d5273fc7a710821d4a736cea512a3038414882e090630afc173479d8272381a38dc07d01c20a44963441391121f9a1adc1ed058a099a102c6f70dea4a94102819910621c6c1ad8357157a1b946d28e6d1766044c6c084d71b7a154429b8eb886b71bdc95282051cda379438d8bdf267a1bc41a3838d027a0d6c741420592a206ec3e680ed00fe1b94373817102ee1c6c41892a5082608143ce8bdf034e04bc3b588930f160734649c55d0aa1254638d8831254a08143ce89511cfe37e41ad49518dca30542a28c3a840b1e7461d83590dca30549298bdf267a0d1c102895103763a7438a853923823a824a8c6f10dee2f7c99e834726ae0e3a102c6e5182a254461d925300fe1bc437b8bdf267a0d1c1c786f50dce3a1c5a881fb040a080456f82dd192605c43e6819f005e03b41438bfb085e3a2c74b8255082a1cce3d3801310821cca649d253192548e674e87151d4139be14882e490d70afc11346c98d921ef63778887113622623cec3571bb1195643a879c88271c6c418923b17be4cf41a386f70dca1bc437387bd06aa0d5c6d28a27144a0e3c75192531d0a) (q (ReplayFast.packedGroup 6 0x1fe49c6470f845e13b69b182331d49108e18384231d8208cc9ca442388d21dc40d0807701521d6c44187f9060e0c2c3ae886f107e1d6444a8803026a06f4372868f0d0e1b6c37385ed084637b47878f130e2a13cc1cd842518fa152c6cf85870c2e0c6426584c50ac246c2211c469034201dc054875711261d2c06080b50dce17541d0826326ea4d8c1348233274a39421d0c6e51e4a3ca438a84f31b3d0c2e06180c1016a1b94373843100620e541d282671e4e0c2c780430788d21dc40d0807701521d7443787dd0eb2225440187a10eee04d40de80c3016a1b942168306861717549c6430780ee11a40d086e50db61b9c1d183071e1e4ce46f98f6709e6188c63c82551b4a108c212831d0e1e0e82183c6e50db61b9c38a831b18fa0d8c64a84f309e213b431086191e2637d4185830723610e8e37286e707463b2a3b8c135037a29bc11780c10dca1b9c06980d50196035c7518ecb1db23b747628e4d1daa4dd49558ec307473b4418d862309e631e209ac135018202d43738e8907463a2c13381e704663a1a1d1c135018603045ac81351d120ac45378e9d08ca1dc41178e8300ee378c0d086e50db61b9c5e78e9709e6188c6d28c790e1e0c7474280d301521d6444a87770f42200c12a8423084a0e8631d800f07420e8c8d8817d02ad2f3e1178e8300ee068406180b50dca10c41ca83a50baa3a541f483e10ff2220c3ad80a901a63a12537c135045e1b9c0e081bf1d263a0c744823704663a3474393631d160c6c9d98ea114de087c5e78643179129be0df81351d1208dc74693b3045e3a0c0e08e9304663a1c9b18e8b06361b9c64687db8d1e1a1c2f64771818202d437381d503b6099c7454135826a29bc3b887db17ad4a8e13482628fb708bc7518233046e0c2415b81a10186030437380771d8a4e4c9ca81db06362f3c1ae87db0fba220c4378797260a088c9d08edc97af04d45eb4e718c463c923b8c1350ee22f5e5eb8e5d83823b2a5ebc135099a3b623d2c89b10f219ea3b8c37514de04d41178ea300ee0c2415b81a1015e03049ad877110de1e9411b82331d8a4e5417081db063609a41294a6f826a3b023b5c6e50dce4e441a4835318f91d1637286e717ae332c1ab8c48826b29bc3a2876b026a49fc78641358e8a29bc3b580c301823c14951865d02691dae0e080d3045e068406180b50dca1dac72e8e710f1e1e44441886f0e5a1d749c18237043a086c7568f4300ee03cc054801308c20e549bd538381a606840618001046e08747a180a908c24b8479d4eeb899a3d0a738c1a101a6072437886e706d61bdc72e8393045e08dc7568179028639d272ec1c124fe1e662668f5c8ed708bc11b876b1d5a3abc1c093a28ed7068411b80d300ee03cc9ad92a50ee205dc0bd886f27461d743cc823327060e0472e871b1dd51d1653780d3045e06843a28e71046e4e9c7588f3701e64d6c952876b02ee05ec44993a91cbe1d04035871b00763bb29d3ce710e8a1a1c537822f0186030434793a70cba3af496785ed18614e9e0d082b70dca03cc9ad92a50ede220c3ed835d029e305a738c745024e08bc0e18a6f034203047538f0f01e64d6c9d392a50ede39540bb8179110639c43ed9235275a3c041598e6d86360d723a2c127045e070c53780d301821d147538f0f274e39549d7817702f239c491a93ad1cda08bc7538f0f1e020acc134807703423c149d98f1f08ce1eda9d9c0c32763030432e53ada6ea0a2c9d653afa74e39541178ea701a6068406080b50dce254418d8f0104ce4dd40f393ad9e0a4eae11e8ee0a74f08bc753807714de034c0d080c1016a1b9c0bd81c912a21e4418d886f1e021d441318269006e0232736c0770342030c06093750e363c0477082b3063607644a881791ce248d413482530cba1e8478f889508ce4da24a8c0f300ee4e9c0aa4745845e034c0d080c10dee1bd437883091d6201dc7368177033625440e4838f0f1e1e449ba888310de3c943a2875d056202a49d583dd00d54eae05780c1007639bc7764e6d86124eaa537c6e706ea39b41b58a6f061225449d5d3a9045e049c0e186e5275a15442ae93aaa75b02bc05a8035006e026c72f53ab845e3ac406981a100d61d14441878f2756072a99cc0c1016a1b9c0ea81db26714ea61f68f6b045e049c9d481c2a75702bc05a817902f639dc9b98e5ea7531b942b9855092a308bc373836b0612049c0e180d303421b940bb93a903961e3c441874512a215441f685731ed54ea611786e706d6049c0e186e51925254637b86f5045e066c0bb86e706d60c247588127038614d4069806b007608dc4a89282a74f1b943bb88950f1a4e7e64981ca94df0dd43738e6d06d608bc37b86f51e1e0d241a98f0d14de4dde0a1819894df08bc75380af016a1b9c537817902f639c472a937380a6026a736c37501a608bc0d080af018239b49d18ea700ee4d6c3b58771112621bc3a5875d26e602a49d38ee1007608f47828f0d05c24ddc134939f1ca94e9e1178ea700ee0dd406980af01820b54782871b05c2395413493a5806e4e7a9b9c4651e320704787837726e63c129d1c22f015e030411b93a305ce3ab29d1c1a1046e034c03b935b0ee221bc3ae8799250a08cc9c153a18b8e19829cfc17b01194e6e79893631dfd4e0e0d080c301823b9c0ed82b10152088c23385c72553) (ReplayFast.packedGroup 6 0x4aac7944135829603540698ec5026a49fc76441358296034c0658e4d01ae3b549558ed1026a4d9476193b31dba188c37286e71d960e8c18d8c79082a31a21d1c14b01a6032c72680d71daa4aac768813526ca3b0c9d98edd0c46035476280a5045e4a5c76583a306363b640df8e8501e61ccc75f81e505224a52399c03b03b21ccc12c4e5d800e01aa577d27f1e45254676e8f71246e0c6c134815b001a094a3b0c76101511e6628c831b0db61b9c31184f309ea107464a825704b210846fc871115dd191674e84f31d2d1586441872c83874e0c91a414b845e04d49b2929703424ecc952814b1d7a3aac9c782b50151052e372814b0dce31ec0a58f650ac206843cc81c3038239744a88e9283873d9495293b3045e04d49b29297034219140e180a88c8b19143ccc14d0f31052e0a58f650ac24a949d9822f026a4d9494b81a1247e02a40e181c1246b3c9415a8f70838704d49b2822f038648d47b0523f8ac20684372875711261e2c322939f1cb919163ab88930f163d94322822f03421b9c0e1927f1d9249ec0e44f658ac24a949d9822f026a4d9494b81a1024e06f46f18f251ee20ad40548759112a200c7b2926f1ecd3d96117813526ca4a5c95281a10ac24ecc7b88f25056a02a406180c1017602d43728e7788624dec1d28f648297052c3ccce7703821e6291ac2b527691e6673b81bd0c8a49fc3cc8e909cef05dc2b092a527661914117813526ca4a5c0d08f251ee23b2c15a817902f602a473b8e5f0eb21c6c91a88951dda09a439487a1247d48e694b86e50dce4edc63e815b01e648e29dbc31b276b3a2c9c8c4cd1e594e3e95293b3026a08bc06180c1017602d437293a508624dec1d28eb2a6e73b0c0bc8e72a69f0fb40354561845e04d49b29297254a06849d9938301521d74437883f0eb6220c3b78759112a200c3bb875711261e2c37286db0dce4d3c9d293b51e6237bc794839b1d864e449b9938f1e5a1c5427984250a9631f40ab861f0c2e158418c80f7099646c29b9c13526ca02bc05a817702f24dcc73953b5a7664d3c9d2822f026a4d9494b92a503424e0c0548759112a1e8418d93b704a609a49da53b7826a030405d81d5044d4ed632293af815e030417253ad81521d6c44187f907d20e5c1f093a98b8e08b29d3c01b04514e9609a9365045e4e8e102931b1d794e563118424a7270c648d8538f845e04d49b28eab03424e3a9c8c13526ca3b0c1178eab03421bdc37a8e57033605ec5528f2d271f06fc745935b12a24e361a481c8954b1b9438a84f315494e0e159938ea69f030c05a86e5086200c49a7537b8eb6220c3fc839500620fa49c583e0a69f04d499fc0c10176089a954ceb3007a0fa403552a5a76604d49b2822f0342119c23284591d2a3af47988f611f323e4c9558f71037e39a418d8edd1d4205ec4a852319cba3b627a3cc9309093bae93f8f5c94df4a2440a464594de191479b81bd03823b3e7758e8c8c8b29bc06180c10c8a119c9a74aef83c6078431d91b0883b0acc18d800f0022056c20e82588c8b08bc09a9365252e29bc79082b3034202a43ad88830ff2030c05a86e50c8a3d1c1f78aef07c20e541cd937a95df030c06085c70b924aa2322c22f14de3ab409a93651e420c6c0d080c3018202ec05a86f70de648c47a48ec515de3d0c0df8e8d12a205dc0bc817b1cea396c322829d24692bbe9b28f2106361b94373871518fa13cc79d84310062089a537c0c30182197453781350e563b2c577813526ca1cac3b88a6f045e4a5c0d086f70de21b9c76e846701521d6c7518ec3071e220c18d8c5718a21fe43118ece95df29bc76e822f026a29bc39593650ee23b2c94b81a117be3b0c311846701521d6c44187f91d9e2bbc7514ecf88ce030c05a86e50c863b442188395074a0f841f48ece95df0c6c537813526ca1bdc37986e70c8a3afc14e826b15dd48fe09a93651e4a08bc94b80c3016a1b9401d81d9002609541ca8623267d29be37886f7026a030c060865d0e560e3c9b2822f0dca1b9c53782d719c633246298cdd049a3cc47558f250e2a054c0a783571e5a06fc9528e8a94df04d49b280c30182197439587710de21bdc1c7822f034229bc94b86e70f6e338c6298cdd0c924df47b84a6f86ee04d411e8a6e9d2b119c22f8f869bc73db40df8e92979f1d5c0544b59a5563d9a573c37706362b9a537c6451dd91dc620b82ad1e4904d606180c10cba04d2183c31b18e904d609a81bd060e108e21182b905763c3a211cf1f056e3dc2183c771026a06f453780c1016a1b9c1838f1f1dba3dc47cc84231e62099c0f382331dfd108e1178ebd00ee068423280a90eb222543d08777018602bc05a86e50636076c1298269246e48fc0ac43078ee204d40de8a6f045e0c1c78c8f6d1d72108c796831b08ce108c79681db045e3ae403b81a1018602d437280a90eb21d6c44a88830f421fe412c86231f0610c41ca83a50baa4e347bb4423818202d437382670617079c1198ef8860f1dc409a81bd03421bdc37286f108d2108c1c7830716b201dc054875b11061fe41858de31d823c3c7898f050e2a2f3a6f1c0c1046e2f5e1198ee6979f0ddc2798cca96b308bc3874307884608bc183870f9d4e08dc756442388d21dc411781a1018602d43728423040a3a9c3879297263602a4218875b259e0e541d288831d66)))) (q (q (ReplayFast.packedGroup 6 0x3c7c119939a8f330ab415b8f04882b1b9409a822f88ea156a0a9c153045e10545ac80111eda1e6477540119eca01dc0d6831b00213d9606580d71ec900467cc82b527de119c05487570eb6224c44187410ff24fcc9eb8f4300223dde3738c990c863242008c0a90eb6220c3fc8759112a1e841f08243047a00441cb8f971df2094c7bb81e50b7201741348212a7af4fbc7cc8467056a02a43ab88930e821d6c44187f927e6018c09a82bf27aa3e2c9eb93a9a7524f329ebc0830dca4f5a9f9cf9908ce3c649f8c5d527db39741f04b59845e1054796808306b63c649f68b58a7df1b941f483ed1eee10a47c553ed81060af41854415845e10540698ed8a7d7172464553e99e323e649edc68f0d0e1b9c9e5c5ed277717546455375857a4dd220ac153045e3e0c20a8f6d27763bae78c8eeb0e554eee117879996b204d437382c127960dba20ac153045e3e642318077035a0aec0548759112a1ddc3d08803082a4d94796862306361e6412c800d02a910560a9822f1f32118c03b81ad057602a43ac88950f423c6420a8f2d0c460c6c0ed8258882b08bc78c81531f32118c03b81ad057602a420a8b59846e3d0a399c61f236113c635f91b0882b02043ac88950e521d5c449874b045e01dc37382bd26ea098c1338e6704d207541b1c03727ba023420a814d829a004a117c153026a08bc278836327764f6c06980cb01ae1ccc1658b590e554f6e2788153045e0d8c9dd8f71056a020c23281af00ee1b940548757112620449ed872b27724f9c7b553db82a6119403b81af09e208bc1b193bb1ee20ad405487571126204409a82bf27aa4ee49ed53d981061b949ec53db9ed649fc7ac53bb86364eea9ecd3d727994eee373854519310d8e11793db045e04d41b180d301aa035c9ec8b59a7aa3b521b1c4f102a60d8c372822f01064eec5ac93e788d610b29ddc46500ee06bc7b882b501521d5c449881127754f969a88f0ca7bf4e0476053d581061b949ef4b59826a1b9c1b98f6a86c7054c11784f1035e01dc373831b27aa0d8c06580d716b10d8e78f82b30d0e1a3c2f6846501521d7443787dd0a8a0d8a9efc46b01d24e7e9cf843086c71b9c647821f06c54f5e1ca842e89e304d437384f127ae4d9493c8f24a7af13c49ef93d7058e0af49f1cf0f27c308dc79b53d7a7be08bc37280830dce4f5a7b8cf611ee14f7e2788f25279208bc9edc0830dca4f6a278c22f01061b9427893db818a10b29ecd3c325563d029bdcf1f1e4f08dc7a444f1845e020c0a98465035e01dc37293db27b2018c9b29383015213c4214846b1e4e4dec21844f189e213cc973d3651e621c5437393df19310d7e9b2938325ce0d7a9efd3651e560fb42328077035e4e0c054875f108221c43ab889310223cc438a8def0db60c6432985cf0ba619ec43e887510c6376424086330c554f6e04181350dce032406a80cb01ae0e8c1338023018e11ac7a093751cc94f660a986e5045e020c37393d927ae4f6a9eec03701214f6e38a815308ca01dc0d78347084602a43af884110e23c042ea8652a7b3020c37286e71e624f5e1338031085d4f463ae886f0fba3e1c15a81af06361c541af8375278e3cec1bb8ed0a78f02cc173526f9f0e1a3c34386e7278d08be0a984f3045e49bc79493d11ece0b2c16093bea78f17b49698c8ea4df02dc1ad82bd277d08be2798153026a1b9c1178f29278e49ba9eac71519314f4e7bf86f50de21b9c2bd8ed10ac6320a117c6e7010208ba9e8c4f3278f3e1c18d87150dce3262117c35b045d054e0a993c727a24ed29e3c15327a24c840a993c727a30b0c1668f43046e3c629e3d3c70cb94f3e22b839b279b0fb41f053c782a63e0c7c593c727923db29e5c3811eb94f2609a9250a78f054c1f6839b0172115c06b8077035a0c2c79682b3278b02a43ad88830ff20f849e0c5c70cb10c2e373835b04ce0c2c78c415382a6031405b84f30dca10b49e053c381aa032c72d53c1859a0b0c9dfcf3b276f08dc789538f885a3d9a0a9c65d02a613cc09a86e708e649be1b98f6682a74c849da938f05664edc27981af02a601dc3228f7f01e6035c22d80a90eae1d643ad8893112a220c40887770f421fe40aa865d1efe116c06b80b9017e02cc1f6930f24de094a9dbd321276d4ef61368ae6a76f054c9c782b3276a4edc32e53bb88b6035c9dcc3ed0a6e12129dbc07709e63dfc06b81af08b602a43ad88830ff21d6444a87a10eee1d5c44988110e82018405c80b307da4c3c129926f02aa4e2e001806aa61f075400881db07c24e2c789526f82ee09a404f8f7f08b61b9c730808b18da14e423f415382a2054c93793b7059e4c3c7b653b7826a1b9c98783731ed94e7e01280c6a4df1b94937939ea62f09ac98b539fa73e13cc09a86e71ece0b3c1b9530f80ee1b9c18d8f2d01020d6c16493a504ce3c647c181d503ce0adc77c803b261e4c847c5530f81ae115c0548759112a1ca498753b588e619729d2c6e701020b2413380310dca11cc218539f86364e3e27986e524de4a963738f2901020d6c164822ea52b11bc93dc2c90cb949be0418473085908be1338f1303ce052e1198ef0826b0304061822f0296032c06b81351c963adc955865d274948fe7b69235899a3a4a7b2ce6725563e2a5acce6925563e4a399cf6d1ed6397c2798b5887473cb472b8f2b09e6) (q (ReplayFast.packedGroup 6 0x22543bb875711261d040a693d700ee06b4054875b11061fe45ac8f650baa4d8c9e7814aa7af0c6c9c5d38b02b549169ca841f1e4a10e49ba8e5ea4731c546d440f9829a01dc372868f0d0e11641f680f926e2108c2f692391eda3c3c7b881af248948e607c93710846116403b81ad247202a29b9d39508724a9678093751ca948e69b8875b11061fe43ab889310221d0418383ed08b239749e685d527be3c62183c4790de21bd42bd814d0dca1b9c7cc8edd16b2158c18340f987da11640a680770dca1a3c34380f91eda3c3c0d792391ee2108c2f692458baa02a46cf87571126204429e8484a473031422c814d00ee11cc7b3839b24724f049e752398fee1fe444a888310061d6c20f80a908720ac4185ce5f26ea3c9207cc45900ee06b4922842301521d6444a8777061602fc0a6813501f10c2e03b81ad01521d6444a8777018a02e40a6814924720c2c9b184cd1d0e08cc744524588e606b422c8479029a01dc37a86e50de215ec92280a905660adc9528f191e023b049ba85631caa10e4694524588e6031422c87590eb6225444187770ff2054c9e093cc84af02fc07cc131035a031405c80770dce00b407680f904ce056c0ab831b26e5054e0d6814d00ee003c1cd815b06364a920a6c13502a6095c0a680c901a6035406580d71d963b1472682c100fa3b542368436a4674c347b8414d82a61b9409a814d0ab53dde37381a306e63b2a7a3c6e51e4f020c2184437a466031a0a6c25702a611d4236814d1ed610dc7a0872b0ba708dc78b4437826a0314373825702a611b40a68f6b06de0e047ac414d84ae054c23a8f7108e2115429a80770db61b9c1f6814d056a3c9c7a3872b1ece37cc2778623192237640a880a90eae1d6c449888310221fe424093cf086e174c9664f4782a611d479382571ee2053415a847108aa01dc37393bf0c463234054815119213c9e12b815308e23c9c7b3927f1ea53c9e793825702a611d47b8814d0dce4e9a793c45500ee095c0a984751ee2053415a8151015232363ab889310220fb43728f46829b054c23a8257029a32349b2872b1e4932360a98475029a095c7b8847108aa1a3c34385ed15de39440a88f770dce3232728ce511e470abc15c8f0495df3c843a6c2371e01053612b814d26ca2bbc792414d84ae054c23a8f7108e2115403b868f0d0e17b43a68f2318ce05349ba8f0105723c9c9228736829b05340d18e4c98cf10e46334f238dce4f5a633c6e718d231b43218c668e9b095c0a98455018a01dc09a86e702a2053ca02874d029a4dd4792836f07023c8a0a6c25702a611d47b8847108aa395c0a68e54a80b095c0a984751ee211c422a8f291e26053615c814c8e9b00dc21c808f0e9a22544098414a7fb0c24216c6231791095e12b80d30196393403e80d51d8a500c18d80c9026a1b949fe9407085a5012a03c063057e031a9fec15308e24ff2a02c68f0d0e1b9c9b885ed1da23b74760862327754c3e7bf8f930c464c3aa01cec326ea3932a00ce6526ea3caa9ffcf3126ea39a29fec25701ae032c06a81530dce11b46498f7f1e8239949ba8f2b27f70c6c9d3c623192102863bb87a110060282987c68f0d0e1b9c9e58f1684af1b940a9813524d2095a6f6c3f308fd095e0a981350dca095c22a855a9bd30ddc6284de1857e197212bc153026a1b9412b855a86b70fb42b98f7e84af0d6c1598077035a02a43ac88950eee1e8440193a7014237d46f680630eb6220c3fc87571126204418d81530a6a03142368f7f07da4c3c12c8f7707c212041ce91b683c702cc0f0c0c505c9028618d82b3035a01dc36d86e709ea13bc20e8623084209644b98257192a18ec00681d903c60784134871102aa05dc04591b11bc237a402a80a09bdb4e9c320835b056601dc0d680a90eb2225440187a10eee0c6c34786870dce17b46f693d7a5a632326f6c6410d0e1a3c2f6831b056606b403b86db0dce13d4277841d0c46108412c8c8b04ae18ec0ed81e303c2174c6f691b0a74f054c9eb93a71f0e4fe623a93f5859a19729d3c153026a1b949d593a6a7af4f5c9fa93bea7af054c9fc82bf274e4c647c353a780c60d6c1598077035a02a43ad88830ff21d6444a87a10eae224c408831b02a604d437286e727ae4f3c20a85c7083210e49d3897304ae156c13480b308ea027473453f982a64fd47c393f788ea4dc29fac35b056601dc0d680a90eb222543d087571126204418d815327ae04d43728415083209642ad81db08ea3c7a9ebc1350dca156c649c46d08ea3e4a20ac6e507da324c23f435b82a610541ad4a7186ee29c220ac6e5026a49a21adc153082a3a541ad82bb035a054c03b80a90eae224c40893d727df4d9437293ef27e704d495353ef88da3cac1f68f46a7af0d6c15d81ad02a63d940a682bb035a39469df8077026a1b947288f051f2e4eae062855a9f2f0204373826703ce4eaa728c0a90eb6220c3fc81350dca17549e7855b08da0d8e11b8f40829b020437382bd26c64dd4131826704d2075403b80a90eb22254394875711261d2c1b1803b04663c4c72a839b02990d8e3ac88950e521d5c449874b00ee3bc41b18e50829b05340464f65857601dc0d680a90eb6220c3fc8f291e023c9e09a86e50baa4f3c7758f2a86b7054c20a8f3101020d6c78f8b591e4d3bae23685730aad2d66798808106b6) (ReplayFast.packedGroup 6 0xaac7874153873a03e403b80a90e9a4e9416493a102a50e760078f371e424e941648b5881f3003c0a686e517ae4d9407c872b073a06b4a058f711e4a11c47b386231b410e760a6800f17ae4d9407c872b03860fb403b86e50db602a43ab875b1126220c40887f90e26378418d831d1ee237cc6d48da1090a120431086190c8614749e686b7073a46c26f0c14d0dca1b9c63d47138dca3c947988da91b421c543218f2d279e11c479440f9818a04d437384751bf6031409a86e706e611cc062800f00ee1c4c2398bd726ca031400780771e4a3c8415680f897af053434786871bc217b45eb81ad1ee232363728da91b42190c6ce4bd7818a04d43738373001e37847288bd7049201dc054814d1e463ddc11b8c8d1e313dde343868f0bda1b943738f0526ce3d242ea8c769e47003c0a68e77046e3c3c07a8f1e9cef3cdc07a8f489ca3108c7918f6097af003c06280b90dce11e46f08aef04ce00c45eb8e7708ee3944746c2371e3d39de372842e97af2f5c7824de1818a04d437384751bc237ee1b9940a9bc3031409a86e706e637826fbce8d026e39d26f0c473018a003c9f18b59801e01dc3cc80f88e27105c07cd4090151003e07c82bf001e115432e9404860f4b847bf400f81f20afc09a8de1001d03d637286e706361c5463e400f81f20afc09a86e706e60c1c07c82bf26ca053403b8135001e19740e180a90eb2225440180f51cee01dc07c9365057e0c1c007865d038602a4031814d026a1b943738b59063631f44b48715018e03a47c9400f860e03e49b28077001e03dc0e180a90e263dac2368f6c8e271d6444a8803060e03dc07c9365029a01dc9eb801108da11c464993951efd03de23a846f1f15003e18380f9057e4d940a68077026a37dc0e180a90eb22254401800f01eb3c947b58f7127aa4e547b3400f80ee02a43ac889510061e843bb830701f20afc031814d0dca1b6c3738b59063631e463e93ad02b6056438a87131efa003c00680f701ea37ec7c9842904a64f4431a862526f2107a5acc75d10de20fc3ac889510060c1c07c82bf26ca053403b81350dca1b6c3738b591e5637bc38a93d518fa36942a584cb098a3ca418c861f0c2e0e6c20f851d236137de03b86e50db61b9c239846f1efe3dac6fb8f2b07360acc18d80a918f231f43ac861d0c4a1c4c44a87771006056c9b98158860f03e415f8135060e37860d68f7686b3156ca054307860e03e409a82bf24a10c1e1ac80f926ca053403b83071bc2070c0548759112a200c73b8f251ee24e549994e778eb2225440180f926ca04d4372855b0023053403b8f991e5a00449ca8f82860f0d6407c82bf26ca018c0a680770dca4ea40e180a90eb2225440183071e4a3dc49ca8f67010639da183c75d10de20fc29a80f926ca053437286e7248a0c1a9d4c3591bc3378407c435981f20afc09a86e706e60d629cac39b27294b9e37286e718fa14f463a52458e2a31f42a5831b0ac63b0a1acc0f9026a0d640d681ab281a3a4a1acc0f926ca0d640e1814d00ee02a49738759112a200c9d48f6d1ee211c47b3839b24894ea607c936506b2070c03b80a90eb6220c3fc8759112a1ddc97382bf00c605349eb831b02b6003c9d453d7a6ca3cb43ab889310224fba973c35901f204d4973940d24694b9e03b80a90eb222543bb875711261d0423c853508ee0fb40a693d7082211e407c84c525cd5036031886b005a04c21acc47528160d629b9d373083d502e0d681af1ed90d66239847501f24d9403b8359281602a476582b31d850d6623c80f926ca053403b86f50de215eca0580a906b2158c7b682b31e590d6637286e718ea364c6c6824f06b23c92a05c0f9057e50269e081538eb6220c3fc8759112a1ddc9e793cd02a63d9a93ec5631b1d3b2609a82c10dce0dbc1c08ec881f303e40a5c13524f903e60a5814d01f24dc495653798a4a46c2738c6e5010239c44f352ad9ee23c3c372868f0d0e4ab207cc0f902963dac787814d0dca1a3c343846f0bda4f7c7b8414b826a1b940a584550ab64de2a02c6e508aa4b7c74a5379a6f211942338f98a6f311549b8414b829603e49f9814d0dca1a3c343846d08ea324c78b92ad8bda4f7a0a5c0f9029a04d437286e702964dc49568f191e2e3c7c38a80e918fa27c44fa80c706364de2956c1ad00ee052c9b88423255a02a2552c17b15494ab621180f9029a1b9434786870bda4ab49efc5d51b394ab63ac88950f421ddc0d6814d00ee3e4c5ac80e9063625464a88158829703e40a58423029a1b9434786870bda4ab478c8f171e3e33ee38a8d9f07be172467d84071e394ab60d6807701521d6c4418797018a02e40a686e50dce4f7c2ea8c771b3e0c6c1ab87151e5a4ab411153df835a01dc0548759112a200c3d08777018a053437286db0dce3e646fd8f9316b211ac9e8831b083a31e463e815902b6107c30e86250e264dce29280f701ea46c20a5c1ad01f2053403b813508de3e2c78b82b701521d6444a8777099a095c74d40f981f2052c22a93f28297052c78780f9026a1b942ad814d00ee11d42388f711ece17541cd93cf248a1fdc7b2c8951005052e22c80f9026a1b940a5855a882b020415e80c6829706b407c814d00ee11d4238842301521d5c3ac8893112a2044401814b1e263c7c1cd93730829052e1f6847508e201dc0d680a90eb2))) (q (ReplayFast.packedGroup 6 0x10dc73c80790072379a18bc737062e157c05f87318dca1b9c05c81351b35157e37380c501721b9409a8175005a099c0769253001e081439884710abe37860d88ea11d2e1c4e3118e8a8abf4e0c06b8455001e08142af84cb00f202a43ad88830ede1c4c2ea8ea1107f0c24097455f8d0e1a3c2f680d708aa031405c80691f0e3c4c21b8e9703b601e42af47318dce02e4372813502ea00bc23c842f08ed1886054920b0ead1866007814d0d0e1a3c2f693831f323cb478c8e9d00f217540ed855f86121cc461a44cb9e621754780435f9e623c047458715061230d218bc0d708aa02cc062800f040a1b6c6f28ebd057637849b292971d564c6c310861908e2053475c80a90e2a1d5c3ae889310de20443ee883f27720d7c2a583170abe131626584c5236137860078ebd040a3a9c6fd931b08e237826fdc00f09d937860078ebd1d4e1754343868f0bda0aec06b847908aa053423b8eb90e2a2864054875b11061fe49ec4c7d856e3c0239bc2c3001e04d437b86f50dca1b9c39b8eb100fe496c0ba802101f631f4007934508ea4e2267dc07f24b605d401080fb18fb31f4063473785863cd44b387370cb9259e06980d71da91cde0078475029a11cc22a873705663cd41618cfb12cd366e0ba802d10d533ee00780f91d6a3e0c9298c59899a3a5a39bcf35001e04d437b86f50dca1b9c39b93651d5601fc92d817501f63164a038c7d81c2067a62cc00f1d56494c745847527212c6e3fa8740860f003c09a86e50dce3ac4792807f060d1cde9b88c590586003c05c847308ea1cdc21b814d056e2c6a62cc0cb01ae500258dc4550586003c07c89679d6e03dc3b5d253099a3a6a39bc00f026a1b943738ea7060e3c0221bc00f026a1b943738eb51e520c1e9438174829b06c40da8e9d24a63ae207cd3c100d301ec39b93ce801f04d40a6800f0192035406b806901f24f0c7a0807d16360b3c237843681f301a400780d31d9101a600780d501a63b14007806901a63b2a034c135029a003c06a80cb01ae03e41838967057e4f543b580c90dca1b9c18d8c7912d2501c236806901ea4e62034c135029a003c06a80cb01ae03e418380c912ce1b9c3728969280e11b47cc800f029a1b94373806918b2121c97349678ed6053400780d50196035c07c830712ce397c7b892ab1ece188c5accf0f1ee21b9434786870bda17546cd49678dce1b940a6876b063603e434786870bda31dc07c86e5029a1b9c63c8c7d0c863c7c10f8bc08ed7003c06a80d31d8a003c06580d328050c1e37286e71e823dac7c99401063603d463c8f8b0c463dfc238830681f303e42379371001e1d1606a80d31d8903e600780d701960354064814d026a1b943738f411ed63994a0082c3063601f44b380c701ee003c0a686e50dce01a462c84e125cd003e07c8745001e1154986474d86ee31223a2c00f08aa04d43728cfb08ca156c7b645d38ed61d121acc3770e8903e6a02800e8023119c7a4400f801e004407c85d30e560d622e9c0f9059e4f2207ccdfb16b203e43a680770022003c2e993650ee202a43ac8895100605343728de11ed63dc49ca8f671ca3020c9f34de19bc237ee2e993651e4a33ee007814d17af1bdc378876b071e1d125acc0f90e9a01dc008800f0ba64d943b880a90eb222543d08777059a2d645eb8f6b08de19842ef82431edd2f5e16680f9029a01dc37286e7063625a40ad8159001a03c40bb825304d209b413593211cfa399477a93f500b202cc04c4b59859a4d94795846f0cc2177c1218f2e8e274bb478f45d38ba600443898b590d0e1a3c2f6800f029a1b943738c7918fa31dc321937a8e270044389814d01f2174c5eb86870d1e17b400886e51bf63c7c7808e5127e633ec78c4e51818a3e5a6fdc237002137de1fe848c97af1a1c34785ed0dca3c5c9ef8f928ba7174c3a6c1ad03463b2a2e9c74d0ba6003c20b8011029a01dc37286e701521d6444a87770f4208dc787831b12d2056c0ac800d02ee094c134826d04d639549648ee08e9b00442e992950e99174e00880f90ba5004607c800f029a3d040088bd716371cac7828f490dee1b9434786870de61b9c2ea85ed1b3631dc1198df70492188c1268f3b16364aac1504df79e420b1c7734bd780220d1c07c800f1e82190423792328023003c79b81ad00ee37dc7a482bb01521d6444a880301f23d040a681350dca2f5c9b28f211cee3bac0084bd79e822f5c23693f29bef003c07c8f4108de4fd40078f37035a01dc3cc80a90eb222543bb800f1e6e06b407c8f41029a01dc94a936702b603c40798df681f3116407c475f86360c245e04359846e4f920e1c6e52471054e054875f108221c438a865281f3003c0a6868f0d0e054c07c872b1ec217b464640f981f204d4372835902a637ec9b281c3029a03e403b86e501521d6444a88031ca23dc4792939513d64e3a728c1531bf64d940e1807701521d5c4498811029a03e41f681351ca2378618d8de09ca31b947988da9090a1c542ae85571e5937ee007815301f20534343868f0bda04d4372855b17ae32347464bd78d0e1a3c2f686e51e6e3c147a48f43073b1c542ea8d9e82a703e498680f927ea04d4372835907da054c1ce8de116b30c6c389c2371e1d0e7603b800f082e02a43ac88950eee1d5c4498741049205349b3938a82a7003c1ce81530f32) (q (ReplayFast.packedGroup 6 0x1b9c2768623192a1c549f444ed8d0e1a3c2f680e50dea1bc47cc84f309da10c42afc57b0e1e3e4a099c307026a0e8409981391ea504ce34381350d1e4a5c03083070742157c2f6846d02961b9c0998f0f1ee217543118b591916053c95d8ab48267115405986e50dce0c6c987813318f2188c76e80db01521d6444a87770f422542099c31b0d0e1a3c2f684550dce04cc31180a1191622543ac80a901b61754760413388aa02cc78f8edd03b6036c0548759112a1ddc3d0825304d248dc0aa80f102663a0239bc0db0e634dac050470f8dca1b9c18d80f518ea158c76e455f81661a3c34385ed08ee10c42af8f671f063e1c18d871524dd157e2af8f6d1f320c6c31193e88abf1a1c34785ed09e613b45ac86231ee113b637286e7063603d463b8f1f0b9a3e72218c40b0c1e489c03843a1801e1a3c34386e71c2a389c7168e3f0636188c9e541359e6a052c1d08eb71d46036c09a937087434dc479a8307029611d409a83a109da10c476c80db01ed13b67bf80db1da110c618d86f10dea15ec27992e687433dac06d8eca86c7003c70580db1c650d7e798868f0d0e17b426583a0860f003c09d8e188297052c15982b11e1d052e63e8f24826b11d422a9297015204d40a58306862f13cc7ae43078166095e16182e682973cd437886f508ea15ec00786f7071a1e74007814b027238da0a5c00f029604e4713414b801e0c6c09c855525cd04d63ac88950eee3c947948eab1e5a13cc12b40f990de1da2007c0f9001e04d4945400f801e020c09a86e50dce0c1c0ba802f0862031418b400f81f204d43739279001e08140a580f9062e0b1c16786191ec22bbc31193b6862f1b9c09a837301f10c1e18b814b829603e20e1c2c106e503e600781350dca1b9c07c8eb100fe05d401781c3085e3d9a0e1c00f01f23ac437286e700fe04d40ba8021005a08140e18f0f26ca3c94311919f1ee1070e18393e101f30c1c00781350dca03e41af9365082e13b41b186e5010604d4373855f038605d4017842e8387003c09a86e51d5a3a0c94b8ebd01aa119c0548757112620440e184cd0ab63ae22afc00f24a63ab494b8ebd01aa119c054875711261d0440881c31e8e0e9495441c3801e3af42338ead01aa11ac2388eb71d724ee40e144ed88e64fd21b1d26902990d7e18380f906be1b9404181350dce0c5c9298175005e10c42af846b08e23a6c2668f8a86bf003c09a84731e8e00bc3e6870e86b7156c7c140f981f20c1c007820506c64d9427692530e8a18646f084ed0dca1b9c03f813502ea03ec9c18e950e620d7c7948e7900f200e4054875711261d0403583ed06b61dac2ab435f8dca04d42ad938300f602a43ab88930f161d0400782050dca1b9c03f813502ea03ec92d817708da0d7c3118edd06ee0722398c4ed24a6003c1028c590e264e4431192468e271c4c75046199e763c843118f4886c703e4183800f062e0d8c0a687370abe1daa1b1c30701f2108c18b86e50dce01fc09a817501da00b4929874506c6156c07c8423060e0c5c03f92530e8a1b94373813502ea00b407683630e620c1c18b9253046e3b3a21bc4cd1f050d8e37380c504ce10da07cc0f927ea03e41b18737060e1d1432e82c90c324efa39bc00f026a1b942ad814c8c330e6c22f807b0f3204d492980a90eb222543948aef0c321cc69758e888c331b94373807f026a05d407d80ed03b6004c01c82371ce90d8e07c93f5060e0c5e007870e81f30c1c37380c501721b9409a831702ea00b4133841701f6003c23a814d08de02fc07c82290b8e177c1b14417882e1dc479043639b363e3c1218f4086bf259c7398f2b00724d3a07cc30708de0d7c07c93be86bf0d8c78b40f988aa0c1c3cc800f08ea05342378967018a03e218bc00f08ea0534237896708aa03147568eb51d6e0ab407c4307801e081409a86e50dce1cdc18b8eb1268a3dc403f8175264e00bc1838079056a188c7b3843108aa11ac23889671ed63db41f681b31bcd0c1e18b8307057a3c9218bc737026a1b9418b835f26ca0afc39892df09d90d7e18b81350dca156c34387370d1e17b42118317001e04d4372814d06be020c218802f072a0e943e68eb31d7a3ae496783e908ce1c541f08a190ff2220c3ad80a90196259c9558e4a86bf1cdc18b800f040a04d430c8c9324a61cc415e835f19f6188c62ccc591f0533ee929924699271a1c34785ed001e04d475b8ebd1d4e3ae427680e90e2a175404082bd142e031a30cc7371d2a003c0a68423062e081409a86e50dce035c649807f24a605d439880ed057a0d7c30c807901521d6c441876f1bca133494c4c9381ae3a540078ebd1d4e3ad42ea80688e631bdc37a86e50dce33ea276c00f27450c5e18b84ed018a02fc39b93650e62003c10281351d6e3af49ea931a89db0c5c276876b818a02e40078205026a1b94373846d192611c475b8f7f02ea188c01682671e5513b618b80c5001e04d427693d51d6e1dac7c544ed801e053439b8423018a02e410281350dca1b9c276925302ea00b40768267086e034c1af93031db90d7e343868f0bda3cb4265835e89db003c1028ebd1d4e13b498d443788aa003c102843700f202a43ad88830ede37943118f13107e3a5a6f2cea1107e3c7a21bc455018a02e421b8f011d1601ec18480a9253a4bda6cdc3ed01ae115406280b900d2) (ReplayFast.packedGroup 6 0x395c7618f2d1e5610e41bb8563195905360078e1906361b94117835e81ef1b9c07b80b5018206840a68eb11d6a3a9c03d82b727664e8c75e936326ea098c13384631d4a392c134801b0082132c0a580cd1d45132e0078e07087e10e475983ff1d6d03d600786f70dea38fc2aa8e371c1603d470c937503362a946ff4437871a0b9a1d0c4f301ea0e82218c7150ac6364a1cec6e71cce3b647c5817b0872299a1afc6f10dea15ec00786e50dce155471b8e331c160c2e2b18c74860f1b94373835e829b01dc07b81a101864dc474a8423029a3d9c7878f7126720e6c1838e9301e60e743118f2506164d8c776804100261ca444a8759015213340669230873b1a1c78780c326e23dc42ea800f1c4e1a3c2f686f70dea1b9c5ac8c8b029e2ad47a7835b827e0662183cf0f01864dc47b885d50d0e1a3c2f686f70dea1b940938de31d9613cc5ac86231e4a0c2c9ba817b03362a7a0a6c68701ee030c9b8868f0bda05347898f8725a613b406193711f0e4b4c343868f0bda1bdc37a86e5037e3e0c38a926f1b3e0c6c0a78f2915724dd40cd414d829a03dc06193710d0e1a3c2f68077015e030405d80b50dee1bd43738307073a0d6c124936326ea098c133819b04d2075426584311d123b049528ee1073603cc0bd8041019a004c21b808c8863003c1848e051d0e10c411a8e9e8997003c26585611c2a17242188f1c8ac31754265c6e50dce2f1c609814f14b90d6e343868f0bda1b9c265835b086215847808f1d0636188c9f5439d8d0e1a3c2f6800f0dee1bd437286e71c7e3c7c750843106123e742e68bc718264df40a7937503362972183c0f701864dc437b86f1037e0e7409c838d062e174a0a6c68701ee030c9b8868f0bda05347898f8725a60c1c276ce97061230c2183cf7f0dea1bc40df8ed10af63e0c2b187151b6d053607b80c326e2108c343868f0bda3a5403b81a10dca1b9c0a68307010a4dd4276835b0ac24a9478b8ec10636188c06d873118f11586184874506363a2a1adc6e706b610b618d842c8997003c70c831b099513b637286e71e3e3a849be830906bf2f243878bc0860f1a1c34785ed1d2a1bdc37a819b060e0d7c78b8e551d8210e4633817b14aa0d5c547435f92a217543b843078dce3c7c7508f931cd20c1c184843906362efa0a6c0f701864dc42118e9500ee02ec37b86f1037e0e74276835f26c604e41c685d309e63be47c58ed926ea0534733435f86be3cb2183c0771f264ffc9cd8edd029b10e40688041258103de07b83071d7a3a9c75a8eb10d1e1a1c2f685d50e6e3a0c184877081ef03dc124814d06164d8c7768041060e4cc47b3807708461b9c04082bd04ce07541cd87371d2603cc0d580130e5222543ac80a9019a3b2a0a6c30708461b9c07b8081057a099c01186e50d1e1a1c2f68737029a14d43af85611bea3c4c74b8f8725a60c246098c2f17f2127c8db4561a6ea02049b182bd0dce098c134826700ee1a1c34785ed1d2a075412485610f3a25449528f171dc210e4068804125823b024a8c3091d36392421c8c670baa0d5c6a5479d84921dc42ea92a50f3a3c5a3b8c6e50ee2304a3cec43917f6190c6004771985e10645fc456180ee3a847c993ff273603cc2b0414d8dce03dc04082bd04ce008c9b1937504c609a41838077035a053407280c708ee006c20480708ed7187c30b876986321c448d8414d9d2a003c716814d073a1d7e074846d018d1cde37380f701020af40a88266873b1a1c34785ed001e1b9470a8e3f0aaa0e7471b43078dce03dc04082bd04ce1cdc23a83071d7205442668e82860f03dc39b84750dce020415e8267060e3db40a892348e6f0af432e430781ee020415e86e704ce4fdc0a88c5927ee01dc9ba8f350dce020415e826703aa098c1349363060e03cc2668f8b1df2399c2b0c39b008210e40688091002610de2b0874e860f1b9437386451d36392421c8c631a660d5c5f94151805a008c098414d801e38547198e0f1bfe0adc020843901a2052e95f809081ef1a3c34386e701ee052c9d181ad1ece3c3c7928f710c4617b45ac85d502a2322a0a5c14b1d624fdc0a6414ba7ee502a099c4f30c8a0c2478c40f7801e03dc71381451e9d03de34380f70d1e17b421b93a302661b9c18d814b1e263a5c7c392d306122f1a0a5c43701ee4e8c099814b252e0c1c953846d0e6d1d1637383091d421c4c9dd473786361b94373873718f22f04311875f1e3d1cde18d8e950e8a1d7c78f8f170e6e3b023afc3091d421c4c9ed47458dce2f24387c419177d132e00786e71c2a38149fe8e3e860f0c1c02f84ec886f03dc9d181331e4a3ca47808e8b06120d6e7988def0dca1a3c34386db0dce17b42658bc7182630d46178135863213d427787110c3e185c8d840f7826603dc74193f7273903de099813502964a5c9fb923f27ee4dc479a831b0dea1bc42bd835b0c8a03dc21b435b8dca1b9c5e092e71e320c2474e40f788aa13cc3228f191db203dc079830901b64a6a183c00f0dca1b9c70a8e051c4e15543af41359d164fdc9c84133860e04d49d1813306b5157e7b68ecb0dea1b94378857b1ed6158c6c643a19f321bd4378855e86b71a1c34785ed07421bdc37a86e706b63d9c7878f71255a17543118c8b029e4ae455a435b8dca0c6c3878f8724de1c541ad470f80c21b942ad84ed8636))))) (q (q (q (ReplayFast.packedGroup 6 0x3c92216cf6d1d961bd437286f11ed615ec93e43a39e1e10b41d144ef85921982265c05f009e01c2216c47527624a9a1d1cf6d09e60e8c94a8f25001e389c0738f370dee1b9437986e718f636841268b1f053a08e48e28f6e87473b2c0d180771e6e03641558f6d08c202a43ab8893107613cc32086f11be61bd437286db0dce3dac2bd855f0ac631d46c986b70e32229445488a71136225c3e8887907460c7c1778b8c87471874312831d0dde19ec0be8435092e149a1cec6e718a6338c1ab8be0860f10b418342d18c8630da0a6c4f509de46c2099c6e727f63862008c14d01ee1e640d680770dee1bc4373838f002202d406081331e263cec7c38ed106ee03642658f83037e3a5c99e830917762f9418d86491e524a8c3db41338022030405a86f10dee03dc1c7814d0dce0b4429a81bf073a098c099828b07463b049788ec4874709a42e98799035a01dc1d1837701b24cf420d87b68747174c27a86e71e0a37c47a4928307462f7c8db8bcb085b0d3460043a38ba613bc27a86db0dce0e8c99e439d8de21bdc1c787990dce0e742b08ec11d863b747428309085915862e984ef09ea06b403b86db0dce0ddc06c933d08361c4c054875d10de1f742b086230c3e185c6f78f0106122eec5f286b7272515860d68f1f1e620c24736439d8dce18649b3926a85a31bc437b80f7071e0b443b841cf8dca1b9c6248c5109e6188c7cc40118de21bdc07b838f029a1e640d680770dca00447898f3b1f0e3b441bb80d9039e132c7c1839d1e763b4406c80770dee1bd43728e61033604cc0bd80c514f629dc2ab86490aba497a265ced11f0e06b403b86e50dce119438a80a91996315c3ab814f11260c663c581c8839f3cec76883770de21bdc1c786e71e52028618d8c5280231bc437b80f7071e053437280a100220b440e783191d82156c04086e7018a098c14592f08747187c30b8bbb0ed22f9218cc79906ee0c6478f868f0d0e17b494f431986ee06b403b86e506320e762ad80810dce0314236826304d20a2c51e82311de90c6637283190ab50d662ae81d08633020437380c504c60a2c1188efe85a31bc437b80f7071e053418c82d10e8a3c6218cc6f10dee0e3c3a28ed885a31bc437b838f0dca0ddc1688cc90de21bdc1c7874506ee13bc27a8df90d1e1a1c36d86e70bda17546278cdb0ed6335a168cf9909e60d62129c7151995004637886f7071e1e640d68077001e1b9470e8f0500223d243a28f43039e012c06f855b001e387402f846d1e821c3c1cd85d50eb6220c3fc807107c60f820e7c6e5275604ce04086f70de61b9c936826281431bc437b80f7071e05343cc81ad00ee1a3c34382d1099604cc117805f039e01f406f80c708aa11b42f6825306364c3c1ce8759112a1ddc3d08319001a076c0ad80a11e3d0c6637382590c463b741bb8c5284a73cc47618377253d073e07b814d0de21bdc1c784cb0dea1bcc37382a10336073c1d181330dca3bac07b814d0de21bdc1c784cb0dea066c0e7831b0de60a843a681330dca156c0ed831b0f3206b403b845504a622543ac870f261d094e18d80770f420284129826d1cd1073e37b86f305421e6437286db0dce3cc46f78ec31cae0ddc0bd81cf14e628ec5328a7b14ee144c27a863506321c44399422f801e1b9c71f8e191c16188c18d8de8826703dc0a686f10dee0e3c11781330e6e19143cc856107423c62265c7990dca1b9c30c8f051e424d9c0088f49192a31e46288353014222543ca92fa829b053437382c90102099c0f380f709963c4c79d82311de1132e07b814d05923b6c37986f701020b24373826304ce079c1528023001e132c23a80c701be254470e44cb8de21bdc1c786f50dca1e744a880df018e11bc2bd89671e2e3b042658f1892cf1bc437b838f0ba613cc1188ef892a3003c97a8e148f3b003c37a86e50de21b9c70e8ec51e86037c27980c708de15ec7a08563198631d41a68d92829b4ecc0a643a39d824ef472a422f8de21bdc07b838f026613b20a6c0f7029a3ca418d8f3b0dee1b94378838f1da20ddc11786e50dce312462b85451f0505360a6846f0dca156c09941cf835a01dc3728f211cae3b0c0bd80cf06ee073c53b8a730f22106c96b41398eba02a2099c6f10dee03dc1c78799035a01dc37386450e6e0e8c18d877117ae13cc76c837701b2314420d80a90eba21bc3ee8e6d026604e47ae47719e861d1627985d28747021437886f7071e11e47908ec307460d6239bc6f70dea1bcc37382a103361cdc18d87450e9a13cc76c93bd1ccd1d3637286e718922ba41bb826d1c991d1637286e71d8a396c7a1817b09e629a239bc6e51e42395c7618f2d02f60ddc2798a728c8b003c37286e71c323874705855506361d320a6c14d1e020c6c07b8f050dee1b9437886e7071e3b041bb8c4909e608bc78c439d88ae4ba20a6c0f7029a1e6437b86e50de20e3c1ce822f0ac3037c0d6807709da0c6c0ed87310eb222543bb87a104a609a495e856102ee05640aa80f30c891cc63878f411daa3e2c06c93868e1f115c05480dd01b63b122b0c0df258913b637886f50af61b947908ec31e5a3cac265c37709e6158c661439d8de21bdc07b838f0dea1b940cd822f0dee1bcc15086f50dca1bc4373857b09960c6c1ce84f314d2318c63a8c4915d2022c0e38e4c89971bc437a857b1e42) (ReplayFast.packedGroup 6 0xc7404d817126ca105c37886f7071e00440a280a886b3018c0168226815301ec929800f1c3a4b747028e0b03620ddc1ac81bb1c6e1184054875711261e2c0e885370ba50d66007807b0dca496c0bb81c90f2221bc3ae80a908aa11842ad8e3682e3003c183800f02e20c760a28e2c82e3004437886f701360e3c0a285d30292081420d807b0f32494c03f800f0dca1b9c70a8e1d25ba3814705830903620ddc05487570eb6224c441878b0ede03d470080fb26c205ca07ac0ef025d026e04d801101ea3d9c0a4806326ca3c94102886b0c4600b47b887cd01864fd207ac09b057e4d9403180110dee1bc437980f5071a05c43e782a302eb038417340f580220524102814501364d94008800f1c5a386407a86231c7d03d60078e0b034e01ec15f936500c601fc37286e71e6a03dc07a85c70cc208a4061802d02e90c2e0078e228137026c7a7800f060f051471341cf860e174a04dc0110136039403f86f70dea1b9437381cf26ea0af4133802d02e6067c91582e6839f004404d805f01ca099403883590846052410286f70de20c2c1c6831d0812073a18ec09b01ca0c72132c04d04c9073e072805f24a61bdc37982e905464c94025807109ca073a18ec07f0dca1b9c173831d01824caa132c07f0dee1bd437286e70d95073e025835b039e3c4c77882351f09073e38981b10742188c740826501de073a1d0cf011dc608d4797435b81ca017c038867f0d1e1a1c37984050bda170c306431d8dee1bd417382e901820a440cf925a839f01ec38981cf01521d6c441876f025e0c2478086231e3d0c1e20c8e91063a0c1a1acc2c30022026c07286f70de20c2c21b431d86123c32183c30717a50c2e0a2809a84a7081c8d7409b82920814929807f001e1b943738e151c5a382c70282b700f6069c184809b1c7e118c3118e19265a4d8c9ba82bd04ce09a47078dff005a0334020814b0f9a10640dd8c1b0e2a38da04dc07b001e1b9c1618f351c660d8c22b80a90eb6220c3cb809b044607540ed82671c31026e16193c0802300449b2809b2746094c166806324523ab41668ea50cb208fc2ef8eba84b3018c914425381363ad4008936527460e6c22f82cd1d623aac15992971e6a03dc75b8ebb07d63a8c0d380db278904d60f282cd251903de15f80a18bbe196204dc0a11ece00449b28f25252e026c07b8f710c46003c71386f70dea1b943738c911b42053c7a7835b157503de166932108be3b2c0d18f3701b24d9420b80a90eb22254401839b1e4a37cc37886f50dca1b6c3738f6b27ea11d42bd8f6d09e6158c2af841f18ea18743128435063a1312050c6f10dee026c1c7801126ca1b9c07b8f3b1da23ca41bb80a081ef004404d86f10dee0e3c07b8259026a094c18d830b06b201f407b831b0616039c9b280630dee19fc34786f307fe01c420585bd06be0a7404e435f83ca08521acc6f726ca1bcc150831b01ce018c33f868f0dce0ffc038840b0b7a0d649d386f70de60a843738f491dba4b54573435983ca084a129c6f10dee0e3c9b284171e624d947908ec306ee094c79680d908c606b494b86e501521d5c449878b06b21542129c6e509e6094a0e7c45708c63e4a09ac01101361bc437b838f01ee4d9412c813506360c2c0e7835f0dca0e7605780b30ab50d7e9b286f10dee0e3c0e7806300e21b942708550826b1b9436d86e71e423cc46f78ec306ee338c66e8cc9026a314a0e7c4ed07420c6c7a18ed906ee073a12cc011059a4c8412c430b8dca1b9c026804b256e4c2c5348a6b0832299a12cc011059a026c37886f7071e03dc0d69365082e4a5c9fa80b308ea1cdc276804b0e621d643ad889511061ddc3d087f9083a196403185c7045e0f8c038422f88be0f8207bd365001e387432293f9045d026e04d8011001e0964713409b8136003c71682590021026e04d801104b203da132d2431db9096607282bf0dee1bc41738133828a0e3207bc00f1c7e003c9b281328137026c00882bf263103d60078e1906c638cc71d82b308ae0e6c1f592b08137003c04d8e27027648fa04dc01126ca026c7c18f29063603d47c3871527a600449b28f291da2003c71686f70dea1bcc12c93531cc2066c1518ef102f609bc52240f59f063b4437a86e50de21b9c79a857b1efe4f4c2b1854518e9026e008809b01ea0394a0582bf26ca4a5c37b86f326a603dc12c82a305c9096607282bf00c61a3c343804b00e2102c2f1822c81ef099407b8ed901b6115c12c42659f160e8479542598de21bd42bd938304ca03dc7cc8f2d0636188c0ec92ff04b103de37886f50af61b9427983a11e6210c4761409b80220afc9b28f3501ee039404d82e684cb1b943738ee31df23afc18d84f30615026e37b935301ca0afc9b286f50de6197417280b90546012c9158199013503de0078e1906360d7a008c01101ee3ac475686f70de20e3c7518377073a3ac2008c01101ee3d9c03b8ecb03460e8c99882651e6e3b2c7878f710de21bdc1c786e7085a020427a826703ce25c227ac0c1018a4a9a216c0d9055602a43ac88950f423c940ed8623260e0952132cf711ece003c7138f6d09e639c421684f504ca3dc434786870bca3232132c0e700be1bdc37986e708164714038801b00960a9413244f59ece3db42798f711d96068c03b8f3701b23c3c155933101521d6444a8803272a)) (q (ReplayFast.packedGroup 6 0x142227dc53909f537ee3d6888f23f937e640f84b69beb1ab48fe4df3858e0dba6f8c88723f937be2c985910065330e28f8cc29bdb12942834de9867a1c3263ec51518f9379e209837a8313044c0c44de58f3a1d5a6f1c6ef0cce47f26f0d21b05de4b941924d9b85de0c926a5c1e704c133ee03d80791915335e3de91fc998701dc03a81c7030d32b63878c939066323644491fc991716043154c7d893213f263dc2c7065a4cba63cc5d70f321cda4a8c1c912a2023263bc05724ed319e02c821498b300fc0668c5701ea4a4c3a54c57830202321aec2ad06ee0d72628c6a704293126298819e963700f41f483e1163601aa32dc2c308de196a5f9c2c105c92f96046895103952f7e02891bc907f06c441f4bd78b7210041e94bcf81a2010c222809097930b94062848c978302bc1724851880e21425ddc0e905c92d66274855295df11b42ac4ae98a661c32573c0790566499a0e7c1cf22bd2ad61608381151d0ea61d483d0954b0a5404e4a9f8ffe20cc27b487381c221ca547c0e905cd29ee0bd81c894e7116c3f04a6b80c206f40634a69870a1c32533c03707e611140358a65a6ba023a439c29110e52976029809c948b0ad495a4a3da4e21e340e44a3b86ce031a50cc2c103821d7a4b8c1c111450e860de80610741259e0e5808f12a34b443c648a78a421bba452c4751101228e16791c691431d9c3a7489f85de0c7a44ec445011d226e018821491330bfc90987e506f1225e8e88012912b16e436b8614852f0a6414b870c91274b9490d488b87c61232441c7e124c52206167865e90ff15cc248487da3b6083a43dc1c10aa521e608c80f981f2004a43bc72f0f7521d61cb83e0853f012c93b429b853e1c2414d487380aa0272438c5b907a921be1ba831290d7038c04e48698dde1f6c1bd43a987520e9c34c486380aa0a6404e485d88ba120242dc2cf06e121663e387ba90a71d6c3e8856690a31b5c309414b80ea052a425c6dd25992126359931c90830ae4982483b819a4b02034c45f00d120de03c9358905b035c6f6482b88b64e02411c07b27291d96078876490331b74965480f8dce476207ac1a501e9203622c93cc901701d49ee48078dc64c8a2aac00f0aa91cae395935090071b74908462d8dbe18b2315c6df0c5518a636f86288c4f1b7c31344fb8dc213ea27bc6e109ed16a634f85a88b571a7c2d5415580ee0552048c0750121095603c825482af01dc0ab415b80ee056a046c0750119108603d842082b301dc0ac441f80f6107a047c075011d024e03a809286071a8c18143018d460c02182c6a3060912ee35084ba89731a8425c44b78d4212da17fc6a305fd109603d84248e2f1b7438b431f8dc60c7a27ec6e109f913e637084f890031b848d343258dc60c92191c6e306450c8637183208d9b1a7436644b58d4212d238cc6dd0e3116b634f85ac8b4b1a7c2d245a78d3e169a3ffc88b10f51fe644588588fe3222c41547cb91161f2a3f6c88b10a11d6644d87588fd7226c40547a991361ea23c0c89b0f011cb6441872c8ecf220c3b347e191262f3a392c8930e491f7e44988688fbb224c40047db8fda1faa3ecc7ed0fb11f163f687c48f631fb43d847898fda1e223e8c84b10911f3e42588368f6f212c41647ad9096208a3d0c84b101d1e1e42587868f3b21d4431479990ea216a3cbc87510191e4643a87fe8eef21d4429472f914e1cba3bac8a710b91dc63f088728edf1f8440c476b908221c23b4c86f0f211ca644a87288ebb22543f846ef91461bba3adc8a10ddd1d6644c86ee8eaf227c377474d913a1bba33dc8810cf51d1643f867a8e6f21f433d472f90ee19ea293c83b0a4d004e39780128e5b1cb400947298e52004a392c72500251cce18d81ad05660d72398c0f324e90e260d183888e27018c43547118d464cd2387c6e126ad1b6636e93368d9702048f546458102479a04ec07d013916fe35385be8857020c215442f810610ba115c063045508a60318228845b018c11642678102099a12fc08104bd0986040826084c7020413143338dce0cca284c6e50a11142e372850a8a1b1b9428645078dca141a098c0610261026603e8098813f01f404f45bd8d4e16f22e2c6a70b89170635385c08b871a9c2e144c38d52130a038c05f00e1187635286d886731b9c19c43358dce0cd2198c6e70661042603f810882df01fc0b7416d80fe05b20b9c07f02e5143e372850e82e310440b84619809e46fa30bc0e72389174e03191928ac3003c71f455f801e38da27ac00f1c6513b60078e2c898b003c7154437801e387221ac00f1c3110c60078e14885b003c7074423801e382a20ec00f1c09106e0078dfe882f003c70343ff801e389a1d1c00f1c750e861679314872309a4107438980ee03c40bc815486b71f040cbc8750f5906560cb870b03290c760d6830926b50c5e15682da860f21043ef42658dfa1c2c1c5422787221bfc1c441cfa24e0c24856417180224e1400882c10dce0dcc061865d0fb63d84646801105821b9c1b981c124fe0c5c75740a98fc2201a04dc8930ee900460548f5301523d3c008809b01520c2c132805f0292494c10286f10dee0e2c03f86f50dca1bcc37381cf26ca05c43e68173018202bc11381e5053a02740a0819e82e3099402f868f0d0e00b4113822b01620b34038840d0bc502a60078307001e) (q (ReplayFast.packedGroup 6 0x1a7412686350a221b8c76786ef064a0d1c3d88265136d236647e827106fe09e448b852911b201f403f89c11246282a48bc37f11ae26ec045807d0102416c1268eea918310648a347458e8a224e3d684b484ff148466b42799dea27fa138c8fd00fa01fc13f827104f20d0c449427991fa09fc1388f2d11a2144c34e86e304f2486c8fa88d9119222f620c919084f318d446c42719182245c1bf88c10d661a74371807d0102233c28d88bd23fa221c90987590e2209e4138905a922f0bd434e86e300fa01fc1a1819b032a1444296810d122e0c043e288e90ddd230634e86e300fa01fc78088c106863b5449f851b0eb61eb40cd81950a5a04347a14ed5868601f403f88938a66066a13fc8fd0d3a1b8c28f889304fe3c0449f921b1e5a47d44a1814f0e1d319e29a881884ff319c47e426584ca022c169827e98cf1acc28f869d0dc623a466b4a0b81164132474c63b1ea5224e47e837f0a3e224c3d684af02ee1b8c03e8027002e23a40898125096e19ac8fe90331daa221a474c51f0d3a1b8c4ab919b110e23a43ac48938d3a1b8c447875b23363c021bfcea9062228b41bf8977112623f2494ca0b060123e631988f891273dc405b8029251a0d0403e808112ae1acc449863d054607e4494871114171f1444891fc91270e04449834100fa02040148a0b18ce3df4151489380fa01fc0ca88dd1e463b6c18d88929efb1acc3178a1f1eee081c4944f778b0217fc8d74f7186823db603e808105420a6c31e8f189ed71ddc3e04f5d85da0c021bfc37f12ed3bd61a18ef49e5f04340ce4f2ba3da1c421bfc0b704d202ac172837e912701f403f88931db50dfe1bf870b0dfa02dc05a8f769dd71444371869d12a61acc4e0863b19ad0e168e4871086ff0c445168eeb06fe3cac1c249eb9e5a27aa795c269016e02ac79582e51e1e3db44dbc8c9029e26da787c0b9016a020c03f85590a15246644392130e210e161348017005224647b58385041e3cba48cc0b704d202ac03e808100fe412479590c104ea0b94866438580fa01fc137826b20950dfe1888a2d1dd623747be83851d520c445168eeb1f063dc413480170052083c1c2837f016e4a34787813f1e5a250c7ae89189f0709a400b8029041e053c797820112513dfe2c085a69ee33c8c1268f709efb1c8413480b7016a02ac1728f7786e60e3a7b8c0b7016a0dcc7908eda9e4702047918f7102f605fc83d4f719e4601f4040902f02f241427b7c0b7016a020c1b980109edb27ac46e807d010201fc0a7808b1e5e412c13590489ed709a47764923924623627a9c63513813bae1a1807d00fe06540cd810d02421444296891726821f0c3e287ad1dd626cc7a489b69dd71b8c34e8f52922f1b8c34e8911122e246431d8eea9ecf10643134f5d810208047978f5d063643cc7e8823722013d7687e909f061243b27a9c63b0ddd3d3e20c84f69e93126425b4f43896e12644a14f2d810601fc2958f2c9e8314743a64f3b883218aa79bc4b71e6b0c04798c7c510493cbe03e808100fe4114860826d21853cb6252850c9e57005c014820e9127224c184906f212e06048214ea9816a009c09845d98bb21a62449c07d00fe42e483a8181208d0c96371808100fe0c9475488929e5331441514f258eae1ddc2d24f2380fa020403f90492176060483b4f2192a60d5c5134f1f93ea0d5c4a14f1d816e02ac1734f19802e00a410a49e79bca18a2491c14f13cd23a6474863512453b7650f863511f93b3e3718ece9db701f403f8edb1db93c5e3598f169db73b6c83f817f20a53b7676e90bc9dc31f147704f17861e47f439e88909e2718641c94f0f804e005c0924f05911e466a780c63512a53bfe17791fe9df314e427c480b806e01ac9ae880a9deb01f403f853103353bc63ff88aa9ddb02dc05582e49dd712646fccdf90e993b9e71b84b49dc71c2c1c94ee191221b1a76ed0790302413a76dc17902f640d276cc05701393b5635192130eb209e41824ed18dba18d4321921e9d9f18d4126921b25ca0c7a0fac1f303ea1a62765c07905524d1a764c86b068a49da762c0af091d3b0e03d84610fc13b06121912c9d7f0adc0da92b49d770384143809c9d7306e4196816c9d6f1ad438c4eb3857a0b92758d067007e4232757c5fd1a153ab62fb85f11a093a9698f88849d4746b43634ea18b0216aa74fc7bd23353a769a684f89d3700dc21c808e9d2f13cc20f4e7f84da023473f93489d2b06ac07981549d271f443ad4e9181020b1c0634e8d81de03cc8134e8b80ba3a262dc82149d0f02cc058865c9d0b0aa40ec826b04a93a0e23385c907c13a060db8101026139f60dc832d1be539e63148e77868e09241984e758cd21c5a174c29501c20272171c2e901620b8a739d1ed0fcd39c65da85ff174939b621985669cd3468c38b4e67868e0e32732c57f0b4d398624b84b69cb7125c72d4e5f8fa222ba72dc6d9096e395e40f88aa9cab1c7c3864e4d8d2616f2725c2c706e13926071848e87b31a8c3ab43cf879e00741ec4e3f874a0f4271dc2ed0f8a0bfa71bc7ad0eb538ce29c8e2d8a2615a2715c63119f5389e40e884f0b4a19d425a4e23894a130a70ec34d064538661768353061d38563ab879d0c550e9e34985bf0b7a01741d383d09c1f37ec25b4e0b868e0cca703c52d1bfd381640e853d1c0321142b34dff82ca) (ReplayFast.packedGroup 6 0x3eb2749c3e3017e02b402f855d130e3a4c7c584911f553e2e2ae8f8a9f1f0f9c80b4f8b930e3a4c1f180bf015a017c0a1849120013e1e2c086310b4d3e162c785be9e533ca47f44f838c2a184c2c785c29ee302f405686150c7a0b9241dc07710753a4e7b881431d253df67b287949ee3261c1f180bf015a3dc41f78491212517ae90983048bcf17ac34485e69ee3261c1f183e91bce423c7b886d10c293dc603190870b723c8611990829d27261c1f180bf015a3a4c248908a9d270f8c36884e7098202fc05683e3130e1244734c3e922d521c6012801510e1396e08c84af09cd38fe2dc8e5a9bff02b400a9276914306044504b1b8d5a1c5a1b7c33f06dd288e1cd841e942f221c4fbd21305fd228604788a10231271e40e88450a3615a24e1c98713f5266e19f8f228da31b4427289fb134e261e23d89c2919318e4464498587da017c1f28fa892db0fb41f59022928b18f4386489985da226248dc397163523ae031805f1fca43d411e911c919721dc17f484d9ed60bfa1dfc75d077d211e1a991308fe302fc05d85588da3139436880bb017e156436b8e3e8da302f405d84e509ba211c18886d106e22134465891b0fe223aa48dc6bf00c63a4c2f485eb0afa190448d8a0313ba24bc5068a230d42146c24b82ed1e41246e02f896d130a251448d496d80be1c5c45787d10ace146c4c08913128b0d4c7b848cb80c6251449d895d1296146c35b85eb0ace19047348842909b171c426484789ca25b446588471295232e4b680bb017e156427280bd11960dc48b1898707be26b41a9897e930f261c1a98a1692db02fc05e80630d82258632e85ea919702ec05f855909ba139438f88e70d82232c8b1896107be285c1ab899b12d9258605d80bf0ab2458c38f84e5135a0d5c4b0899b86760e32465c0bb017e156405e834706e6266c1ef8a17119627da4cdc9ad1336232e355868b240a22bc3e885670a22146c289851f138e37fc4654f7185da1ae440188a91156484c3e582ff061a08cc11a90109ea70d4c4018f4386f23cde3ed88b09e5308c47fd4f238a5a05940cc4f218c621b7c8d84f1f817a02b41734f0186760e3a775c52d0e193b6e79893409d9f018c02f8ecf1db643d411d8fd49db7018c02f823504823f92767c06300be407c4cad13d0466444248fc237046643fa475c06300be21344d189f7139e146c24b8567108a207425a83e707d23fa2426c3df1336265428d8567092e2114909881d096a0f7c1d7893712120bb417f81f9040e08044d088eb0c7a1712423c3df126d1fc64fb89cf1296261c48f851b05da159c4228847109a484c3f887db05fe08c41bc84970d7e0c242684e9380c639fe2c785e89cb7005401182149c7f45cc6f3c0bf015a1242633c7051e51297600d928c86bb069c1ae4a33835606b49074a1f8d261a5c0fb4a0b867a0cca502c52d033d27fe05980b10cc127d61d28f2693b30abc06792b4801b48649464005863609b40028155000600344ec40058efa1dec3d38751106e001404649eb89e6056a4f0c07900ee3fc41968fc293b30aa473f42238562088a4eac1050261272e06f807093830f3402c85c29377379c36648f38eae1e7431348358f3a20d22cdc69f0f761f1439788910b361b1a475c8f307be23aa4dbc063045200a4063482f905e061a4d9c6e706761c3248bc637122d267e39091d2932f19dc18149778772255e2c085a4927f19ac3368f36924714c42bd4917876e17f42d244b38cea12cc2d549118a36396a486c7090e0e066c52e819891af163c46b48fd8b7e16f402e8e3e91f31d5c3cb845291e3144c29c84f691df0f0c1e5803291db0d4c1bd43858d460e121bfcfdd07d244920e7c97706fe3aa405b80b506e602dc014928d0172020c04089571466073c1ab9145143e1974311916691d31b04473c71f0c3923763a691ed05fd23668a4906704da454a132c26512ed09ce41384d084cb09cc27182651459235e30385bc91a31af42c391b0919f09d482d427384ca09cc51648c9840616b2460c08300fe14b4285427384e60d0c1bf871f118109ce4ab837f017202dc05a807f04e6154c1b988c921a6458c1ab8f1f029e239a464c8c913c214f44fa48c98a6e151450248c5816e09e6014928c84e7020c03f8f2d04f2143424a88fd017202ac03e808109ca122c13988cf139626cc4cb808b08f6231482e427391d21b8c464851b04e5232646b84e5133e148c35086e311d226ec1da8ee684f3144479686e304f223c447786a1092e23e43ad87ad096a0ed427288ec84f314441bf8f2d0dc601f404088e904f209cc46789d50116093482d42738d4238dc139427991d2144479686e313661a843ad87ad04f23982462c24d13a90c9605c80b5010601fc34585590a1d09e64648113122109ce24b8e61096a1394139811311920ed4462427392220ed448642719d2615a2132c9571d520dfc47e827104f2099446e89eb0d3a02dc03e8081005201fc28c814f05ea1b8c867904d213609cc37787d906420c2494690c684cb23f4138837f04f2237413289d9049a18d417a807d0102148c192905b02f64382132c9d511fa09c41bf827904ca2374041807d00fe148c4e0863b01164134491850b144e3c8463348c1816e02d41b9838c84cb0dfc47e827104f2020c04089170a522364126826511a22304464426585ea)))) (q (q (ReplayFast.packedGroup 6 0x18dc6a649c38c6618c46a1499581ca0b9a4c3d1d7050a203a4c2c1131221259e6838ead1a05228e02f80df11450a7e06f829e92a30a142dc81e7042523ae252850891bf1ab4912871691a70e64219841e91730dcc1b8833b23ad19160f68644916f01241f885a3078122d623885030aad21fe43f8a39040e28fa43fc2010406293a32cc1bd06e1195e32b80c50cb1212615680dd237502b603b80f303564992012c6370b49005617691b0801f21fc00788b507c60fbc1f68061017e02b40318025002a122c42490a7216e0f4c2dc8233214122d602f800f00c221fc4c289c31f6922ce0c0905a90ff3eac1f1800f1f3a21260308fb107d20fb485a47f187ca40723b6c515093212d22dbc81d108a15b21c8c717234a47f204cc03f12cd003e1f18099004a0054790800f0132270c1f183910b6d1d8e2b98b588b6f0f8c02f84cd203a3e743f8435d8a0605ba110c577044102667d58098844315e43864099801e1db402f88d31f320aac8288fc501b23e9c36b81a510fe0f8c1108fa301320d741f2898703a2237c03c80011fde16dc9b78f8286bb1db41558fc501b2069407780bb00be00843b1883f06121dcc95083070f1e0d740e4831502ee05e40b68fc28ec7017c7d386d71f8a06947c78dff0392237c02f900d1c6201dc45d89e1116a22cc42488b68133017c00780bf017a026423384590cba408204cc05f001e234c7cc90511f8a0ddc1ba82211f461db415580d9034a21fc05d80ad004200543b183e5130e402445c81cb02ee05e404c8fc104d205b475c83151fde076c9a487a71d9522e60d2805f11be01e403b8fef1cfa3f023b1cfc506ee1db415580d91f4e1b5c0d280ef07c6017c80b900d072e011c45c88df26d23fe47f888eb039615743b148eb80be00840bb81791d723f0a3b1c0ef0fc21d8c72d4221801e1db402f88d31f320aac7e280d9034a21fc0778075007e060446f81cb0aba261c80b839711d61f841108763076a0462475c05f017e02ec23285592039237e3c583dd0fc1234e007905110fe0f8c02f8fab1f8a3e9c0d286d71ee23fa478f8f8304d20dd41488fa3007e21c60c08863819a25423b6c06300be3e947f04391817e02b401280151e42122a007cfab07de0fb41f4887f001e41441f180631d2621c446983910eda44f489a86d714d238fc475476d87c60fa41f68e93046e1db443186d7001e08cc46f486387da3b3a3b6c23707c60fa41f68e9307de003c056876d10c6456c148904a8edb0f8c1f483ed1d26003c36b8e3f14d208dc8ab439187d20fb41f78995072241a471f906c87230fbc1f683e900c60e4489e8e3f22690e460c0807501a600e400a80231f5a1db4968839101193eb60d280d3007203bc07a821d04360f6c1ee9264932b0fbc1f68063132a1b5c1f183e907da3a4c0078fad14d223aa7d6c6d707c60fa41f68e93001e08cc11b88df94d2440a469c3e907da0fbc0318fad21ba43ac71f823321b121c6828887107d20f8c012801511a640547d648d387c6410c82883e907da0fbc8c186d70a220f8c469853309cd234e82883e907da0fbc8c186d710fe02b400a927720d2060446988df0d9a223c3e884cd0acd21c61f683e907c621c47f2856f099a4602438c4e309ae0f8c1f483ed07de41bc749800f00c641748ad9157223a21c411991029d273a4c7b9505d94d24172837c4d707de0fb41f483e305a6018c11b913d11d621c489a505d9f26460a110c03f00ea03bc0d28ff7019a1d3c3a592a10e5a1f84110812ea0b709d40465053895e0f42828c87f208b0434822504b817a02b41c382e09bff05dc6ff4ff783023fda7fcc07903b61ca27fbc0cd011d3f9601280150a5e0f424b3c18112cd228601f80cd11413f1e34984c29f8b017c7e283e51f8d3e9e02f8f8f20360f9480f4fa587ca3f927d1cfa507ca3e8a7cccff707ca3fe243fcfa7209621fc2668f989f63018402f8fb107ca3ed27c7c3eb1f1d3e661f1806100be3ec41f28f991f69024613a8090a09b163c2de504b87d221fc7d384cd00c242ac0a190709f4f0f8c012801507a2130443f80bf015a01847d383ed091a13348394fa787c60054012805f07a2130443f80611f4d29a67b88f1f070f0e1c53450478f8a0c12822c06100be051a821c025002a405625f83d0a0071ac48fe4ffb8d8e48541804fa7899a3e9a7eacea50e713eae1f18f989f2f3b847ae4e93804a005435486a707a921fe749887f00be3eac7cb85730286400a7cbc87f1d263eac7ea814309ae0f9402f8f971ffd3f4e98b84348b6f116402f8ffb1fde01e415887e10e96185405f80ad00be009400a863d0b6e02742158fd31f464054137843901213fee05e802304c218f430a4fe9817a02b4172417182e213b27eac87f1f56017c0a190009e9314547a44fab87d23a4c43f83e31f5615cc0a184d71f260fb48b54fad87da439a7d5c3e309ae3e4c0a1916c9f5308cc8844e939d2627ea7cec025002a3c8626b83d0930b0f8c6f3487f87c602fc056898507da0fbc790909310fe4252790c98507c63c846f383e907da423c7ce8e3f21053e760318233210d3c861f1898507d20fb40318f9d0ae6421c84784d710e23c827ced0911f3302fc056848c83bb077c0ee872e9f171cbc442498580be3eb47c5805f0ae63eac4c284d71f2f0f8c7c9c025002a0f427c5c05f0fe2) (q (ReplayFast.packedGroup 6 0x1474699529d85da24a26c9c69d19ad34fe69f85171b254a6623d85668d931a74364529782924a561a3833486fb071c1be47278e4e47f2945c74d250f47b43f68303250e16aa837d1670e9a19b48375287875e04342615283a506147428f8a88a50734d42928aa6a4fb49f45ba8525149949f628e851f149149e629584a500ba01642614e0ba42e052470552758d4638ea920c3532371476632191d924823ada937c6a31aee44d458a5079a0f20982936c68d0bd1300e60185131809491e3189246a4d71a8c3ac51498a26452239dc73b0d8d22661a98898a4cf18c47518956a4c7476492092449127255c42ac89310a9497e0c782a2a4b714542908d2aa4b31a3494685eca0f3164c83c5197a4b21a846d28bb3167a376c37086390412465a91cc7c52471496628a851b1b19494631b83bb1dcd49361dc84b4a48f160410385a6a48b190c35a8716a48712647734df185da1e946f8523f8776389a259c4b3236148e633682fe9a531454290851b1a5142ae0e390aaa26b082489a50f9843e43e291bc67d0d02178a79acf35097548d600d8712a46714f438b50b7892e42da918c2ed0d7a1cba567c6310c6a2b3a915cf6b0609421e3e887ad210d48a629e884aa10f125c29e9086a44f1a544075075a0ea3aaa912c497243f42dc7ae4ee78d423b9a908c5810dbe1a8417686b923d61f043dd87770e5e12c4750520f84124446888919aa417082450bc2ed142e47f28e2c6e7067e05948e24b0d8dbe2bf4586863323cd480610491eb85da0bfa7cec52d067e3e72823d0470ddd479e3ab879d23b1476e19d8e54a37718c48dd51d98b0e190c31351d38c6a18cc56351c99f560cfc8e3c1650335471628486830e1938ee71d86eea37f46fc31c8637160146fe597863b1a8146ee31a863315fd2a463ad87a108a12a168dd91bd150a147454851bd8a3e149468d51bb8a42146c2918a86a367015493b51a785da464a434c1c710d14036169829c927f24fc80651a58dbe1a8466b50ab86a642aa8cfc6330c6235128c9c1f905fd45b63e187c50f5a1bbc33884b8a2cf1a8c66b49c78a7a271c75551638bfe2e8a8afc53d04e1455e3188758a2930bb424f91b0a28f300c1a98d64a28b0c4c0a351358dbe1604318911da396169a888c2ed142d23ce36f85810c6223ca6f4c6e71bd1440e08e8032a1fb151427b50f58d6e15144254c8d8d5a3232879c00f135926ae00789aa92ff003c4bf4a2f945e14f44fd4f839f061712876c69d0d4624aa875c6b119ad439e15e82669c034d2c70050e1821a0c0286cc4970ffd434e1a3830ca19f0bb418150cd8d4a1c7438650c18d26178a645c631191542f635c83530e313e960ae819a9dff1b8c3518efe9c2b4d0490a87388ccb385433186650c5620d427e4e15a43638548fa8fa499271ab4649908ea177480c38c500da3fa221c909881d201942e633c84b6a16f3cc425b50b583f242b61d785c2a1571efc7ae50a19bb6368c36e90a0a14f221c366509f8c0a163c84f504d8c0a413271bce37097142868d9908e941705241a387ff05d6282a84fc6c10bc5426e3dd82fea12f190c68550958c8636d2849c6431af142463218baa8bd717ac443508f893223c2843c4b507ca159a841c49918fa47dc25a44138a723f52129c5ff04a50df61be84130d8d383e24b8e0ea0ff007410a507b85be0a9272ac6a51ca9366e6cd92010e213a9675291fc8c5b161c321862ca0f3079c2e150778772477a2dbc113038e16dc7554e0f82261ac47075075904a1f147ae5073841a170a838cabf0226360a837d1ed060141b634e86a1171141a68f68f5ca0bb173446f4e158dbe385282dc6dd0eb2221c39c5051801e2422825c8870d8d410e34f8ff6a04301c40a350178bda183280ac6311ae53fde36f86311fed403625b90098cf20c026f0c6e31bc13fde2c08e149fe31b747f7c6ad19ad3fa63de86cc9fcb1ab43598b549fc31ce48cd8b549f8b1b7436f8bb29f87125c4684fc1974a3e3e3188bae800b0ab40024bd780ba2f5a5f2c0cd17c92b9e0d68ae6916703644594099819a0262633c70118cd276603a89d880d3035c03446cb8d2a1b2a51cc6311471228e03e88a2812301040484eaf87de3e3a4f5c1af13d525de31889768be317c4757489d81a2227262bc03f18ad13ee28984fa94cf03445334837856620da415c0db1055208e22f88229f6b0ad497d4fa38a5a3e8a749c52b1d253ec60f7822a92a301744a848d388ae234a45ac1bb11693b260dd835c9d7b00fc7fb4ea18c623a8275ac3531005216e0e0885a9d57146c7304ea781c63b22552c0e31549379603b807b1d6a01e475593651d4e4e9475e868f0d0e37920b9c6e50dce05cc017925901863c9c0dc80109397012c4e54f6f8dce3dba7d5cf211f5602727d6d2df085612941d284c29f57006c00e8261018a10aa7d2c67509f93e8e0b2850a9f3b05947ccc5090d2e475a7b8c07700f2366a790c0b101660984018842a99f7287467d89269d9f11d416480c69bcb17542f68a1099f71a8c67d86df0c5e23ec3ab807500f2065c100828099f71b7c317863d1412379467d4ead84120a02749c16511d5396e15f822c9c7f00b400c82148d970ccc19c833d0d9537fe0f2822a9a071a542f44b59a49a01aa534c47510f5088e0ed8222947f01640924a3987763a824f0c9c31b8e) (ReplayFast.packedGroup 6 0x349c694808708a1126e2a18862810f3cbc351833f17ce4b143ad86ef24361e843d687d10f8a1dd46808cf91832368c4f68b211a6236ac1da847b05da3b9c25d88f90ace112c33a849b093a045404384610a860bfc0fe826f0e5a18a432592b49a031a8c90d91a30eb61f3c9be8bff270a345c9c48d0e97ff1a8c6a78d5717fe23c435c853905da053430f871697cf3cbc5f3862f20124b2c3568c2317d72fac31d863315bd308e24c86a305da47f44439213103a1e9417f876d0afa42d25f5cbfb0c6a2b625f3cf2f0d46490c5f38be99fe2306a5f3c6a30eb61f449218c2f17ce0ed45f7937517d52f9e6008be720b614e41f8856688a30cfc40c8d2702ee4bfc2284a019bf61db2228cd291e5e1a8c18a875b0f421eb43e78be9184634f46808dc314024d846c88dbb27020bb41da86b9236e46c420c845126ba06bc2c6858b007e0444009c1550ef6004a5f4cf2f1a521a8c3ad87ad24862fd45f48c0f076a1db2693cf2f0d46346c9b993711a4e35947f78d629a4f4dc46934d87a3c647f2693c6a31a4e35fc6928d331b0d349e79786a31a4e490c6048d331819349e3518ff11a4d4dce68d8f2f0d4635bc60293731d3d4e2620c908ea70f4d9440785c326571c1c0cc51d3a3a64cac5685385876a30ba9c1c49910014e0669e93611b2246a46dd537d9df231f46ab84191bb54dee24c91a8a0f341e41309379803600c41e84d598dc21b7c6c64d1b9a36346628e85131a31346e68d85171ab133be9b2880f0b7d339e673851d19dd4dd620c8c929e5f1b7c7974cd79bc61f1417f86730cda335a77cc4991df14bfe97f8d390c762ca29b9cd1b0c6635aa9b8cd7d0c6a2c429b5c6e10dbe357a9b3c2ed0d660c329b2c6950b264a7a9b1c2d706f14d866c884991add4d766c88d6f0a2a12e29adc9cb028d4d6605a92faa6af125c77352a380fe007c99350838a2a420a925d31d06613a4e03f8029253d206692583c71d2620649518b9c9d2714cc2528e9302ca14342389102a497137492552a396e62dec5c98baf16da106423d8e00a49714cc925881925462ed440c8fe516e64d147268d92a5474d1472692a3173e4d463588d92a68b1b8436f8b90a67b1acc364533988e2156299bc53d0a6e2e5a99acb7b172622f45d753338c062db2998c5f917553fa634e8fe8a65718ec5bc4b738a3a144c5b9532786660cd4040931ca64701fc0408334a63f003c4d3531d85f60bf401951ff8d4647fa98dc6e1261f486c8fa870ea6071b8436f8da2a5a714dc8db4de39122378a925c4a5254d481e08c924b03952066299833f103212947968e9302ca143423892fb0ab1440e1d2842a9a6710644784819903234cc804cdd90c6a2d02699c819260634cc6d4833f0d461b8490d91f50a661c3c0a492069c0314dc700919090332064726d2d30c6618d4581481990324c0c3518e4d20124c3c697851d0dba1d6c3e883c722054c6623d8cf6a61f1a8c28986dd067e486c47891a3083214e49228d531a921adc38b8641213d402640c9303257636841e383af0dba1a8c299833f0a721bbc90d87c523ea35348d388f9010a066c0cf8149021a402427c51a788f63432726c819078e4c0c7268d2f0a3a1b74351875b0fa2440e29e929919ed3b762c386431cf23ada726c5130d463fc240cd3031032469c96292cb0a6618bc353833f0dce1c3472681231dba14e436891030da616f2962d2c50c6618d458252c5967618ec6a751a7a58a206498186dd0d4634bc6d08da70a3a1bbc90d87c5234614f49228d9d0b1e18142e091a7182d4b1640c93030a72144c36e86a3067e1bbc90d87c5234647d496288f1248a10646a98d490b1e18142e0870f03f2052498752c589ba375a40cd30310324b14965d2d30c6634ba962c6ed2589206698188190d4634bc28e8ff0903314e428986dd0d4614cc19f86ef243620643e291f5068e4b2a98bc121033d4b2e28992cb21c21a5c9838800a58b14cc19f85390d5a47f4443888524264d2c8d19205068e4384400814906661a5c34a92c4a1c3125433c90e0a6074c0c6e0530f901e4c2e17582fea60f05241995303a606363a7a1cf430e31440e29986930b26164488184c2a60b080417f53039b724bfc35186dd1a76106428b921b23ea43f2913c5bd244e1712726c4c30da6393297fc63516554bee06081c123dd4bde85e83531e8523c628986df243647d43ab879d0a7213ec47881490cea19ac315884b252b092494a52f1a32236a2870d0e1098507ae0f5820ea1fb127c87e4f2f8dba1b846d242818d461d343ab91ed032e0c0c14080851e5d4bb60868198a5d708048f552438d66459a617c6e124851abe35786b3185d4ba60fc858f25cf17bc2e052e18a5a47247ce52d79d6a30da96ac51b0a26357a969cd4d0c762ce2967c51f0a3a2a2a966c3a5085d4b2e261810d20dd4b263589166a58b130c08692c50c5e41be83786670ce624a2962c5c30b7a07e42f785eaa5831ce44fbd1af110e19dc4fb52bf8cda21328c0d18107d2407295ec10d0bd717ac36652bb8a3a144c69652b9967a18e46e552b7893e13da945c209251534ae28e85131a554ab61a986d8a5574aac28b85131a794aae6c8851d1a614aa629c9244a54f048426152a5841249d2951cb750a2e2e3294fd1d706660b1c130506f8d3a41ba69fc69d1d3e30b2699cd3f0a26))) (q (ReplayFast.packedGroup 6 0x22f465886b70a7a1c5c9228641213e3672486c819010e0054228873f093a3cbc6098d511a422fec69686b905da393424c86a32362486c2be91f51df205244864c139c9a3cbc351921b2346304c3608c238622239a39fcb8d093a1a8c40c860b0c0a331447e85350e7e33bc28e8e4d0dbe1d644548c2308f634549228d0a99df14748d38e4d1bb21b74611473f8d4639346a686df1aaa348c6a492450a361cfa662c81908a2182c302833f1c9a1a8c79787591152331467786a319f233dc6998d1499f311ec35186ef0f8a1d64422856719f20ed46178ee7163e19e49824cf98a7a3612677cd7d1a1a4e146d04cc59a9a304e6aa8d2f255235225a3d2eb15f52c2623d8cf0901f1a8c37787c5067e4d942e082eb23fe0bfc08681f9265616fa1d3c057033900565c68819067e0054407852d02ca23f429a93590da2349c34b850d010633e41d3480f9e5e005424e86a310322d1c407858f1c9a114437787c51612304c658cc1b25d62c8a609c58f16121a8c7978e4d0eb61f3c6aa8b4988324bc2584cf2f1c9a2c2460b8b1f161b080493a4b098d4639343ad87cf0eb222a419f8b0d11e2052420c890d1a45203e5a38f2f093a20642288b091b0a36a472684991baa1a8c40782ed187d203e4688c3e8b834d9494f880f003600c41e885c096131a8c7978e4d1032114490d87750eb222a419f8b491b3a1ad432185870e3218a41a38249066a05245844bf991de16f25a4c8f10a7210649228cb11d6a2fe2584c6a30eb61f3c3ac88a9161a2c245a482ed255a3f0c6624b49982614f49224b099612357465c91471da12c364788ef90a7210646548eb517e12436351874d103e1bbc3e2833f093224343838afda5da12da486ccef0b7e0bac8c94015867e0054296816511fa4d642c5cd270d2e4ce42864015971a393468786df0c0a182c24e86a3103205dc18a84510dde1f142c582eb15fa01dc00a93051681005636f86a31c9a1d64454890d0d461b7c37787c523fe4c145818ae1163e1ae424c801495fb1b7c3518e4d0eb61f3c57e8b0d1b092bf635186df0eb61f3c37787c50eb222a4302890d260a346a486d093197e42f4605458b867e162c0a48b491a4e02bc486458b8dbe39343ad87cf0b162bf4586cd5526f636a257ecd171629162e36f875b0f9e2bf42c58d1a95fb345c5868afd08322c22693d1d71c960cca68dc51b1df22c7a2c5c6df0a36486c3ba875b0f9e162c77c8d9c9a2f361436f921b0eea162c6bc4d0f893a1a8c40c8e4d168e23f429a8d1b1a1e1d6428e851b1a41343e4548d16968f393424e86a310323cbc22887591bb222a45a38d0e9a371b746ec4d179bb2343e61b8eb519b92d1e29c8da0893b4bfc35188191b721b7c5a386ef0f8a2cac9758c20874f4d9424e83a6971b021c5da8819010e41b47268b8d1a022ebc36f8a009a03147428d8b7099f30cfc5ffd359121a02cc2ac4b8d9032021c5cd86df17022dd4290906d1c9a43aa3dec75911521c5a043c819010e0cfc0b293650f7a4b145c68bff1b05308e3ac884502ca14b419f85670a6a066c7cc8fab0a152ffe28d86a31bae354c61e86df05da125c3a688d11dce47b46e983af076a47ac68981f90c0e17025f4c37123dd2f9e36e86df1bb52e363de8dbe96df11c42154b49a3ae0ccc16390788f7b021c40c8e4d0f7a2dbc28d8b4896df39343578b488f7b021c72687bd1a7614845a44b51876a477a5a4c1650a5a0cfc976906e968f35b45a2c5211a7523f60b2852d25c2142a410c5351f451abe28e8d22874f23f41d3850c810f2064228808720da474c41086af1729208640c808710422e245be8b9f20da12649698bb09043021c40c906d1041280674f8b5293db3a7c5a848f982920662410c81908a2474c357d34521d51276677922705f60bf44774087810e12746d3464b85da47fa24ec49d103211443519303258a1d6c90d91a30f9e0cfc3258dbf26fa22f45ff464b985e4c0c3ad87d11b76376c6a790a10a7239b224ec81908a24c0c35192c50eb61f3c6b78d7f117a3492043c08710321144965849d0dbe4b2224ed2cb0d46305458e82ed1bc61f1498241fd8d463cbc9218be8810f021c41084990dc21a8c40c845107c60cfc24e875b0e9a490c61787ad0f9e47b444483af096e0434088811503fa1abc0a4936511f20bac366864b05fd1abe24c91a923fa1b348cc92e90d5d24e62c785c083fb0ebc19f859915b207f40a493652332192c36641fd927231f41cc83c10fde1c940fe9198893b1b8424e48f9867e4e1a2c5ced10c86161c73c40158d461b843a691ed23d60114176875b0f9e00542c6858a904320843de881926e21b8435184511402106447c8b1513da3032500c6e10d462c3c60489ed85da1d348f6930491f31a8c19f88f090432064691458b8dc246dc3ff91a9035e162c07880128f7b20646b644519a52346a043c08723a620642288b730f7a2df45b78b89172a2ec424c841910411ef6043881908a2474c9a2906d0f7a23e45a58b731d3d23e65b991d3268a41b447c89ed1d3e2d124f6c499076a20843b684190f5a3c145a848f9a3a63a7c5a347bd810e20642288b7323a64d1483687bd23362d22228cb7516d22d345cf8b8108a22e32410c3b508f612d422587978f2e2082325c1f925cd12763178beb0d66308a228c3b50d662802043c819067e) (q (ReplayFast.packedGroup 6 0x1ec42c08ff70c523ab413e8649019e023c3a5875501361f743b7841f090214e477c856b07120c125cac14d1769208628d869f17ce2ee410486ef0f8a47ac62042818a3637c434f8be7067e0594296833323ae0d1c1248b9510422ec461c82090501208619f816523ae092419983470a5a146c6f8869f176a1d6468c8ff7115219b4208882124092e565dc8c1b1881162e28d869f1a66162c1048b949bf71a5c6624df18c7218c459d4ddb829a360a140c52d02ca1ae4176833f0502212c12485351f31369600a8dae9aff05346e64d6f8d3e18e46944d65a38211fa6aec51b0d3e335c3ac8c2f0b46429a6abc0dd09012d2e31c869f169634a61048cd696974d1474f8b4a9a372ed49008c3c99eb48fc443459b8d3e0bb439787450b36221417f85a30d8d33be31c924299bf18c41018f7699971acc6f84cad88c6107a63ed3030d3e316c2c0930f1b45316e3a6875b1aae1f3c3878c1891bb144c46e4be99f16466a5bac52116e9280634f8a0096e71b1c8d68f7e90ef0eec1dc8cea8f2f0ed48ef879708a518fe43b8b2a829b053400a8daf029a18fc6dc4b61868e2c9a465c2ed11952c9e35b849f0a8a3a7490248f1883243f231fc14d0c7e23c45954a3d8a8a3ad2478c5810dbe21de34f8c211b1e2e7410482ed093e1afc43b91ea90cf020c9cf463f8a5a1a9400a88670e3e18fa433c165067e331434b8e930666475c163886717d122f684a8dc090cf059419f8cc50d2e475c322824906660d1c749852d117a1a4c345814d0c62030c97d8cf50336142c04284111916219c3d88ead165a476459348bd973a053645e8015067e05dc18a8b6119be28f45d286a3029a365428991bf1995053600a88bd16c2337c18a8177147a2e9435b8f2f09ba46ec351853d067e31f45b9833f11e21d6445487170c3e05325b9c6a30e3e2c6431a8cee947b3cbc1ba8d991b962cd45d485370a2618d4351921b23ea1c3c51e84dd1aed2d8626e8015117a2d845b98cdf195a137468d91bf0dba1a7c38f833f0eb222a462d86d899971b743ac88a90db20d1c90d91f50e3e1c3c6658149010247bc15e83110715346e34f86dd0c621d342c0833f1a3605344784d1b8b021a7c36e8d611a36305a60dc20905da0a025b9cb61117a00545b984dd062a3544797869f06ea05dc47e921b23ea306c6d28d810e1e14dc51e4c1b8d3e354490d91f50e9a0dd40bb85811a52306c6ae9383147b1d3440f8759108a3aac13885670712068c06d8a3c9abb303424f8d5785da1afc3ff4d518a36144c6b24d298b021a7c3a685371837306c6b28d1b85da1afc86c4b7396c222f400a8cc5092a1a2c25281650a5a376434f8b730a3636125b9c6df0d4a1c7c4d9862f067e1d3440f831111ce06642f7810d096e49ba5b0c8bd002a2d8466f933716e61adc34f871f067e23f4677c84b18b70d1c62d4cdf917a0054352871f0a5a18fe31f89b296c31a7c5d98b5516c22e5c99b849f236e2dfa5b0c6bf1766160431889311f8a1a7c19f84e902ca331424a8697094a475c94f8b8b0492075428d8ee72086486c8d883bb07660ef43ba82f919f21cb42318805083d2d261038ad6921b39d431448bd99de005445e8d2b11fa3cbc669890d169214f45b08cdf0d462e9266fc33f0eb234cc4548eb518512d8647e8b770d6e1a8c425835317ed2d266a38dcb1752127c29b86a3236d24366cc853d0d6e2e3c351884b06a6304245ec01519de337c289869f11fa3cbc19f890d16c222f429c8d330eb222a496b48bd8a261a7c797921b23ea2d2445e8b3c9693144c34f8f2f243647d437787c516922ecc10491eb18752d8647e890d0a262d8429c869f1e5e23f43ac88a91d6a2ff20a6c513243647d43ac88a90d6e1b643878d1b02992d86289869f1e5e1bbc3e28b7f160e08248f58c00921b1a7c797833f121a34a45b08d3315e92d86289869f067e34cc3ac86ef24362d8445487c523ea082436c870f068e052498583329a5314e4289869f1966160435b849f10964c6c8d88d1b868e0524175833299bf33bc6648d1b1b51200629c85130662475c1a38149109619ac4004ccb8e1e4a5c36c490d996e332c4868cde9a3714f458f8b930412345c60b45ab875e16aa68cc2090501300e28d8c029a2f3ad4688d20323d5343e1a98b5299f316043144cf5a4f617b2677c165067e331434b91d719de4d646934cef8a5a05948e4850a998b14b40b2833f1c0e14349ac93389963146c6b94cad8a36346263ec51b0a26356a609c6e10dbe2c725ffc20917f721347bf48358dc21b7c6ca45d7843e175a313cc7d106a189a5c6c20911b92be620c844a94730ee45b2490d893e4b4a278c2ed093e13c247ed1bb237d162e36f86a1239628e200ac015067e059429688fd26b2162c47e8b8d0a5a1b9c19f8e5502ca2ffa40cc6b119591cfe061848a802b206400a8b9d08a22e1c35093451c9a486c8fa93348b8311c496f449da3ea13e2043ce0523bd005640c833f010e005439f849d02ca203c27285c0901f1a34611449d921a206404384510e7e12745fd84e51e5e2be40a48e4d101d2be679786a315f24dc49878d5e95f33cbc3518c13196218ec8048af91df20ed4419881f0ed932c690d91f51df24e146884c139e5e1a8c6d28cf52596421c3ad4bfb9e5e243440c808708a21274351863324361bbc8d191f50f8a) (ReplayFast.packedGroup 6 0x2c8688d891f1fe52c76623835717a92c661a9834d17992c5e68a847b1aa92bf63e588aa95cb14c486640ff81fa03fc34c4a019402446c11d8ff295c714b4283491992321ce256fcd1121792b6e10f91e095a330fc1a48c98959f145c87a4acb812a066a51dc4ad0a11280611c82431fb909fe34e827e922f07041b8490d96f611ec5b648f786ca28ea24ec4990a2a127246ec581122d232e10492c090cf059428647b1816202bc1b8477588e6219a2f9c5f31ba519ee28a85211a5918a616083708c4b1b7436f8d808c3f358428b8d228b570d4c1bc41fd877607f2275c2090d3e1ae493a92011a2e0bb43e284eb0cf5127624e921a8ad71adc324871689e313c428a85171a4913c66b185211a6107f61dc8cec829b0edc30088c8802b1f0c3d691de8027004c6d28015029a004c0fe8dc9165e30a45d184b3840244420fec1fd09661a5c0098015198a34aa0fec015096623f4175869703fa004c662869d09e215ac356853d23fa127c36f8887110a4d2c42f87a523464644312861f121912ce2d58013002a12cc3148d2a8b570054259862903fa004c19f84f10d6214dc24f88cb0ad512ce0098015196212ca278c6df163218d42d544b389e2005400981fd0d3a1b7c2b587750c6a2b3c58584b315b91dd6009801509e207f42b5853d0d3a1b7c19f8afd0b5730449218b8e8ad71b7c59a86351a7d13c600a801303fa1b7c19f816506660d1c47e8d3f0d5a1a7491444b39632125c649861b19950a061a98b2683fb00546bf8013829a004c0fe8b9b1b762ca49078c1e83fb07f414085810dbe004c34f8b7309662b6c3d88b16896708248888c2083fb07f4140c14d002636fa0fec013159a2d343598cde8027004c0fe84b3050213c42b585ab0a2630549078b1c8b5712cc0fe8013050213c42b582eb002a23f434f8de30f8a0bfc1048c13140115ae29982eb0d2e0594703850d08e22d2c08686b1125113c614080130a6607f42598697029a37c459d8be716e6368c28985aa850307f434f814d17622b4431c8bb31f8a2dcc5c885131fdd004e14081fd0d621a7c0bb83150ad61dd45b98f2f09e22c7459e88f7161e2b7c24c8539199647f42c18585110e221440e934b23461db425b8ef9242e0ef4088801289e33cbc31c92a5187613c460a47758a3630249058b0e802706b4009456b83fa2e1428d828115a218e400a916316f233d47f041fd95c618c425982eb0d2e331456581fd0ad61dd42c086df0d3e2b843d8c49f19951dd63d88b228ad714cc2c086310dbe2c84289877483fb2b2c2598697198a2b8c2c086310dbe0bac0fe8ae50ad62c520fec6310dbe1a7c10488dd0d6207f2565c4b30d2e331457185810dbe0bac34f8fe5171a2b2c561849f17d12e365718fe519bd2c8634f928a95c705345ca85810c621b7c259869f171a2b8c35f8dfb22922c825c6c14d172a0a0429985810c621b7c25982eb0d2e1a7c10492870e9a4aac5b9cdfb09652d2e2998fac8c7f145c69c44b3896618fc6dc47eda57e169a31fc5810dbe1fb431484b30c7d2bf624f875b21ea1f3c1a3930709f11fb63f684b315fa2ca41048639050236f435685ff2581166e359859a95fb0a0435885810c62094c3f64ae58d5a094a3f6c4b30fda2e6a4f6c16506651fb62598acd0fda27b43568cde942f151442649ed89662e823f6c4b3029a2e7a324d34309a113c6289869f0c9112ce3f684b309e200544f64a01a4862b7a4f6c5130dc223f496448cba3fa213644388852696468c70584f88fdb12cc278869f0fda2b4431c85130dc227b2410c6ad1d491fb625984f10c62144c3708a008c9318e47f841fd8c62082450b8c0303f912ce2788015096618a447e8b930c921ec635688210fda2c72259c4f109661ec45c986dd109a4b5458e8cef1829213631888218d5a20062c082528f6313c4259833f02ca0ccc1a386d9191a22aa139c27311091dd69078c168c93192425984f10c524b2c3ba86eb163e1ac42998209024220042c087b1092a19e426183af109a3a82400c6b10fdb482c60a47b18d3e232c60b47758d622d2c60991668c9312cc3148b928b571a7c104874d0fda47b418282ff021a19dc2d584c289e319240a68b950eea052427847758a261b842748df10d3e1dd424f8c5a8eeb37c433a8c7c89e305343248b950a261b8414085331be21a7c19f91d704921ec42c08775041213c457147b19be22cec60d8c388eeb2e5428986e1029a37c434f874d23da1dd48f58ae28eeb1a7c3a691ed1a351926140814d1b4e18a62528cc48b1718c45b9456b9646126434e8ad719962b92259c281029a12cc7978d510ad6465c318858b1aba2eda2c5cb231ade2e5a2b5cd510d3a2c546c08b8b0bfe44d2259c2810d3a00546c2851b09662cf495c8d29176512ce1408d850a360cfc0b291d7049214b434e86df0c621d347fb881f0822143424a8afc8503053400a82811b990c0e9089274850305346df814d167e376c14082eb0a3605346f8869f17ce2e345ca42819bb6146c0a68df10d3e2f9c19f828110420c0c6d185390eb2486c45491f51df205241998c39068e200a181c581029a37c4410851b0d3e2f9c19f8177062a2e5410486ef24361d5c2c587c523ea1ddc2b582491002306417686b909660c0a2b5c2090d3e146c3ab87771d420ef41d983b924361dd48fa86ef0f8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c3888ccb21d607e4103857d121104ae4fd9003110a468c443881d001e02fc05d8559043a04ac1cf421d93f6400c443881d001e02fc05d8559043a0e7e38b89ac843b1ac4031853d072244ac3208de3129617b42c7857d129e25240eec63104a504ae031853d108e1b6205ec0bf017615644fd80bd02561b444ac8143021a1c3c51a851b107e24441cf83091b0104ae4fd88bf1b4502f605f80bb0ab227ec00780bd104e1b4205ec06300c2017c8768a351b4622ec49589ab09b6276c0ee812b131a02f44ac8d1704623d4a05ec0bd131904ae28d839f1176003c031805f06ea2564096812b06123f9c6dd9088825704ac17684970a362614488811504390e7e24b86b700c6018402f84d10ad63edc854882908ce1754069881d1236477a10ec12d14523f9c09686b70dba0c2410e821b0db2346c45480db08b21e941cf926483bb3f2484090df213a00e408881dc8e1f1c3c4ed483f8a3615a4422881d208a3aaa0eec4c90d6e14f436e851b0ad22114421881d234607748ef86d9072e225c41f490182ca1a5c19948479bc244aa410c52d02ca0cfc9bb470f89b626aa139c9010da21c3c1398821017e02ec2ac8929017b28d405e80bb00c625641b88846925302fc05d855912021b443878a3504e6208405e805f12b20dc41a98f53046e403a480c9010e1e368c4fd490193f622fe007882789ca3692410c9fb131a1b4429e89908e1f1c3c49286ab04e620841768929021a1b14030805f228920866c889fa8e4f14743ac470f8d5647f444291a30e4e1c3c4978eb512011c3e05f80bb0ab227ec35591fd111e1f443938ce7001e1a34345870f126e257445f84db10420d3449d89330a36125c19f8e07109a2502387c6ab0d8a09cc030805f05da1c3c494472793f609cc355897f0e4e136c4c047278d8a47f4443881d00c2017c755870f821a451226cc16503bf0cfc19940ada3fa223c3e88885104e221c9a5881d0d3a27744f88d511d56125c39386e123221c3c2b381151996134406d81a50736117c0a48de703be0874056427384e6003c26d89a684e728bc13989fb09b237cc4eb86c50d86171c1ba86ab23fa2c6e28d8887110a223c40e91a30fa2421c75591df242e2c6c2b3856902260e5c0d384671be137ce36283750d56277428d84970d8643cc4ae85c707c647f43938887110a223c40e88270fa23aac8ef84d10ace044c1cb812d08b237c606d81c925020f826f3c06300be3f9c864806b02f24d7a506c1131eb9244e1778320921318bc2e18a0c8e2f136c4fd806100be27746ed8eaa84e727ec497853d017e02ec2ac84d90d8a018c030805f04e63f9c8548717227e237c233806300be3f9c8288407080244ec89b86c301ae171c48d471789921b142f783ef121224bc29e84db0e2e244a139c6ab120209cc24b891309b641426f1c5d520b909ce410830904e6400a6f0c061061242c26edc10d028d36ee08981151453034c0e492ef00d5136626c8dbb145134ce0a488068e2f146c02f8717115222bc40e87d1096a34cc2b347178d56018c38b86410bce1b0a6ddc6d10d9e13944fd805f1b4a379c7c98fa707da3abc1f49182940727ec29e8a0289b327ec0078a290da213646d2c53d1359368e29e8a349b2314f44ae47278a361c9a6c0c0631aff13348954d6f910e358e40e91de9a7f18f47e385c29a670ebc23c840e916700fc45948678a5a219a67cc63119f134c639089229a57148c8de49578c62255a451c1c111450246067809098af033462b4a3b8a5a28ea631c63d18c5306636e8c1897471b9c5d148d18dbe2342519c1a3146534a61f9803d00d5346e2b38e5f2409346616f82dd018d344628b874c99eb272c14d4b518a422d42677c05b07a133b612d833499cf071c28f856899cb375c3198d5299bf14e44014cc5812a41ea65cc07f01061432043c51b010d32ae345868d0215326e19f80b5016e0dc49514c9981be027260dcc1b1956148465c4005819e0012617c515185d3256938874299270d0c6244c8d99ce146c2908ce898fb14749a84c759be606e40cd4c638b26082c2df44778aa211da5c8cb9119c9316e0618c55a5be0042623c03302c24c9a61dc53d10a530e61268de0983f0d3485d871084fb093413e4c1b8a2a145c6544c198dc61b7c64a4c158a263802253c3c5094e130a609cc1318ea145c6324c138a2614746314c118c7618d4659489f8492227a604c07f0102475a601c6ff033d233e8a188cf21f52ee60418bb897d307041994217886e004410b842c95df2bbc2854a3b82c628ea5f1c70d2676066a39fc0af0e7d2276021889c97ab06e41b64bbd849a366a5dcc3a500652ece2178591074a170a5d8c2c704cd085e10b8fd284ab188c12a4ba3806200b4372836d249e030c7a38010973f14cc9534b9b8a8a14f46c847bf8f7e0bfa5cbc6a320d92e5635c8e189723326c1a48c4095c714b4256816315c62e3e5b7850c95c714b457185090856058c8e74b8d893e125c6b14859a3d6216470c4b8582c206625a6c47b08a52c6658c8b4c96f30d345de4b21807201aa48fcb211f9e247c8784b7392da463259ec05710d52c8659e8b2087231ab41c84b4b8a3a2d2a5a6cc5506ae2f8a5a5c47b0ad90c8e1a6920525b20c8a59ec23d04623f72501ca030a6e27c259dd00522a608dc8964b2f82820652591c6a31bc1) (ReplayFast.packedGroup 6 0x2854100864321f1093e03e80810c7a254a0f5c0b7016a073c1b440a9811201cc05b80b5010201fc2f783711172197c3468c231429022603980b7005217bc94680b7016a020403f88f5117101ce275808300fa01cc040807f0bde09940f5897312b628844c788e10d963aa44bc83491f7e3fb47d0900b1fea3ebc127824d04a2033c22f839b035603cc054813924ca10643bd808902ad1b2e05b808100fe0cd43658709118923862758a210dbe263c4ad80b7010200a403f85ef142a08a44bd897d12f20ce419a8e0b125a1a5c34a87090e160cfc47f8cb90b7e238431a89ef03f2146471d497d869217347ef497b8b9a38424b9c4eb03d625cc32f8a1292e702e405b865d213d197e2e6865e918b09647c241eb918a09940f5898e84cb01f40408e1904ca18f41a082a083d7256c35385ef06ea07ac4bc834912e507ae00f80b5017202ac05b82791ede020403f83391c160c4c34b868d03d626324b9c375003e02d405c80ab016e09e42f7896f142a0c4c4d2496f8156007c05a80b9016e09e432e85e689d724842754953867a0a82490c8c5145923d63468d028d97179c040807f06721b2c93648c58156005c2728070864b020c03f868b064a14a428644eb918a02dc05a85ef12a6197c2e68a07142a253450d8a0f0c6216044b9869712de13ac611837089d7248436e808100fe0cd47058e190e1623d44c48cb909d6278a4b7c0b7016a0dcc4b74973816e02d4040807f11720ce44b7495f86ae212a32fc0b70172197c4b949358636257c49a835312f925ce05b80290452020c7f180811caa3fac2e48a0e92a71a3405b8029045202d4040807f11720ce44b78953141e289c4b985cd06ae3f7a4b7cea9016e00a411480b9010219844bd8e4b1caa17344a68a1b06ae25ba72acfd90c463faa725cfed0c46404a4bdc0b7005208a4041900b1f663f8c4bd83091299258605c80b712c138b60bd81ca918b28b42f786c1017202dc46289609c4f02e405a85589c33020403f8e049c17020403f833d0669381619d83349c0302e405a855a9bf7163c5ac4df38dbe18cc29287589be31bb4517c5ff145d379e19e8de304ba492a6f1c03302d64c9a31fd2bb0c7e36326f0c63d079a41ca6e4c2a305e7038493b410f85e6043c1804dbb8a3e1d626a7c6a71a9d255e1dd89569b4b38e41f68f8c947328e45bb4da381ae035479e45e5a80e17926c8c6b31dc247aa6c0cb9904062b3244dc05d11360f526a8c20704022c926a7c2910421336e33b82fe99971a9c35286149267038c49942098c72082264cc0d71a51325610389188baf1af42eb4c4f869246541bc824920192fa629191fe97bb1b8c8dc4ba78d520d145744b5991c617b227fc3ab09fe3c9a104c2090fd92c6e713904a946b28d42f64add883210bc8be4ac384ba0cda51ac2cb001928be10387ec940718f42df49fb83762fa24fbc9f71e523f5a4fbc9f7046e08cc88249f7a1ee08f488f42178dee1bcc14e821693e30354154813893bb1c1c384819a93b700c4014802300360cfc92548cb8d5a18e446549d78d521b94295870c93a31ac429b91e48c931adc3249204939f03bc0d29206939b012c64c486b80aa21aa18fc35705ea0c7a4d6c49f1e9d26ae23a930c934f14cc26149a58b9a448a4d1ccdb189e0d5c5ee49a1834e036c3b049918592099a3f1d19506921f8a4c6c98d2216454c118912c931b263411f82352235263687f823921e123b679b88ec930b1a84291875892f717342e4913892bb25ec4ae49818402080c5d3497f92fe2d3c1008adc92ff081c1018ac292f717e42ff8dc483d7013c0f5495d9b9a17d46e949598c02373213cc279018d253e01d806a929700dc046494981e6055a4a0c343033524fe0fa825e927711c428189f4926f0694514493388d61232497c2ad24b924ae15b87e0845f0e6c1174929806e01aa492c0af01861232190c2f5064124260278215041e18f42de48eb8b1e18142df48e383da0b1494648bf81ca20c245dc46908ba159a45bc33b0a12143423883a511ee4c9a3f6c8b70cd21fb245bc9f70d8d22b60898523127d225e29b8e2c90df1a8c665485988ae1202423c6930a1214341d68b6e90873bc4902483f8f3222b2414cd6f1be9209e0309327020200ca38bc6b910b11c3e27990c6829f467c6e486371a9d02a61cd845f00f606ac3b0936901524b0c968841f2692053c04946d1a43208aa2e7c03901e205e40698157192a01aa2b5c433116d0e7e07881a302ad09ce2359277003a10aa0eec40901ce04ae2b991c2817b038c2359277003a3c9a05dc52b11d502b67988eaa801f24940568273017a04ac4fd80bb12ba400c00786c50a7a0e44320886f03b908761e3863d11ad02ee0568273017a04ac05f80bb0ab227ec0a1895d001e018c030805f0a7a0e442ea90a921be3f9c84480f581a603d401c8b58815b09cc05e89fb200622148d1800f0d621a7405f80bb0ab20bb405686dd0a7a4ab41c8864103ba175403180612152173c264872e83bb14f43588063163608744d185ed0b1e15f44d281dd1341087603184db139e17b42c7857d13a2273480a8252815b09cc05e812b001e1b144d6814309b60c4c4fd9003110e20744ee8eab0226238c28d800f0d620dd41a1821d12f63c8c05f80bb0ab227ec50180ac843b400c443881d23be0ebc24b92130d3a)) (q (ReplayFast.packedGroup 6 0x1dce1ba8a8e897b40a406981f1207e068406180af06ee12f42bac1d10aba101c24844bd863a409481480d3036e409c03b81bf207a04a481682b703421e2c1b0c4650fc10c76094902d06c20c7481381bb11490d86094902d06120adc0d080c301821dcc8e883070f3608cc11b902b20622eec547828506ea40a4817836101a601e40ed82231082171c2ba904084cf0a145dd41ef83de40d20fac1f504cd07c6094823b205907be0de81c1114a4092094c8491f3e02bc060928d03ca40ac11e903105ce3e7c819823d20620e048148129207e3e7c0699035034203047238e4304b24a34471822d2056006c01881f103de40bc2e385e10bbe1a6482084671346246c9449037129e0f8c25e83d0941f01dc94d412982523e7a0f6c28505c904a699f824103ca40aa011c1ed205e01e40f2902b204a283c16584cd207a07040ea85c70046284c81c8129207603a411e9030942707b40f782cb03820e7428188b8804740ac81284cd207a07540148023018e11b4238903b207225cc094c39b00764f3c03487f702521ca2507c1ed205e0794815802900460ad482080ab12e22296266903c81570ad482082a9206202ac4524a07837a04c2500ca0120624d4c120902a94030aa44fcc8e3205d15ae238903c87330e642b549f78b8e0b148178079057e40c41669041054e3b2c3f0876b0f16194c06280c10e2a40f42ac855d205227be1bb81d08157177c81f80b3015e02c405589ef1f3e017c11f903093df177c120903e914b03a481d8459205203947cf81a500f203a481d80c907da13344a7903d0e824a243f089a3056a40d4452904093c70e0442d405f80be039406349a982ee05b24d2c1a7055a1f824d1c07905664ad24c6c46f11ff15cc2ac40f783da079414d8225005a00a403180f720761d7c81e813110db133481240f783da00b48148269205e0c540ea847908b2036c07b9041056a263207bc1ed03ca0a6c81580f7207e21b41208f9e90db07b40f2829b20761164134902901b621b41a082a30e0e067c47f898f870240ca4c6c07926924b0c9b481a5131304c481248ff83da40bc03c81ef03aa00b481a83310a7e0acc0b6936911fe409a436c1ed03ca22fc14d47df81ba121229fc1a72051002e4bc902d03ca03743ef881110da4abc23383ed090a002c2e3822a80170fb440693cf001640e429f87b32079260e91a807092fb096481544ff88e213fa4bdd02f1cfa409a4bcc23712e73e7c424c14520651ee606c90288f6b06a481447b381ba11643da83e1255e2054242855d116a1eca3dac39516dd1ece81381ab0c4325cc812400b872e40dc00583950c8a40fc15780dd08b21d849a386210ede1dc43d384850f6619442e385d5205a2f5c8158e850ba640ba3d9c51d07360e5c7208e450c662a42322c45907d608e411f902d205648b48149035034e1914741839500160e6c42490390ac625e2322c7b30f6a08fc8159029047240b49169035034e037415782db04d2116495792b500f219123dac239047e40b4815922d20520ddc81a46458c8a40ba3d9c5c907d60abc06e84590f6a1ecc3dc92af0fbe1dbc7418653090a0e541cd853d207225e65b7903c92e740a40d18e81204d17761488b3c8bb317742ec496f868a02540cf4969a6c639cc98249618c7218dc583495b9346323c1a48c3492a730b466a8349191125364a68bdb06ae31324a6c353069a2f124a1c9a306a60d345e3493596322e42496cbd906ae312a1afc6a706bd2486077929a91ff4b0c41b48f59cba2032479c05d07ad202e065880a91db014c09248e180b6049242cc43310b123168e0848090d31a941898f5e846b08d4885912d0466401211ac869047608d47e74869a1e209047ee480f94022cea32fc34d06a62f0a2abc5571e1e031a287c10702d902264fb865f0112143c4fb865f01123f32365c35316f119866068c730692330232fc9f7047e090411a8fda8a1f08e47e5415581e61d3c3a587512542026c3b48731271a0552275c05100e10ce600d803107a90c961f7901c803f17bc4b7801f0bf2284a13fc6b104fd0b8628e86df26a10996290916684a3020c040807f066a0ce438586970a19093e0898be88453466c8f9919483d723b475a41cf80fa020437d86ff054502de19d8c08816b1a7c47940a98d1a1a542f140738a3e21a200fc073145a007c05a80b9015602dc13c80a9002e00a41b881cf1c160b841078088839f02a405b80b50486007c05c80ab04f217bc0e785351c020c940f58961129a286c7a9898883d717ec05c80b50ab2137c4d441cf848608ec00f80b5017202ac05b82790152020c014807f0bde073c0f5850f0a164684294866104523c742e491208453286c29e89f883d702a400f80b5017202ac05b82790476073c1b88083010201fc0f590c5222e4454279896913060d244a141eb8152007c05a80b9015602dc13c823b039e3aa403f81eb099a42620f5cea9015202dc05a83710476007c05c80ab04f224d426690a4839f02dc05a8371010201fc88c9131126a4322054c1cf016a02dc2f7808100fe386440788b8811308ec121824121dd01ce2f7896f00e63bb40398921010201fc2f78089039e382c19b83810cbe1a344738a1481133c74039c4eb00e6022405481eb049e02ac00b80710052005c10780b7045202e4272888112b6288449688ff146e) (q (ReplayFast.packedGroup 6 0xda405f90410586031c0309025021649ec817410b88b207bc8198381206a14fc18489a325f2088a05fc45910923e7c1f681ef06d20ae4119902b20660e048149035034e07b4817879b13464abc9f640b9818a02fc17381e108aa0da41ac88491f3e042c816902901a602e481d81d9208211d423981ab207a40e4957807b1d7e0a164c7903483b321247cf82b9046640ac8198285070240bc29f831d00d20c1a0d5c8491f3e02842398a1b2075042e0f0870b0e0e03de4719353054502fe06282e508aa03144248f9f004204a413480bf0e120b9c1448293205e40ac03c81d9046640b481983812052067c81a80d3034e0acc9a38e5b0e261e9c07b8837035502fe06282e71c8e390c1c390328173031405f80b902521d7c085903c86d30da481685c70baa195c82043698b8e396a1acc8491f3e08ec120902d26a640aa15ec3f110b107b615e81ec86370abc95a43078ad640e2133c0e51305017e23982c300bd06ae0b6902682b711641f28874814306ac0738f9f02b640c481f80a1046e40b2050c0b1014106ae81f815b206211bc09481ab205a08dc30b8f9e83570b342ef89b682b740fc23780e90cb612342ef902d10923e7c1f183fd206e00f4819902901a612f41338233205503b60d48ec2815303a43b940a788aa04a447f4021805e02a4813802108aa119422f903d2072140c7934021863640b4085903d025200840f787b9035640ec81880c50ae61df416182bd0aa6410481785d504463df4183402183ae4094420831b205a0d6481a802105822882010c021063640b4076903306b240d40549027014e04a49b492c30436056c81883811cfa0da48178315269209a4171415b846e056a1acc1d7204a0c6c816830901db0d640eb9025014e03b494d8021821640f405490270042009c094807b207211c4281839d018d0d66085903d0152409c09480c506b201ec81c83718a06156a1acc1d713d6409218dc359142a0afc81887b903ae40941659035036227da183c0a9204e13a42818823207106ae0108027025203240f780c708da40ea085c1d710d902a60549035004e06ac818810b004204a418d837120820524017801924f60c1a193c4e90739056e0a28f9e815306ac81880a9205a075c812830902b506ae1b89041015240b40eb9025035601dc05380ed0042009c09482c3064e0c6c06380e92076116481984cd253640f418489e320690c6e1b8904103ae409423a88a4860f0dcc98e88b882b7042c3dc80a9205a283c01080270252115422c80c72076039c47a410b8f720dc482080a9205a075c81281ab01da04a406282cf059240d4817830906360c1c507815b08ca13a40854371815240b45108371018a02a481681d7204a06ac0768129057a0b04817903506360c242668fb5142640f43ca81ef24e240ec3b1815a86e32864054902d06e228864bc903086e3075c81280a9205a284c8198309206a04a41b84a1ba79e40e250cc1d7204a00840138129019207bc063903b08da2292054c0a9142b00b411540a9805a4a3c054473386ea216a054d035015240fc2ef87329427119c507c1d7204a01dc0d589eb81da029c94d4733a082119c0eb9025035601dc05380ed005e00b4094873320621ee494688e326d2031481792710636056c2748f27207227ac085c55b207902a60eb81490bde02a41668358815332ac05485e30d26042a1b8c38106e11df60eb90250042009c0948a1901d240d4a03830920591cce15f8358860f1df418387a703b60c2441b82d70e6526a62748f268f630e043d8497389d2156a47ac2371f3d0c9e0108027025203240f780c708de40ea0ebc13d2065029e153802d251a0a9c81682b92082197481682b7206a0a9c0948373057241042399039073611d481e8021056240bc1559031056e40d405380ed005e00640138315263a0cb4193902713d61de44c3902b03ae1cb401d8972912b06a49bf4841834a40a23dac1ef269d1e7e22e82bb25691e6e81780790e821f8429fc53f2069099e3a087f50e860f8c55a83fd206a40dc15b839704ce40bc0ed8ff901da1e6c161904108ce17541f0479b84ce40bc55a90350e8e1da43a0879f02522a3c5dd837504d240a49a48837034e0c5481389a90391099e15e82668ee70b0c98a4617846208e48158617207d15d681484bd81a601aa18ec7b508ce0ad403c84bd0aea175418e457580f20ad423381ef0ec21ff43f0874107da23d225ec1ef0ec21ff43f0874107da171c47a436187ca4aca12ac2b504a90c7672d902c83e31dbc23f41ef81b640a2094c1ef207604a481681a10186030422c81f1204a06f40db9035204e40a415b807701b64ad495788491f3e0fb418e836120824e841f0823b072e40fc200903686c307bc81d88491f3e0fb4094902d03e2409481480db08b206dc8138077034206f481a82b7256a4a2495793f0863b04a481681f1204a06f481a82b7034206dc813807703de40ec81480db10923e7c1f68459256a4abc1b085d5063a41021b0c3e1046608ec1cb902b206640fc44a9036863b030c06093a083e307bc81d8459025240b40d0902901b6133481e81c1037640d48138e8d056e0c2450741ef924a07bc2048f9e83df07bc0f8903f025240b40d080c3015e030415b831d204a06dc0df9027207a40a403b80d3097a40c43b983610f1615d21b0c1a106c1) (ReplayFast.packedGroup 6 0x22f46dc4a2394462a3428f8d3a977711cc21542bd81ba0af2287c0811d9d0cae0dc832b0a1d2e6e2a28db097230cec1984b79a30e452c311917e80c7018c0384b4984062d222ead17b0baa44b25b5c46712352816502819496cf06540cf852d17a92d961719150940b28144be4b3b80f20aa495a4b1b81d212423b1c7631bb92c660dd84710f9a00bc7a345f78bee0dea574cf311e912b8e3658c5e956b181c7c24a919afa18cc6914a738c662dea536cc910c6631aa534c1f91f0929366318bf8946f47744704a279db63d22511c51d0a4a2ab2510c3490641286e28d8a4c92cf081c4b34a1998e229b40898b5a942f30ac4a9c631186d25365588ba51ae6383c6e64691929a254a0fac68d0d0a1a4434b81f4942b040c5034a1386ae200a507c6b70d7e3102500cb9b1b5522060d188808f3718dc3cd45cf8346173a4c6c1c1131927e628d924c93ef1adc919427d8c6a09f24d6c517135927c62ff8c94842f1b9c10b49eb80f227c2139c0e304e5278e22e8d56928b00b44a249b7868633120c4c523031100160d68004932f08dc760498f88be288a02fc08300bd24a60658928931311ac72448f988e649ea1cfc179073d00ae01588f8930714ac6f6497d836e48f24bdc0e318ed0c0e36e83028e8b1a843a246658dc219924bcc33f188d259e3188bfa92bf1a8c66b49518dc235724a5c6a122d9224e31888928b6f148c2db494580322b8a47fc63517fd23e600b8c9a91eb145477c48a58a5a4712440c0cd1c5921d6136894a90db015c1d283d285930b246a54153836a054a429c2cb0459212628e83bb16350ff63ad8c2f0f9e0ff427b48418a7a346a41bc7cb061907ae29e81ea9047166430647b9a4364b9419047b58a7a257a3d9c6c1213e39fc09a8f848f63182447441eb838e07aa3d3c10d11f11e6e290923e8f2b1a7482d477d8d4e25123b9c21f225d1d8e6e986431bad1d7e23784908eaf08041018ba48c8b18ec6dd462180f24c0230bd22b1cc917f63508df88bef483418645f3840e169a2f8c4590901169e35187570dde1ddc3e28cdb0b4d16a634590c08ad7100c1e7455b8a3a4a621b7c2cf038215ac1b781c1059e11d41b9c55b02ca0dca2bac1a503950dbe0cd894106dd15ae296853114d1154e042826d119d14fe5b584ef96ca0eec5b344bd8e4226ca24ec34906ae329a21ec46b1e4d0ff6219843d10a50da62308e9686c3030c762435b8336014c0cc419d80b201540ce43598e9a19bc2d2431d89de2204198431b8c6e18cc6e5430781f605ba173c05324ed0b162f685e90c8217bc46f42b3a63234ba158cb9b1b85008601082b10bfa17dc6e242b18be6373212bc20704ae0c12149c84f2426265c2d342898d4646e2142c66f235d09e61a2819884af3dac2d442558a7a362a112cd8f0a7a36a2111c6a3187107be4d58f6083c309ec1ad82fe83b318f42e141d7893e285a0d8c34502c2475c1458194817f0cfc05f41ab849a0c7a094c35326c5042e24b83bb0a4212d205fce0710ce27ec99c40b983821562055c33f0dce1aa457440a78dc21a8424e40a181b20c6a034c343071d018637e8c02807706e40ca402381b629ca010c9670be2344a005c0571771002607082871d65000e004902d03ae4094001800b00424d4c81580ab13f10086004902d10923e7c001800b206203ac157904114020282004d0330016000c1559031056e1ec481a40038006116423280212075000e0048003205a075c00580b110923e7c94680230459000e00481d7204a002c06488491f3e08dc818903301d20e0481d9029034a01843f092b50e824abc01d800700064a6c10f880c80c301e403b897a8077002c0648849269e3e7a004c1d7204a002c06488491f3e40d40d88061206203a481d803b205a0c2411d8233207e0024815403b80c240c481a88491f3e4d4c815803b0016075c81280e9207606c406488e3205e268c94487b480c321247cf823d046e018481581e52059018e058928c80c3002c05888491f3e08dc946902c801300243f0929b0e82000c9a74009801603a481d81d7204a03244248f9f00f20024817812f12a2474481b87471a510086053903c8017008400589792059002e01087b910923e7c03182a7059a0b141659041205e40d403c8069207611741f68645047a40fc81581e5001601842e386530ca21c54311903d20723a2c3d98361206d018642480611f3d01a601088491f3e01a44248f9f017201860108dff00c102e603182cd20820b148178079059640d415380c5004208946fb9037072e171c23387b910923e7c11e902b20663a2c81b83e907c24abc09e92b503624092034c243207d018e01088491f3e08f44be4061847a40aa010d03106d20d6481f80b900420284820848d07fa40dc1cb88491f3e0ff481b803d07c6119c1f087fd0e9215d2010c0b906d204a481d80212072018c8178081082a501c81681ab00c240944248f9f108201a415b828480c70da44248f9f2076008481c80bf00c640b4158810b0c4201a2031c0b90252018c15f8278817f008481c903b017e20c481640bf86d221247cf93cf0fee4b0c0ed82b100d2095c820853f04aa0b047354021a07611640f780b9004204a40419407205a02fc0d5902f05ce095c1609041206a14fc4d192f91f6a0c244c441ab82523c7c20a40bf817204a40419407205a)))) (q (q (ReplayFast.packedGroup 6 0x34742ff8d7315623a7608990b71419166e24b859a98db12cc26d8c6d144639965d78a7316a61acc8d28b86830f05240c34c6d9cca288c63684b31c231a743588e11222247f40fc8887156a18bc68387589c23302c5308bfd186e044c31986df0bf929267088a4b0a422922708c5230a4a2dc2700ce01152e14845454e018a4614946904d6997ee149452d4d5b8bfe093e6b9824f156134762ff8c2a9a0f1b7c61b8d7d1cf22eba58ec5f9186119866388661069a2c72680c2ed179531b64f086b11ad2288c6c94b9b8ce2348c2928a988c4b1b7431249c18a7a2e6a4adc6371a41189636f8e7d0c4a3f145068abc82cf0cf401780191a0e270412d8167018d250e4a1895a97eb496c68e85171ab5296652c8bf484ab151412a4c059962380469a4bf59c222a4a5c0cb070a3a2cb25bacd0116ea2e025f8ccb7069231b2544ca8917ea14846024a898a3a146c5f84a5594aa147c2928bf494b3148c2908a8882a711a40a941ab988a06ac6594a5594aa147452c4e97a59e2aaa749c3bb196d35a62ff8d26896712cc6b44b85868a2e12684ccf324850a86150829c99fb031494646cb8d8a1b2a540c7c525d501ce6848ca106a62a040398cfc9d233a44546851715453a4629285191a5d3a3663e8bfc92b30fac1f790008967256425985ef2666180c2c78a031d1707e48888bec89674ccc3018bed09662bea742c0131b72333c6108b2b04523202741cf2f13363062335c95f03f219ac1d78938849b09343354e7d8dbe30da73cc6b324864a7436f8113157539d6686863515f539ce2908bfc8ce3148c2908a8c896b1eec3e391e0849b19c425a42238c6a088a114c24d0451099635986df1a86270c1324e6d8dc61b7c5754e6b868a1df2732d3311cbf17e46bc88ad156d39565398bae80b3015402c819e9437286c525851f1701392e2fc8e499ba218cc6a44e47996a18ec57b4e458a621c848f44b458c7a267a357cb450d5e35b25a2c51b1689390e2908d2e9c8300bc00e92230c7a16f26b4c6030bf2342a69bcdd90c6635523afce870ebd16f600f85ef11de34642de46499a6e17e43244d379ad214842fc8d369ad317e46b44e3b80c639fa71bc1c716950a868d982a09c5b1b7c13f4d1f8c6610648f346498a36147468f4127892e14f43248911021a049c0a34e238a3a364a393c6370e4d3866294870c842700c400e82129c23149468e4e0f80320272642c6e3190936261a1931697372e6c6c44e018a42359a6fcc03104bd358e6b188a89bef141c38186989bdf0a745ed82a096cf006404b8b669bdb1ab428985391b0d379e02e840e9bc710444c14a1b8a46286a6e5c1c1018d36c631b852522cd36ae3888e7325e501ce67980731941355e36e921c9a4f1b7436f8dca990b1b7c6424ce98a7a0e42365c90917da1b2c44392131a0a2db4621c2ed040e0bfa4f6c8852346221c42f921302ca14b419f8eb50a6a381c7ce8fa30d2e092420889ed1a4e322c6ab8bef821a3d745d7432186ae468c97288030a6a0c840a480ba97a31c840344ae38e420e4a541c5210f291b2e36387390d662fba24ec6cb17a21b2c24e8c428d972b8c1a486cb17dd20be34f8f2489fb20bc27e4a7f950614946754a7d94fa149428f8ce894fb29fc28e8a7c97e72fcc1c64d979b2e36ac21c843320c136ae8b4844520c5365e8329171087e45aa6c5c36d12813606870886e93a3144c4e84d5d8d2617b26abc1b9033131066f885f2813f038404f400f801e3102287c00f0a1d300e0078c02949b003c526400b801e002a054c00f015135460078de69a53003c6f14d19801e37ba2abc00f0aad341e007924a993b003c68c48b7801e22da4bcc00f12f12ee60078bb891ef003c47b4a33801e4c724e0c00f264d23be00788ee882b003c20a4971801e3a42492c00f12e1031e00780c68067003c01944a9801e12a2491c6311a1921560858c9c8a4f2494491417d85ea28841a48f1714660dec079817d02ae026c293466b9dce19ac6c940258a420eec42486690cd62154012479b8f36412a2bfc2070afe0bb4918909a92030f344e084c290cf0cfc480886699e71b7468a41fd99e607f46834d1b801e3e74703825d1805344637091b48bfb125c2fe4d038e420d0c1c9400f801e4c7a66dc6331ecd335e22c891a998b044c83a41d38462384a0e6c47d24c9003e270800e8147074c05181cc995714ac7114ca781e613a40ab4ba78c7a2e9a64dc1991d4e065264ac6e11a21234631a88d0909318dc424494b8352072a1d3c05b074d24fe34c832f127d07d616381f48cf3252c18086730cf238da647c59303ca16fa639d17918bf13348594c539aa2360229fc53f17060ed45bb400582f60012626c9091ebd033e067906501ba417a067c0cf01a24542484c90912b317fc3018d0492132564689426b84d64152031c1e5009e2424031465388ba0abc3294c4b867a0cc24d6cdc71b2e26b46a14c4785ae2cfa620c4a9098530e61ab8c5297ff0e5c61c49099bfe2ffc4844c3988ce4ac25ffcbff1bfd225606d889497ff013c5ff4c03895a300a611c53104f1300e25580329213100c0f2804f042a163c4844bff83ca49ca5fdcabb0c662a325fcc45d09092c6e54780c5163507be0f7801097d328fc47085c297b7015410a4bd99b5e14f46e74bd7816602bc2ac4bc78d46148c08990469787) (q (ReplayFast.packedGroup 6 0x18fc28e8dad1b7a27b463f424f9d06459a114c04919b9003e106800e835711f4930418790de0ebc2be85c28307272c7ee414b8b0e190c2eb40f98a3a1b22055c2f905ee03e2024c0ab09661b7c024814b149229cc99e414b809202ac3598b9b029501260558dd1009202ac35981ab09661b1c44392130dbe3d7408681831c9a459c0c385210a2a2c0c4cd822918d5061e69186eb0a2e266c6b041838d8a1acc363888724263d7408684e10945012605586b300922a14170814b8dbe459c3198a91115a2a32024c0ab0d6612cc36f80491c9a1abc36440498156012435981ab09661b7c0a58b7514e61b220bec81d0d661a7424b8e610f4a0be408b414b868a18f435984b30d8e22443ed8887258e36440fc8c4f0d5e05f2055c4d705c2135c0d580ab144612cc6c886b30d8e221c9098f5d008a22143e382ed11221f6c44787d10f021b7c8b386350c662a3469d812d19ce0df490481c70a6a14ec29b834f0ada34bc06e80bb0296061a055c049035612cc0b3817d0dda1b7c055801318d631f474240ab8d6612cc363888724263d74086816702fa1b1431e818318261c8c05541838dda14cc2538b8f02ca31ac36f8c7d190105f635984b30d8e221c9098f5d021a4d2c36f91670c6634ec635899b1a5e127c8c8861b10dd059e35986c7110e484c44287c706921cea024c1670d6606ac25986c7110e1b7c1a88265009205f45278b831f8226120bec6b30d8e221c36f8631170e261452940498aba12cc362804902fa1bb44a6417d8dbe12cc2ae804905da093a024c6b30d8e221c9098f5d1b22011444887db10be4b1c36f86310b0238ac02488ff03fe12c48b3886f1b62043c28c8183094205f44dd872d069e1e8c402934919f232b4645426584ca2e94132816709661acc3cd426582ee059c259804904c9128e1a28c2318923a0442a435182ce12cc36f83510946286c5fc8a4f17323f0469444a382ce12cc13286b30d8e221c0248d2b16390d460b386b309661b7c1a884a31f822e640d68b82894727841a881670d661b7c8b38cb11ace09fc69a435182ee059c35984b30dbe18c40248b750d910126359858b24ce0124363888710be38ac2c092130dbe3d740ff886f096212842518878861f2784364416789ae12cc0b38ba50966059c365412d86a204b418746cb8d661b7c4e191671b5e14746a141678d6618c436f86c7110e484c9338167109e136c3654bf98dbe18c499e4b57875e32aa0d5c1ab09662fe426b8b5697f32d8c35986c7110e484c53c8a0d197d2c7636f869d22ad25de28181bb24d12156189935a83572d5c42a84d7096625dc27086b30d8e221c64f8b1d17f2306c4cd8bf9258e1b7c13f81aa98371b7c60d8d92963b4b1c26b85310dbe308c1a2807f0292067c58e8521183632dc4cd88071889327e35986c7021a221c9098f5d16c525de26b8cbe90ab327c2598b5709c21acc3638887109e20742578ca112ee215264fc4b316ae1acc27084d71d46327c65d4b1d9d021acc362869d0c7a25bc04b8caf103a125c8ef8b1d215932be2659144963b15f468c87a502c22c72654c8ef03b1328665d8ca116a232ba64fcca911ba327a5abcccf16ae1acc36f8d930a3a32d25c7c4a5171e02ea6c6c6b30dbe1b226c0c6331929167e25486970b3e097410c90d318952c761768b1c94bf12cc39d92eb14bd256e4ad8d708e771acc8f5873b04624d9a3cdc79b170d1b2e5bd88dd0d95357615190e705491e6e3cd8b7a9aa3048c08e8d189a53147c7f44ac5840e080c5624d1b829209e265ccb2916962c02397c72f155d31b62598d8d1b2a00946964bf98c6a2bda5abc63319692c7617a8b56835706ac65b44b18c62466c44286df0d660bb4258916695e3348464a8d5e943f18cc5fe4167a67a14440b3459f8952097450f42e194e60b820b3d111075e167c6c04027804e059a575c6a31be523064608d1a95970d045654add81ba2fe2507c6b1141d21d60658874850b199c1424945805e25120fac32903e9013637b86f5009601340cf49e78dbe279a1acc69f06b12af62748adc916f32e445b48438dba210a181c631060506b628d86c882ab06b40aa47b38c0a1eca0d8c2fd03610a1637482848aa70b4c2a949a581b22692011c1a9004509461288d28904f4c8c41343858dc60e12555ce0b1aa1297e1a48aea91ff0bb447f4a4d94be2af49568aaa91eb1a2c6ae472f89662a2c3cd8a96835706ac57844b18d3a160493384b10e5d1bae65f8c0b1afa2c441148c708cd74b3c74b85251a7119262988c9301f625022fccf491c660e2447a42659b8e35cc1328ba4896717e468e85f9186e1b7c7528c21096617bc58e8bfd0a3a18cc26d8c0b0cd62d4a2fcc5f91d4a31b436f89e11c2231f472f45f99c9612cc2fc858f0dd63a9400f85ef0c923cbc60c801318c618f45268a031c822512725c5f90bde18bc7c281f922223952324cea50966136c357869d1d3d17e625984db1d4a17e436f86b31c9619246c94e438df61bfc14e45158a2a390a752c4e1096537466e88b869ccb36e428e8d4c85c32ebc5ce82e116f538b60e081c29ba32ebc5398e2d16f517e62fc8dd09cbf17fc6a14e118bfe36ba636c5ff1b8d1bae63684b309a61bac5248e648dd731b425984d30dd6397a6adcd2f0c663682375cb9b096638447528d1d05da1bb43758d5a9d4b) (ReplayFast.packedGroup 6 0x1506635852118e10e4645d85410721197e31b86ee86930d2432f892c8c7f351c31d8b348c6b0d341a98bca8c4b1484928452f8a5e2cfa30fc61f06ae0d4c622461f977e0d345e9449d893a0f7c4a1461b8262051a2f0cd85212635f22e6c6e51dd50d266418cd1069230922e4c6b90e3220dc455453b8dba1ef212ac2550a750c964b683248b5718dc6a945a59b920a722cec59d1aea0ed41dc8d448b3b0edc1dc8d248b371b9470c458b8d3e44722b6d3551b31151e1dd8d8284ab095429b8d9e8a7709546db452f8c723732158c2b10a6e280228ac6e518a912e68579161061244a220ec1a3034a105c929841c89630afc00643d5805e0f52251d10d226608cc80843f787ee3f7218dc31b1a19124e297899e88fb17342e4912e87ef0fb489443f58fe240621f8c713251e0e3a1d9d353245a0e2a1d8c2cf25f9000e01c80370005074606981d086fb03a45e4435989ea0f94262426584ca0d641fb83f11ffd0d6680283f322dd0d466d385451bb90b864ac82e084ff09fc734900085c340141f69174844b0b84112434f8c0a23a218dd0971a290be623d8d52844b37042a2822485c314dc112427f87da0f947ff4277818a4b8a132d17520020fd48b541c387260e340e182c11781093e372852d0ef908a628a861e83ff0f340918caa83ef12945c783a50a19073628c8517150d061e31b879481172d2c249919c809301240458c36821f190c618408b8116012473980491816135c087417d98c6082c12e85e103ed059e606852314c5003e0078d3e821f01240458c210dda1b7c746408b8966012436f8a1f1fd101ce318863317ed01260248baf05da12cc03986b31ff60434363888901161a74087816702fa135c700417d89ae05f44cd8c690a4231ba0bec6ed0cf62bc2087ccb30a42135c65e407380922ebc2598d91040201245d782ed09661acc0398ffb021e022c5208113030d043e0248073175e1acc25982290d8e221c44292130f8e297c0458049175e0bb425986b300e608a47fd810d09ae14c419f899b0332393499e86e102fa34b2045c08b009201cc5d786b309661b1c4439213110a1f1c52f92eb15e9022e0248073002619ac0248073175e1acc25986c711120bb47fd810d110e1fac90991eb0026022c44787d1021e073431d827709664bfc1be8a8a839b2ca452088ad038e2c3c26d8cb91ce9043e0248073175e1acc25986c711120bb47fd810d110e1fac90980130116223c3e8933d25d62ca452088ad161e2c0426d810e81171a7457a8ccd14ee22b428f8cbd1966304464a808b198e32ac26d83af169a328a0c3c4d7161d02ae9098c4280e71acc25986c7110e484c0558049175e01cc7008187141a2a4435984b30d8e221c90986252679061e02480ab157501ce26b84b300922ebc35986c7110e484c0e681ff00e628345484073839a012405586b309661b1c4438baf03fe1bb437480730c7a36440fc881d030e2a5a0ffc229009202ac26d8d4d157636e435984b30d8e223c3e881c7169634320e6c0ab009212cc0e68e011a0e4cf20e6c0491a9a08a425980490d661b1c26d80ab111e1f4444291a3149a149499e8db9021f071c5a58cf280e702ac024822913c21acc25986c7110e484c5d78f5d1b22011444287c705da22443ed888f0fa2213c44480731c021cbc0878a0d13a635ac6b881c724120d640ff812d0ad215b41a7853b039a3482039c6b309661b1c4439213175e3d74086888f0fa2213c4448073151634e46a0851f038e0d6444b83af195634b2039c0730a4a3a5a039c6b309661b1c444869d192a221c9098baf1eba043444787d1109e4cf4337824f04ca32ac1d784db0b4a01cc71b8dac84cb1acc25986c7110e484c087933d11121a7464a8f5d1b22011444287c705da22443ed888f0fa2213c6ac8d9513ca04b40e3920919ce0d640ff856d069e14ec0e6c3b10399093e5578aa116ae0d62126c675097102ae11486b309661b1c44392c7015601249098bef18460524510855d11221f6c44291a302ee28746488dd902ca0d4c85e8eb50b5636841bd846901b20abc2a3888282fb1acc25986c7110e4b1c0a48a2100922074444869d09c232540be8521049a4cf41da8cf282fb31bc0b28d5e8157012435984b30d8e221c9098bef049e02ac0be8d390a36099437086e304fe34b20bec0ab049e0124290817d0dd2099631e86b309661b1c443881d175e36440fc8187892e061c8ef417d849e02ac290863d0d4e1acc25986c7110e207402486c5175e3644921824d03f21b6c1d783b50b86171467986930d12163c36883131e1610341198e208157093c35984b30d8e221c40e817700921a7413289bf1a72350428d849723be0ef41d982e10dd216742cd817d01561e92170c6b309661b1c443881d1a723aac0868baf1a72146c6a0924312a21b8c636827f933631a2132c24f0d6612cc3638887103a012417088491d56043413289e104fd0b860858dac84cb32144cd8834849f08a4024824f1afa18f435984b30d8e22443ed8887258e0d1409084db175e36440fc8c4f1a9a12cc6dc8c91234e266c4e88da0849f01241278d6b1a42256c28e8baf0d6612cc363888724263d749a8810d0dc64dac4cd8c6e849f01246a680491cca2784259933d0dc608a40248baf02421acc25986c7110a468c132824f0c6e0c6c9568dac84cb))) (q (ReplayFast.packedGroup 6 0x112a012c453008a114423b857d09360094600871916fd00961dd802511922e846128a8110ad15f65968b07004a2c52229c4d708a511de5d48c2d0e322cd2229c453008a373c5a084771192126c1dd820916fd126e1048b8a88ef1ddc44686c704123f92229c4d708a3011439c8887109e114422988cb11922e1c1dd8b7a88a71ce4443921307f218ec3ca83f90a4219ac9758b8288a31ce4443921308a20f2c517879515921484563445196162bfc290844b91fa1e52216c795145e49f21fccb7725d62fda0efc165114a0c8429a86851faa0d1c0ef43cb8c721bac31b8c43158d0b3e167838e86430d0c2e6424f868a093a159c20121fd09460898bfa83ff14cc6c441f780220e0418541cf81fe2fa208ecbb30021019e29886491b150116033804505e6135c73e8bfd18fa308208ac51d0f29011603382f3008a2a242598e7d1fd1011602280490d4e14c4390811d022a18f44cf89b71bd22ecc347801103b2280c1d88bdf061610b493f843704621caa08ace4d00ce045208ec067008a01241a186a70b3618bc08ac4b318162ff45418c3e813f0f2c1e18978811714cc01984c11709019e0fb809f008a0124045825105da1acc25986c50d8e22143e381150c7a26dc5d98645174e073c190811d09661acc36388852346222429981ff056634bc6aa806718d50c8629981d91aa234fa08ecba7039e18f44db86a7078e0f141e684891466167c08e85b10c261a642ec817d08ee23dc4bc411d839e14cc5018d19023a2e120ffc69d1b72363c6c08d3a83ef022c796804503fe251468c809f0a660944259811503b207dc0b286b30d8e2214299873b056635541908c6a85671acc3638887258e14742d241158d661b1c4448719002639b4726869d16563d04581409f89ae022e0228049013e18f4353825107f22ecc4db84b30d661b1c44287c70c8a39141ba81771e5e12cc35986c7110e18f413482ed0d3a0acc25986b30d8e221c40e808b02290ace1d781d90afa163c3d284b30d661b1c4468799056612646c286ed1a450ace6d48da10296367208ac6691a5d022e25986b30d8e221c40e844b0dd2114444787d1111a1e643f586ed09761db408a8d8f1b42052c6ce8ab519ee0acc2ad808b0936114a376c4b30d661b1c44687991afa35b46b0814b1bda35e455a8b088dd32a443b68d5a8c8b1a3c00881d914060d1c5ef936706164bd493f8436889736a43b68d8487f30944022809f0a5a112c02486c507f21abc25986b30d8e221c96385a598321acc7cb9243021a09e40a48a6d100e34da226c6331bb10fe6296863d136e0d1412781cf02ca0fe47c19379074e300c45b444b808a14b4372863d0d4e267c024409f84a212cc38c809f1cda39341288b0316221484921409f8d4e011402480130dce391422585310686094435984b30d8e1c64443881d26962ce45818b11013e2c7a225c0130a620d0c0b289dd06b60ba44108d0284a32dec359825109ae2ebc5398baf0dbe388c5ce43f98a5a25147878165108e07641e583c311de23045558a3304ba07041b288b884a312cc5d78a730dbe1acc5bd8b870a421b2204fd37b0f4e3d22033c35719bd011602284b31736019c6058b5314c2044c35886c7110e484c40e878080cf01145cd84b300ce35f45488d8c80cf1acc25980670d8e221c9098bfb141a3952033c067008a2e6c3744067808a2e6c73c404589b601145fe8045013e012426b879b00ce094451192430dbe3532128c4b30d9a221c376888523464b1c31e83410d8a3e0c1e685a5010209241e28d55063e31ac519825d0db2075c1a382511a5d019e02284d71a750116259809f0c7a01243628f83075e135c1ba804514aa3084179872f0d9a223c3e8888d0f22221c3f58269011611ec2ad844b07f2114c29a81a90822019c4c18863182e1b8469442f3943e30da022c4b30d8a027c31e8f83075e1e6c024826909ae0dd402282f30a3a342428e86cd111e1f444468791110e1fac045847b0ab60fe422981a900ce191443142f389ae1e6c25986cd110e2ab45758db8808b12cc366888f0fa2221c3f59213013e18f402483410d8a3e0c1e685a511c60ebc26b84890f3609a41ba86ed0c663d748f58db9089a0bcc68680450d9a223c3e8888d0f22022c23d855b07f206a4119887120b111361d78341054a021463b8bd71a1a11ec2ad844d1bc608923cdc4d724fa3954374c4b30dd1191635986c7111e1f4444392131eba1cbc0c08b4a813f1e8c57084b309ae393439786b30d8e221c90987a30c8a1e6c04f84890f7a288c5818a4324863d7423d808b0302398a3d1c4b30c8a1c6426b8beb0f45191626b86448f471b3490a87a28f37135c24484b30d9a221c44792130fa219143cd87a30f7a288c57d8b031fd211ec79f8fe912be3d5c11e81451c611ef626b8b2a8f4708049758a5512bd1e6e26b879b17d64bac57d8b030ab614f45a0479b97d64bac59546458d3a12cc36688870c8a49f4374cfc51fd119163748b9d14a62b4c3228b7a8f033d7418090b918151cee6108c8106423702385c70b05491cbe6798a7d1fd11c661008d908e271004273459b8e42166a375c6370c722b6236dc0e305351b2e6238ce08cf708c4186466f8c6e348a2cec6bf0d7630ca0fec59d03f9151e2a38d528cd31db4691463f92c218fa2c5c6690b1519ae603852117ed) (q (ReplayFast.packedGroup 6 0x34347508c8b08761bba093cb6d0fda34545f6812718ba0d5c2e8836b1e96329417a84e3076633fc685853d0c0a19ac68b86fb14d1174668a8bed024e31741ab82f50fda1c7c5b6866b0d46342c1d9cd150d7213742718cf119fe125c29e87f10ba2210a093cbed0fda34541d982d3100632941a987730d82181433584dd09c61bec6788cff1f0a38ec093477385a6200c6528b6d1a16200468a853d0ee5200668a835305da2002401cb6d05da1fb468a871f06760e2c571866b068e33fc685853d1003087c3f843b397da2db43f688030e3e19ac1d9831b10010ece5f68b6d07662bec3f688030e3e19ac6858201043e43fc72d90f090032fb468a81f923d61eec8d189f70ee7138c67f43b38fda2fb4401871f0cd60cec3b983b30636195c400466b8d8219aa400cbed0fda427c400912e8ee718f45f687ed11d6342c18d865722aa396c3b9480396da345435c8ca506a622647a1837903f21f949098b470c7a23ac18d4801843e342a3f8c6b9061a2bf440147ed8fda342c68a8bed16da0bb41888ca515b60d4c39e88b106363ada3f6ccf30c0a1fb47c289390c5e0ebc26e84e319e232349ab47ed8b1e181436085e904b20b3484f47eb83f200923e8ce772355000e1f680028cd319a466947bd841a082c0194003800601aa08ac35702291ed603d845f25691e9e22287a387ca1d3c3f992af072e056c1e085c710451e6e3b785f08f232b145ae820115e5077e0ef88d68f031814501473b99a62ac40e38dae84c7004c131472f885a0122395c2b1085a15b22b8c4b30d5a1b221dec5170779112634f863b109e1ea43ac88c908920a0a14cc6a3208d015602a8ea710d60a642b8445788ae10cc41645f187ca17c2393c03d00d6326406990dc8adb27042b647198e323fd412091008e3308fc1218fd08dfb03149e3449d8dce0dac24e83fe87ab00641ea46ed8bf618046e246eb8dfa3b8a374c4750bd919d6232912a8cd7181430e466985ae2cc21fac3f5230119269bc8644879b18f410683cd1f050fd61f683f48c8b18f42c9820b0b8518fe3498de1095117e62c389e6864b0c945b945a5956616945d445ad8d421a8c5c345a5822635da2cfc2e312121854882458b8d3e1c9a2c1c8b10db115fe29e86b71cce212a2bec2d715a5080e101929087931bec38483928247048c1e489a68ad336fc28e8d5287730ee45b8455b8dba30ea293cd6313ed021e23d808685f336fc17c8d128a3342445d7425d84ba276a27ec533024225ba0b0c16123ad10b6259842c893749541c640d581ba0354800442d804a07e4216802503f23e3c7f291af0b022eba23bc03120fd114e0dd85268887084401241cd839a363c28f8aa2885b36441e581f912a61fb2202c2ef1a010f2e0128048839b144c0e643bd8dbe347a1c8c6e1153d0c3e35b87b48527146427e4253a65a24fa0a9c2bb02a5077e2028e3a835b0d145b341ab8dca37da0c3c6a30afd045635b88408223067c07d8bd4804b12cc0888025079628bc31b8d54822300940228dce804b00941e581110ab6061c08a849a830f0f2c012811103be27c46404111808a350c0c3811103be1ce444787d1008a10b20c3c1df008a36ba088c02503be1ab436e83cb0222156c0c38453035a16920c3cdf1030d04460ef8045180a36bc6a186ad1ae61e545ec8d87088620a2012c1df061e1ce4443884f079600941a0804513c204440d584770d5a200439c8887109e1ab46dc851d040e094c2d682930cea0ebc08689a71956089434b884d1b4106ae39c8887269604844cd89c113590446022830f03be0f2c0d589e1062a1ce444787d1110e4d2c40e884f0d5a0e4410382531f0e16b414985830b0a34e469089bf077a0434088899b0e5a167c3bc85f88723278435688010e72221c36e857d1af906ae0228d43008a30141ba81770e72223c3e886ad1b5e28245ec8fd511be15a46c383910576069c0d541df89ae1ce4443884f0dba0f2c0ef863f0c8a15f42c5464593e2081c7c38c6e8c7f01144f08d430f2a14846b94477840e3e1c6a641df88ee0114012830f13c21ab436e81df17ea1b220efcef50a621c840ef899b02ca277408f8acb052a23045e8854d11ed16964f88c648afb14842be459fa48e34b22adc637093510b626d8bd90ab63412187c30f0e72221c90983cb0b3e10b462189528b3f1ab436e804525061b2402289e08b1727c41038f8718d115f631b926a893727c4635430f861e11de1e5804513c228ba187c045061e135c52c430f8d5a1b74187445393e23182228cc7b13b90f2e1e58bb6889727ec2ac43cb808a1b1473883cb008a112c5d78fc108a22dec39c8887109e237426d8b6c88a32dd43ca444b87961ce4443884f16f6112c5d788dd09a62db2225c739110e213c5d78957170d0fe630a8f5e879701145d2414d850a162c3644025808a009407c86c51ce208048888d1c81f317fc5984025808a114c1fc80250c7e2d2407c8209176d03e61428b810b4e2b5a012c04508a600941fc844b11962dec35683f90e72221c90983cb109e232c36e814d01f2136c5b4444b808a114c1fc8739110e484c1e586dd08963104563444b808a114c1fc8739110e484c1e586ad0dba03e462987ed15990fe623b8739110e484c22583f915fd112e39c888724261ab436e844b0c7603e46298b9923d63072225cb250a3a) (ReplayFast.packedGroup 6 0xdbc8918377062d024604884ff1fb9089e88d90db2246089c5384307834e069489181e9942a428a07dc18101f503ae2e790c68123436c1b490a3034a019401182132252032422c80eb01c2015c88d81e925122cec88981f3012201ec03b9127218e041c00540918046019486d80eb01c2446c1b490a3034a084c89484590192015c0f492891676444c04881f5224507a60328023123e0c1c0f48e888123019486d80eb01c2446c109912908b20da485181a506ee26943c5809103a10da601180af06bb040c098432789d20d72136c0230d2a1a3434b80b11e1209a4136832686bb234c893432784a6444a183cfdd059224a482b80e1101d03ee07d908482b30c1c86340238046084c89480c906d2415c86d8159224a111402185f110263d94968832706b905660ac84ff88060b241d9415980460da486d80eba0ae3f7401b82132252116416480c90ea203ac3a787790f1e201440a82d312521d0420f912502b211fc44084390903431c49d912682b301d4109912908b20324783855d0aca4754274835d0872111c8938503218e05ec0d181c902b21f841a58bdc86bb03240578ebd011e263c1ae441f88b21114240436980460c7606f828d224a038440782c908020eca146c0df1fba0b24064803d051a01ac3a0874925121dbc109912921b6038488d8459059203247848f0d10b21214893855d116a431c03b81a3134a028459d9123225e13fc889428d81be0ebc10982c90127103c1d940918aba2f5a011c213225244ac011856321b5008e895828d20ae436c03a821322520b2444a831d042644a422d87ed1fba039488d82ad0552448c889873310263d949688023224e0e6c21c8369083e133486384e921460cb44be4023842644a406480b10fbe024487881e71a962644134832d0046024a3efc4450fbd1fb618e82132252116c16480c90ea2205423f8439088a449c3efd125074a2eea3a8c2c90ea10c76897831d223603947ee90db0592084c894882b102a1d469448928863b01d4109912905920abc44a90da851b44ac146912b224e01ec86d80e12236084c89482c9063a444c1cac2a911290c7607080df0162247c1458d4a851b038488d82132252116c16487df21b6037c7ee821322520b240648815255e0004070911b01be3f74109912901660abc154912f222610ac7908031072a0a344c8880d0b8e0c72011c17b218d000640a88112512008c000806a8e670b2410987df22510d7684280fb224d0b261f18213225203241fb80e501be11641f283eb2236415c86d9125225a01d41ae92d1059244bc15787328593039488d82132252116486d80df20ae01d41ae874b134a448c16489ab22551cce9b481a50bb304ec85142c9a1b606a416444ff83ea13fc2ec89fe89ab084c89480b30872440c893435d80a2135421c9127074a0d741e884c12109135675e848382824212164c05101be415c03a90db01ca446c109912908b203241649127074a050409d9085214606041ae874b0ea226943b484cd22460724399912a86bb0f4c45985b921e10b26109912908b2037c82b8213225210e403a90db01ca446c06482c921e202443a58755134a1dbc89189ab2256158c24142c98b72185426e889a8427032407480e301ce446c82b8fdd006e084c11e806b21e20f8c4cb837f0b72135430a40fb82ee05ec86380fb06b9084e86d8213225e2004074911b01c6415c0738fdd05921fb484242c98e864b440c088b318ae21d487882690592444a400c1a9034e44ac4c691228fdb1d1c3b48213225e436c071905701d2446c06487ed08be19d48938573131a22d489190c706ee29ea3f6c74100ea2694891898d08cf44ac26681372145084e109912b0ae62f5a109d0db0352038c82b80e708d203a488d821313b24a241bf89291fb9084e23380e922360abc0738fdd01c6415c03a90db01920fec3f6936925a2247c02e89970b720f4c109826918ae421426085d08fdb436c0d181a5218e1eae74090a284fb09f479587aa8f83195c8bd4777a0e22ed220ec41d084519e635086788eeb1f14621424d8f5a09323b9c6dd2481135624484d5079d1a3e06988828ba316e41e744c596fa080458244638c2a3132218c07914890dbe451836e883730f42168c2a882f13a42a843ff815211d42bd43b1a0121b2210bc21100223bea0edc059041d00460088981040e2b520b8d3af071d00464c08b32800b007428a830b0766007428a86e50dce00bc0188171076226449d98e8707fe004421a87cd0eea2ee420b82c306b210dc499841b000a108a0b8c5d10766007428a868f0d0e00bc01881db02e22ee42f68359098a0f9c3b941db803a14542e884310ac20ae41d986e7006210dc3bb801109da2ec42318435042e108c96e81db0c46488c20e82690c411dde218868f0d0e00740178031177217b41ac82390ee721441d145d18dca00c4947928d0022031496f45158dce01c4059922f0a29162e0e0897087670ecc5b6443b8dde48e436443b3824e344c74583ca824f34542718cff0766049c6828cf30db222a42c58cea8723127c2a2839087670ecc5f681271a0a2db462187c50d3e33cc4918a7f0ddd0ece68a8bed06a632941a381271a0a2db462191ed06ae317434f8ceb0c6e0ecc7028165192a33da1d9c1271a0a18dc5f68b6d18861f043ce87770f8a081c34f8cf30492))))) (q (q (q (ReplayFast.packedGroup 6 0x15742b981cb035244aa07ec0d300a6421401c846b0046222c035404b80a6421486380f102f2068c0258fdd0072034c07e878f0f1a4a24938806b02ae041c1bf40fd80963f740698053210a431c0d1817908d611e420880230396157424583e3182a173a025d0c708d6014c011840903ba122c895857701fa415c0258c9b24ed041e274842881fb014c842803f00ea11942ae80f1035e05fc86d80cd11022f94441878d04d20a9c9388157071213a418a824b087a37e488940fb899a1762065c053210a06fc0dd90a321b6431c0bc857480b73264537845680ab3a04863405382823f74065810722520fdc22c8055224a130402a912501ae014c02d855d004631dc6779057074a24a48938749087207c2065c4e100b50156029805b0aba03ec64c8a6f1059014e02991250196415c86d818b218e068c02d81770aba05047ee803d01a6072c3c7928906fe01aa029c0cb20ae436c0c590c703460644029817700b603f402a92211fb901562ae8f091e1a034c0e5876900aa43c411e911b154a088202acb3d1e123c342ee828b00aa446c889867513d503f6065905721b6062c86381a302ee016c2ae912901b6072c3c9876f08b205041fb84848197016c0bb855d01fa44940a08fdd21b6049c89483f70123032c49480910e8e44ac3b4894a824f049c863818d028203f4892805b1e123c3426083fb04420f3c2da85bb0469049e86d81411fba016c2ae88810f1e4a2449483f7020f016c2b9846681fb03f406690da81fb016c09b90a302820ebc0bb855d1fba436c2ba878f25120dfc49440f39252032c532405b826e428c266805b2255037e236803d003e008c06981a5126e4e5c48d874108fa026c3f0898d054e448c063834b03763a54863405b80b611b4011848e8123036c49487430e8e4b443b48e9b11021202037c4cd2145000641581a901b6205440b800125121da4494894f03a2415c16a90f10e36446a02dd0db026e428c0d281411fba44a406d809107c601bc3578f0708b21334264912b01e6016c200912d003e03f48638077000e1d3c3bc92b50142446c06f9057006e05ec047844712923a6c68840a180460284156912f124a448a06fc14121b604dc85181a52252036c04884cd225603cc02d840101fa431c03b845907c6001c95a82a701bd001e8968fdd255e4a24494806b20ae001c4078235101a11f4161923a81fb44b47ee809107c622d40dd912701fa4a244949057101e08d40c5871a81fb007c22c8023102a1ed415380c708ea44bc42e8431055e10e4889911b1d76415a079c1372146436c89481411fba116406d809107c6008c7838f0b224a103c01e8c99072e246c2f787410e861d2494492930ede107c82b80f3218e062c17340f38992133c0d280db00ee03cc398872905ee16243d28c790f921e7c18640fb80461114173905681bf48ec11a40bb85da12d47ae4091828201bc273848907ee049a037c4c1224a01bc89484af00460f941cb812102820b9c7ee9057007a326422283bf0e8501be01184db2386119a021c0d1118a023a011c06f20ae037c070911b008644ac86d821322520b24048911300460a2c48f409180f20e52011c06f20ae038488d80432256436c0d482132252158c22d80230d2a1a3434b80c901623c240f9825f04a60ca4863912300ee0ddc497406f808644ac86d81a9042644a42b1845b0592032405d847f102e1da40e58091210a436c03780af02ee05ec0ac40bb842644a422284d5224902461099129008644ac86d856308b60b24064803f030203ec89284d51aca023a037c4e9012201bc86380bb20ae05ec86d40bb8086008c274806f0176431c048817721b605e484280fd11d901be0488177042644a4021912b08b6008c0578107065605b4891832f036a444c037905701be03847ee911b21b627ac2b183770ed20742037c023012205dc1959123020e02bc0b6832f2226010c89581b5042644a422d80c900de446c0728fdd0ea2268a037c023012205dc1959123008644ac0da82132252032486d856300de27ba048d0db004602448918a152146010c6bf40fb888a359444e4091808644ac0d482132252158c06481cb00df010c89581a9042644a42b1845b0f1620f42a587151d0e44ba021c0230592084c89480c921b60c1c048912500de3f74393803d0e821d0c3a3809b25a21da402190c701f6227451481cb20ae157407091d5223613a41bb8157224603cc0f440fb81f60c7482b404381224494164821300de3f7439387410fba010c0119129015e041c0b78ec9064d03ee04891250592084c0378fdd0e4e1d043ee804321b6008c89480af02f603ec8639127020e05bc27488d280df436c06f905700de0604241406f81224494109912901be415c021802321b60c1c44e874b013601bc50a832b073a428c65390c680df039402182c900de089a021c091224a436c1648213225205dc13690c7051a039406f911b20ae010c222889d0eaa1dbc4f1912f06de448c156845910750a3613690c702ee0244892802321b60c1c1648213225203247ee8727007a299c3a087471452415c04d876901c2072c88d855d06ee475489184e9142a055c07990a284db05dc0489125042644a41368fdd14ce0a3482b426d82ee024489290db0592084c89480c901ca037c88d9057088a227413687530eaa1cd43b789e3225e) (ReplayFast.packedGroup 6 0x2c416185e48003436c011800703520024894800301b6158c82b8001224a31dc0bb81cb0f1e01bc004803902760fda01cd289001244a406d8053210a012c5908fdc800300048938007001244a42b1805b00a9002600381a90002449c029908500124494023803900860f8c2048fdd01a601ac94487b48087002400380570072014c8428009224a011c00381a90002449c02187b5251201ac02a405781f60dfa01cc03900ab3f74025c0fb000d00e60528009224a0004893800708c201541f1891b099a428c2038039009644b488d801f015211f202ac06500120dfc1d9404b8002449c0db870f011d00e601182ad05520abc8919113225e02041d04009800e01bc9108055218e00240009127007248847ee83e30096001c23081a900f61a3c2ae8488801304040db807f00a6008c15380c708de44bc15782bb056a446c8919113151e0cb475c83430012281202acfdd01a6014c842804b0002449c0038461035201ec279839f0ef6026c09c878b054e07241ba82d5151e446a01cc04b00aa431c03f8057036e00e409d8fdc80730004893800708c206a40299085004600e4069806b0e821d1c3fa87dd01da1da415381cb018e11bc897839b045e14dc323842480af01bc0034055800e00048938053210a13cc2e780fb1fb9012e029908502ee06044bd9056801710fc4504007a256001c00580550006012c1fb4055a256001c011812a8097272c82b400ba256001c011812b00a64214895804b1fba00e4069806b0e82026c949928900160004893845f00f6000c82b805700aa428c07781a5025e1f8404881bb0382431c891835507110156895800b0006415c02b8053210a012c7ee803901a601ac3a09289037e02440d18054812301f4000912708be01ec01187e1054e0284063911b08ea44bc2188ebb2225012e0058007004613aa001c053210a06040014043819a034c0c190568017008c005846d000e010c248400b8002449c00391250086002c409912901b62162021d1250002449c22f8053210a15742b9912901b610cc02d847f1fba204c40b92d10ed23af482b829f02ee04ec2ba90a28017000489380230016470c894400b9eca105c4694007800e1384005400787c60004893839b08be01ec029908500460fec201840122523f7489680db007201ac00f80070e821de43fa929307c211f44929123034e26944d191130a1e06ec0df90c7214603c40bc8389126e1f8c097400b87c60004893845f00f6014c8428023224a002c2368409080e3f7489680d312364e5c00f847d0e8220043f082a7018e06ec0df90c7214605e406f400ba24a0004893912901b610cc005840d1fba32643cd8748801744940009127225210cc06d83e3225a002c86381bb0be2205440992af1eca056c469847d09d24c42005c01f0002449c894843301b6014c84280470736117c03d80231e0e3c2c07881790006415c02182bd10ba002c88d912f21e20b0c492839922461fbc5738725222607541438260808705e40d180f10866036c023839b00f620544098817255e1d9c3f9872d24e21da40ad811707820bc42c28157093e1aec2d081cb0aca46c2005c001224e10cc01182bd10ba446c89782c31cdd0006000905721b6014c84281810096000a000d0db0016449407e912901b6010c23880008087024402980431fba0a7c4e680990ade25dc13c409980863f744e6829f0122014c45a82790a5a4b7a021c0fd225211640059125072e010c048853521b6036c0299085008e10447838f0b1932246c3a0809b0d7602642ae8565116a431c03b80f1034605e43b2815707121c9495b849f05de16248f8409981fa44a4005912519321d1c3b484590122436c06d808300a6421401180cb018e0a9c04c8371218d026603b81a302f21a3a048d0db01fa44a406d800b224a000689581a90ac602440e58177053e3f741f980008123002c892878f251232647ee80fb2255010e00583e52249002e02990850016415c07e80030302436a005c3a500ae010c00584db07ad002e021840100ae008c93b8ed918c6002c04c89f50a5a024204cc057004649dc2388a3b25990246021840100463b64631800b00ae49dc4fa81630121010e02b802324ee3b641d28f0d07a221b45d38043225211ac2bc848a8087008c02b9277074a0f442578053210a02647ee803902ee0fb406b806b0e86492402181188133015c011840300e102460298278811f014c84281b701d6436a001c053210a000c021c0ef214603c402a4003a252014c842803f011e3f74001912708720fdc0794003811e3f7489480d100a6421401f808507ee000c3a087430136492408c90db2252014c842803f01e6111c02183af017a0244895855d116a30bc1cf90c6811f010c1d7912901a2014c8428f0b00a2100c86d813b2146116404c9127074a023c01f9053139d023e041912901a215742b1912b08e222d4863808f020f11ec1d9408f80a6421401f8023011e20ec0aa82a71b96448a04cc459034a034401f807508720e6c04788a101321d3c3a585650ece1cb43ee811705e2108426484cf0b1a1d12021d129224a014c842803f08b211141f2804281fb012c86d40bd80a642140c085630121012e235802300963f74204848c8097012c029908501a603f43a38769020e05dc0c09057017a140c89584cd0f55041e2358023091e)) (q (ReplayFast.packedGroup 6 0xd446e684f923ee41da05bc4d702b20d0c2988d8300f604340cc814909c20ecc05b89130fa6207c5a88d52816f30f41ab8ddc810b021423c862f1aa614843cb407b9b0634c41a180b7192e4d045138c3d0f76369c972807b1a66377205bcd831a620d0c0438da7016e30f2043c16500f714c40cd850b09c224ca03cc34101e5019e29887211282114c03340778d42229a03ac07500ee0dd4024407780ea400c4c5807700ea10b45044077910e484c493895500ea045c8f54075810e262c03a807b11f501d603a8201124d01d616b817300ee01d403c827b0f5e1e1c6618129031203ec4a384d7127904a616b807500f209ec0cb87e9120604a449840fb85da01d403c82d70402078203dc07b02da27f203dc173010e03ec03b807b00ea094c4f98993038e127c149425380ee01ec1298cc30efe47d427d89e901f703ec51842578d3e197a0b9c17311b503ee50e80fb010e095c12e807700f2241470e890684bb095c07d8f7112e9095e07d807b00f21f543ce8e2b0c5a28444938975141228ac03b80790c7a23ac0fc8d9a81f7094c50e833d04ae2714515825d02e603ec03d807911b627f4292852920861df4504425d8e3a27f212bc17304ba1b7412b88db00f601e466187850f121e7412f4253810e262a0b9ca2b010e138c12981730025097e31586630ddd094e03b807904a628c44c589750d6e0c8a129c9fd0a7a28c20b9c17309ba1abc12f89c482e705cc1a2852d238e14b40b9834500ee01d403c898b04a6412463a904f14620d344ba425587ca0eca0b9c17300ee01ec4fe898b146227a427d85390f9e22bc75a895482e709544fe898b138a28c427283b308f605cc1a9895482e714b41308095012e01dc03d807921ae434486a82c702e6230423881c10aad09864c4836115dd094e12989fc84bf01dc03d8079143a27a4319866484ab01dc03d807913fa271428e825304aa27cc512844d0cc9095628e898b00ee27a4140895484a701dc03c8165131628c44ba8e1d069a1f642c141738a3a01dc03d807500f2262c5188a1d12ea18cc70e844f0f421f5a043c08702db138c51540fb82e63792043c9fd02da28ac07d84dd139213944cc89f3010e26d207dc4dd0d5e33ec27283110e3e0954188871f09ca137412988390fb23dc412f833b0d5e01dc07d89df1cce2c9a07dc49f06221c7c27284dd04a620e43ec8f7104be0cec419881f0d5e01dc03d9083075e098450883df135e2d8407d4261a09a0ecc4fc8b51137909561298833103e242c48a849f13f20f7c12a891c84bf094c419881f12ca258c24c89f907be25ac12ac66b1421094e03d919082db01dc03a8a2b0d4a1c7c0b68b9d09ca13744ce86af1ada33ec19088d5137206248fc8b5082db095438f86a504be094c0b6832104c2239446384e5010e230a130c52d0a56233212fc33b0e3e147c67d89d704be1a8c13089df13620c442bf863313a5098603b8075022606243c1881f1d55097e4988915121e1394043890a84bb147c28e88c684ab095403b807913fa236c4ba8a1d0a3e249c59182578c66271212ac71f0d4a0d0c2e689fd04a733ec28e89c4849b154412a9178849736d410f8c20806700cc5198ac2848f46148c683f32045089e12e801284431e9c5e7421383ca2f6a104c8f70665080e1008207166107ce10385f50c2d07c6103820115fd016e02d8baa83d318dc61541df8ba63ec44298c4a83b70a94228829a83a306dc01e41cb87be0eca0e4cc351af62ae424b8523243d06fe55c81131af503c60788aa8836f214c72d838a836b2d3c0898a5a835f0b841d941a7823201520d1c30502b100260048fbd04623eea0c8cfa9200106361768d1706a63d4c11887f083170d14383925e830b22f46d9418382260606103830504ae09343e1417f8d460a241c286ef05a607e43ec889f053905f62988e6a816f2ba47ae4091816e02420bdc1df1569021e1da8086829b145c0a641798d52124a09cc2fb027105be2c7878082db1b9c8ed41638d6216720acc0551769055e33f81730de61bdc37a86f11746076c1488be303721b9462d4155827e3c4a0a6c63315f104b635f812c8273165c0be400f8c8a003a097c3b5076504ae302893881f70c4407d4127a4f20f4a08cc69d0875045e0fc80448213161c66d41018c663cea07ec3c311ad03ee38f838c81f34af465540f38c7a0a8a078c1131ad903b671c80eb87d23de206fc27f07650346471922d0539032e321814b107e42f205ec5910b8502a631d874c814b11f42ea40a196922cd41008ba881370044774409990fe314c0e38790812323dc5c8408f8d6e14f424b86dd0d42457c2fe855b0eb614ec42581a701b61edc22e82bb12421342037c1c106e501ae282810880b7087c5a940578d4e2d1202acbaf0dbe3954259804b170e2dec2908fe880a70cec12d83650669012e5db86dd16f6135c5ce851d1caa15c2021c42d174900f610f80008073010c01c803d16622e941008d91185500f60218039040600f45698d9115c100f601c804304060a14108863900962d8c2be814d0b3e0f8c7f08639110e2234448884f0f52112432a87db11920a0c1239329007a0614079404b80720824021c039042203e473883130bfe0b8c33482b280730b8c365821100220c4c87f40239ade400a004cfb9217e08dc86140078e121bec5f983c88007) (q (ReplayFast.packedGroup 6 0x1a940328611004238e40a28f5e80cb00a491b405f80060ecc35386a919960f3c032805f01d501d6076805f87ce0fbc71440298006332a011c0030d4e1a94484401787661a9c3548f8d07ca0f3c7bc40038006005c040802900fa319c77640038006017c10c80230bde01d404382d30d4e1a94354869b02b2106c6c18dd7040e1afc17684970dbe160412286550e6d021e35286a71b9a01d602f9353004a008a02fc05f00061a9c0c2405f80461a0433e8075010e17b427087050df20e3405c86810cfa1a1434181c11eb6017c0d5829e810f01d401186a7010e0b7c221809a810f021c03a80a109c21c1401186f9071a000c2e380d314d6115435286a90e263b1c70f8f511eaa036c48d40d38e0a1be41c686810cfa17b405c8e8f099a3d6a043c407000501d62708003010e068406180af00460e042e380d301ca123c1f187050df2495c09e80751da638bc78a8f691cf603a474c407580ea382476680d781ae335a074c30901e901d606d845901d201d4788891b1c2503a6712891b1ec501d622c80db056e01d412687410ffa056c1f08e5d1c51039635286a90e25034e2068002810f000c2068023000617bc35380e50d6210b43638887103a034c64e808681a710b435486810cfa17b42e386a70d0a1a0c22a847308ea06ac14f82c51dae38d46d48d7701a6246c3b640e58d4e1a946e686810cfa17b432086a90d5e1a946df8ddd1b06151c29340a180061a9c340867d057e0b0c2f681848047008c15f86a50d4e1c14380803902ea03da011c0230d4a000c353860d0dfa1a0433e865d0bd9008e161867d0d02000c35386a5202d000e1f180230006039407480e109c2103c0b686a70d0219f438286a50e0221a405080f7045f17a44ae416d875e1aa435780e101d2039405980af0d4e1a9416f82930a5e004410b8e0d1c9e37ac7798d8312ba24a422c85c70e821fd41f084a11dcd000e0b680230006085c16e822f054e197491b422f8046085c16e87030d4a1a0c117822d246e11cc23a84e10a0e0ac47ca422f80461a0433e85e90519000e01183e30e061a9c340867d0d4a1a0c4ae85c70bd248dc001846f08e611d4270850705623e047c4822f0fee1d741518ef700c6379c1af42a384820e6471a84031ee9000e35286a712ba48dc0b6802300060b7432e416d8552008e27086a70e5e36bc01183af05660a8c35486b123fa221c40e86af02da3982151c40f028a12cc7af416d821a1aa435886a70e5e47f444887db110e4b1c90986af0e061c14380868308f2361c29a82a30a7a14245d485a5185a067c0b292eb1a9e322459a8c4f004a05b2011c6b123fa221c40e82ad05661aa4357802285671aa4353872f1aee33a432092370bc10ab635486af23be35b20e0c7030e0a1be4341838d038206e47ad8509053d0a9e35386a5054d000e35386810cfa1a949d781e305ca085c001895c85531bf494286a70d0219f435280c700060a9e4ae828c85471a9c35282b10e5e15b214fc6a70d4a1caa149c6a71e323274108409b8d4e1a94108809a81434a1435283130d4e0844774879112fe18a405083531e99085e35386a5042d0a3635286570ec63e6a144cdc70c86373a142c35305da125c18087c324261eb43f284b706f6148c096c3530f921f9445491e1025a0de475a90bd057203642a4825c8393072437741d18b8e0742064c6e70192004a0c3c207030d05f64868b9c822f045c6c8411d8e42093c0be8bd110e60472141c14500d90a0672a871114d909ae2dc891e817f233c05f826b20bd09ee2d981ce84eb0a440124111868604444a0426f85860b3a136c06d05c1049e26d8127195507a67e0911103d22fda043c08700a9099625985ea84c314f40c641bf837e2eb20e4c35305da1f6c3e2873d06f247ac11891e08117269c253808a837f06fc0e440bd878a02f212fc1190cce19cc96d41cf8d4e073a0c3c18d0e2e131c0c3407580ea24aa047c075011d097603a888284a701d45ff415380ea054a126c075134107b603a926483c301d439241dd80ea1d820cbc07526d102e623a80b8831308045de41858c1a139430741739872338a0b6ccd51d263302094d34d09ed047631e811c81f713bc1db83b881e719ac37d88ea81930cfc57240bf919e154c13790fe816f0eb42f6406d80ea02dc03680e722ea116487280e522a603244e5906702760504859908d034a13348bc80bf01e6315c1ba83770e9645943f0885b055e45ea05fd15320ce09a413a88d926da442a05bc0b7017e45e205bc0b703ba45d205fc13b18bd02de275825522dd02961a0871f11ce23a434480a507260b7c05b84e50996280c37683b2816f1c7c1a0838d068e0e4c16e82df11d2396c05288e70d1a138c26e8235016e07b408681471d0206f445c40b7800208ec32b90070b9617840c289111ba90296473868d11d21c7c1a080a51d0204ec1c9838d1cb606f424d89870469029627284dd09c6239c346868b11d21c7c1a0826906ea42cc1c990e5071a06940798147016e029412687c1017e0c6c2448a3704c903ce4e5814120ce3ac4438908c814b0d0438f839311d2396c05240b79c5a31ca052c657014902b65018ca90c25021e6158b310eae4442042c0ad060901ee05b8c971a620d0c298872109ae13846c18159010e0ecc03d8da709e22e340868c49033202140a489b30d4e) (ReplayFast.packedGroup 6 0x267a006c003001901b6001829680bf000c386405d80061a62007c00f00be017430c804f00720124259820f06823db40a2804f0952186403686eb0b720504261400f89ae017c02e804f001e07e401c83b30062082c3018071016601cc2158bd7130501ce79781cd1c9a069a02ec0030142003c01c805f00e616e426b804909660e8c24485bb010e017425f838722b602e480f8237227902e664788e3251a083c05883410541017602f81f902fa12cc36688872426444402e8e7d14aa0bcc36440a18072017c03985b909ae12cc244826d076501ce26b8489076602842a8807281430ecc655814304fd021e007805f0072083493c84b309ae00d40e686e10d620ec401a86e1039a39342b8400f876600e402f80870092135c244853309fa04842658ed5094e003c3de85b9128a15441128324810f000c726803900be12cc024853303f21b1434e81590d621b1c443888924261c440438bcb17fa004c25e85bb192a03e401a40878d8a05642598117007101ce11283f480bf011401c405d8cda1ab435982ff16a900e601c8048808711a412e40398886010c01c805d079607e4216805f222230b202fc6dd079607e421692830d3a37d444381e90eb1017601c8025085a1b1402e847706820ecc299812103fe049c02c85510ada272c48484890c2a0f4c123405d80721b142734039807212cc02186c500ba1ce4443921300e6021c086805f0835021e00185310dce1c841a08c49052e0092039c039096601742988721068201cc0868c4912de09d45e8834704ee3f5429a848d0af501ce259805d0e72221c9098043085a38545e2805f8fd6433a02ec42d1b9d00e6021842d1a4e12cc1e581f91b2230a46b48073023100d602f805d0072305c69780a107660ed4257805d062200d41e780871a5e02841d9848922d611ec6c7403580ba1c7c01a83430cd606dc000821f1b39017e02f8cc88143139402e405f80be2e4a04dc6d91cae042a049c6dd0d46072202fcc171b52017c043c4e300b9020617683530f7d01f61a6817e80eb080416b86a30fa246e2032c33f1f49017e112818c806b00d402ecda717260f2c0fc9111182d00d62718b93006a00e460b8cc5154500e626e8d60806b13743578b9d153a303c74e8d6c80531a7c31b8257237220bc8e6873d0cee19ea008c77103b9000e008814500523d5400183b307d6000c35386a507f1000e0088003081a3d7a001c0031e66004435386a508063d4411c800100c63ba42d184b31b9900a600886a70d0219f4352802908163d7c11780110052102c7af80031e66018c11f8ee880531a9c3528462804706d460340219ae6005e0898ab08023008c01085c70022005c01480350072387c70b805d1c5e037422c815b255e04f459d8e03034a382202ec6a708ee1aa44798e2880731a9c23b82371e2a171c01c80d71e2100e635386a911e500d600186a7002200a423b8021002e1aa479e8e1b1b4600d44798f38806b171c66b4023802e000c35380390422079c9b7826918a201740118f3d1c36396401a8f38804700e40f38c5100ba1a9c108826926de004400b8023046e3c547298f11006b11141f9880a8047005c01c936f03ce314402e80350d4e084413480110d4a38bc7098dfd1c52008c5e784450f4638e201cc011005300a401c8e0d046e3b7a01cc23d03a500a60018e1b00523b92010c01100061a9c352860d12ba38e47a282371e35004600186a70d4a0044306895d0ba638e47a2805f00061a9c382870103ca0192008c6a70d4a008410880111c1a080c0ac401180ea01f40108039002101f600b86a70d4a0f8c30a8da480731a943538039042201f42ef8025042d01f61d986810cfa10042f140118d4e0084108801100ea171c00b80870bbe020403e40879b4a024a040c003002e368c2e38081047a3bf2040c45d047a246c777402184d2004403a85c7002e1a9c35280211c72177c30a8e3d080238bc15783e308b203746ef869b1c52056c12987fb255e1cd43b5881505b6194c32889e315ba18cc2208543038a09c2010c01100ea005c01085df1b4a0ecc207808100bd00862e38017004201f422c8003002e368c2e3808712363d42043c0030e0a1be43528701062603441c7407d8006368c7c88b6b1ee5008600187050e020204010401180ea005c00187050e023d1479e807d0042000c00b80751e8a3cf403e80111dc901f600186a70d4a02041af821304223ce401a8e5904d2088203ac0030d4e1c143808075000601f470d82411dc9020602e835e80fb090c00186a70e0a1c0411f80751c190086471829c802f008400b82cd2641005e00b85ef0d4e1a0433e86a50bc62572010c0170bde1a9c340867d0d4a08ba00bc017080e0082014c2331e05004635386a50022009401c4017802e000c35386a5005218547a2805f847a3bea014c6a70d4a185471c4021802e3bec71c8003047a3d1200bc0170041008e001823b0472386a010c0210d4e1a944ae80210bde00a2010c0230042017a03ac1e511c601966f7821080bf00a402f8dff1e35017e00182371e8900a6340867d246e04d42f44021880e0082011c021080e38e2010c3b3199601d200bc05d0d4e1aa423b83d68007008c00186a70d4a1854001801700be099c71c40178d0219f400b80290bd1005e01080030d4e1a94308865b002d008602f80030d4e)))) (q (q (ReplayFast.packedGroup 6 0x5643518111011a00e609080f90832042401c9262821703dc8c5401f8c0e235c2c7801f013e48b42f440e388322af48be81ff08e602da06dc1210832053440491f501f203fc84780a8814f07040b2833f013a012c01a80830d260eac31e80330f7a0e9c2e1409d82ca07040f44089803600b4092407b800604cc0b6806903e60562037c1e10e9501a626b806909c605d2034c10d0e4214c46498343000a0664034857b01c605c40378e0f0f9901be0868069000a1c842988343192615ec0718007028a0274435801b00de137c36b837d07e20222037c07b00d3043464980a70e42038403480b3016214c41a1806f0331029e08685310686066426b8c930216138c2708149000a272c08b80db000a18bc77a853502b6075c05380a882b7044447b815900da062406b4117a65a2c640f7843509da188c088410b89c6135c1a1810d0a620664002872106860e3c0f182d3029206ec088823302b6042c290815900da088c06b410b822e0804085423382220564036827d01ad06ee0dd897302c9001e1c9805f01c20a54003422f8242053420c880923ea464407f4229840a080c6134227840a30c207bc5450a6e03da08ec5130a2e0472112c3db076508861ee83b284330fac1d9421787d20eca109c3ed076508261f783b2840b17ec1d942038c020eca0ffc4e925bd07f6274842e83ef13a41b640358a1200d20f4c50b0069079e286803482bf057c01a416982d200d20eec4270069075e2a6803483a7153c01a41cd8a0200d20b5c16b006905960b28034839312ac01a41c5895a00d20e0c52d006906e62958034836b14a401a41ab8dca00d20d3c6b70721068e3518dba83430cec104419d8d7a47ea0b0c33f02c1023e28d808e82e306e40b841858dc61ee2084c5870d6a1b740848419093221843138a0b23b105fe08989c6825b0d4c3f2812d06f505ee0908525023103c60788b9c819b0bbc17680cc82c30bf40b040038006373203dc00300f505e6001856882eb000c3bb416d8006374a0adc0030989055e001907082ab000c17c414f8006151a0a5c0030b55050e00192c4827f000c3b1413d800624d209ac00317cd04ce001814e824f000c516412380063382090c0031aa504760018d3c8233000c55f411780062e22088c0031bad042e0018b1281ff000c6df40f98006377207bc0031b85035e0018c96819b000c5e640a98006360a051cced018d02360018ce480e7000c61e406d80062cfa02ad3b307fe1972025ca3b006901261448dc4808703641578042808b238c115885313b500e629c8d6c801f2cdc16b8cd88007000c26d800e804b477c54c40038d62000c3578025096601140fc803905e6364472a403989661b2412f8fc48007009402281f9000612cc02a86b10d8e221c90991eb187d000e00180390d5a1b742598e4d0d922e6c269800e800700e42598739110e484c012863d009201140fc80030dce035c0bc851100da012c3ca406d89662a443ca4003804a012402281f90c7a0d04001803909661ce444392130dba0a0402281f900aa3a4408c404b8d8a068c1288158807300e40028048807300e40258073001d00e602a84b3004a01140fc89190e72222436e869d007201b4635854101522bb2039c4d3009701542598025008a07e4726822904bd00e60128039078e003a01cc025008a07e4252852b09860434132804a804b028c3978dc7004a12cc39c88870d8a05643978ab115d6350a012c049004a001422140258092110c3978dc70e5e12cc0518739110a468c446879900921b140128035083602340a58c871b8a00e41a38bd9242d00e60b2805309b2219c1138e050d2e1a3447c928d1c0e02dc5b740258e5e36bc39780390966028c39c80490a26104c1a3808d190e089c0128d4300e608549ba8697024635ca051c72f1b9d02363978739110a468c6158bd9142501ce1a281d680db14b40b2833f033a21f2033c5070069016630f8bf0806f00141a186e70de61bc437286f5006a016401b829d071e0e4c13b8c7b10f64b7c0cc813f0aa900de16e80590dca00d41a1817700ce0a1c03680730846107421a80370abe155496f8e51276a115427a83630ac2158c15a825c80e70d0c37a806d02820662036c34300b2019c16e800500da1bc4373932f026501b692993250dca00dc0a3855f062209d415840678dea1bcc3738d5d1746066a02cc6f50686019c37886f50dca1b9c002834302ee0dd41c78277245a044443d828b25be0164211841d086e157c27692dd26263b0c18c40598dea1b9437383430de20e3c088828b000a0e4c9848059006a1a1c3798515027e06640a48ba3265e08146f7826f02f63d843b188191179019e1488157033500de37285c103ed001627184d709c2001401b8041807207f201bc00509c2135c1e7872109c614c42ae8269068605dc1ba89090c2a43a47bd80a300e61e349688067192641ac066808d008200dc88781552035019e7bd89cb00da0a5480d910f047a4562002c4e107661c8426b85310c7a015c12780d700ce047404a80971396001413b83d1091a0d6207ac4990a360ff2045c63f0a66022a076c3b3076a3552075c5b100b903a6569811316210396383870a8007000c2cd40dd800612c206dc0031c89035e00184bc81a7000c51a40d180061b4205cc0030751028600180fe810f000c6f440738006) (q (ReplayFast.packedGroup 6 0x2a408c815902221b7c0368201178d009e0bb808d02b21a8c01380330aba044436f80a9024601cc07c812105da14843ac812c804f02a409e8159019a009c091896900d9009e09e80d702b20234351808700e604842908eff021a346c0c2401f861e023a001c02b006a0d9c19e8169066a0444061927b049202bc0d082fb0d2a1a3434b8027003e05ec02981e708220154821800280ab37ec0564053826a056400f81b90083023406d40358056007c19e80350162031416e836504b6024414e829b0d2e1c1c93b801d0856019c0328558806b014c01a8055036a00ac08886e700ae0194035807b03ce019c19689ab09ae1384484861500820f3c5bc407b805606d4390801f082201ec19b829b02d63b24139857a80f700ac37381b500ae0444001806902b20924645886120d201ca035c053006a00ac37381b500ae01ec19e801f0d161a4c05393b500d62d648eb40a78056014c01a805500ca06d439080a71d0e4c34492846f0af5029e03286e7036a015c03d8721067a029c06380b3039a475c47188f4816706d40f4857b065a1b6a053c6930d1606d400f80b303ae07a4196829b014e49da02ac02b0dce06d402b807b0e4232740eb857b00aa121c23586150b52019a01ac02b0dce06d402b807b0d2e1a3434a8035193a03740eb8067276a17b201ac68d0d2e00ac37381b500ae01ec00f800d00ca0cac01a81e7276a02da032c7211e01014e0ac801f026a023407a801f00560564029868d0d2a03e409a808d017a1b9c34b800d016a038c03280d3018d038e04681350d2a1a3434b8c9d01ba02d407a80d38d4605ec03385350dd2038a05ac003022205ec20893b50bda04fc05a403583ce2dbc01a406580563a1c09a81110d2a1a3434b801f067a1b9c04680bd00060194721838f0656079c01a84110a6a498c069816c80cb1a5c00f817b04920cbc03240f58372036a071c163027e14ea05ec159003e02f406dc17b00e605d432540bd8d2a0bec17e8ca90c7a02f41e68a3280a70564351801f02f60cf407c86dd0222046407f8053000618f404683d903461e744548edd02da2ad40aa855a80a7007c0bd86dd02b2044431886a30dde1f1410385f3060a080c26d81748057014c099801f02f6048c07c802b00e5014e04680f901b6056400f817b0d461b743ac88a9067a1b9c054805303721df426b872281b703e42578159003e04640ab812300e642ac14240a382ca00d204fc2ed0d7217da04ec21722b9025665a863319b9022e8b582172001021e0468533015214c429981c102422e5c04380ff0dc203d2043c53101ee0702041c073161a0562029c123147a01ca01cc6430d6a17e494a8d568067007c009403180da007e00f81108057024c0ac401f803e000c3188031068e00ac0b2869f01f22b3c09040318056059424f802b02ca052400f8003067e00c419882eb141e0444370869f0b021ffc01c4031805605940a4801f000609240888581006621943e78030807320cc018d1a9024100ae01884d7006214c413c810d005500ce08081208057007c001802b026605640a781210152145c33c402b806214c419f819b006200140158531067e025c04a803303ae00e40e980a2807300c429880050056025c0198095007100ce0258035039200ca01cc031000a007c09981d70b1600e407c4031803e000c0888581011607040b280f90d3e1adc04f8347006202740f38535092a210c0ac82ed00e500c604f8347011605940e0808700a62b2c00f80030296044407c841101064ed48ec88f702da0774238803100961a2c3498033014f29742f6409f810e007c001814b0222022c0e0816501f20cfc199869703ce00d401884110a6a498c0b64087811607040b2833f0e46021c053809f0669029e00f80030296022c0e0816501f20cfc01c809f851e066a01cc347022207040b2833f23ae1a5c346869503ce00d4208803910b6476416585ed02d9022e07f80f9003e000c34f815902221604088851300e60bb40908419034d00c60e08053067e079c01a93b516de11c4018859524b2112a032c1e70822410a00fc01f02b21a8c08886df011a048420c85170eb61f3c87e80f880730cfc48b8334803f007c0158111011a0cfc37381650382029c3be85350e46074c0eb835b03360254063825b02c2475c19a80330d2e1a344d582cb03ce104405b816d24c603e200fc33f0dce001400f81650382029c3be8e27007211c40f386970392071419987bd00660e0c04b81da8073029c00281c102ca014c5658e27067e031c0d088f700ca1a5c34a82fd05f60cd41ad828b03ce2ee40ec401f800a105c0028111003e00e4045821d0912055407b8121083246240ff81fd013e0314018928d016d027e23981fe8117007c002816d027e195c26d81168073007c361833f0d1a3024344863d0a661a2c4808139011613045cf401f800a04740ac8111011a0cfc00f868d0d56302406d80e3007204e424f8121013e03e420c83470a8a04a490240398d4604440b6813f0071038e00280db0c7a235c36140db822205541178121025e02a200fc01f0c92001400f8155021205b408880e3075e036a071c1550912044409080a9083204bc8be80e319fa07fa00fc10902da0014088863d156a03f4303820b03fa048420c810b003e2ad208bc48902aa171c3098205231d04262e3813f000a) (ReplayFast.packedGroup 6 0x17bc04c802102220454023811920ea30aa08cd2251839045e52d9075154d0456357807b009d008600380bd010602640108111973a00960328a5316a607ac5db40218042001c357804f10ee044c0128a610eea2092085c03f16aa30b40b3807a81c745bc1048ffe81b709548ae409d813a3ff2045c08b1395014e083805301b601bc16b914e81bb01bc1a98c2081b704bc0838d6c8193041c02c40b9816e044c05c405980b2038c600401f81b621dc06e4005800a007a04ac0050129016600280588007032400140f381e6000a084c00502e50406095800281ff05bc00140fd800a1cea07dc0050df903e6002928481ef001424e40f5800a2c6a077c66b000503b60028e4681d300141a440e3800a187a070c7b300050376002869081b7001433040d791d6000a06ac4df0005034e84f8002819f001432c40cd8d9e000a05ec6c1000502e60028a74816f001465f40b5800a32d2059c00514f102be002836a815b001466940a9800a2d7a053c00516b902960028cdc8147001466c40998c12000a04bc005168502460028be0811b0014171408b8c16000a043c6d70005020e30e800280f3001457b406f800a333a035c6d30005017e1a2819f00be025c174404f807a2a62023c03d152500fe01e8a56801f00f4525400b800613940058047001e022c2dc81ae801f003c000813b0282272c03590af2116419406790e322a203bc01f81a50556013c112806e809f04ec85790e30282422c4e590650016013c007800103aa083c134821b18b101be11081ec808f000c00584dd113608448b5826901be0e5c09d81411396013c857908b20ca438c10a80ef008e315c0ea806e801f000c00580631bfe4d4c8a880d50b8e0794271928d251e030406282cd22c215648bb815322e5002e007915100d60644005800080d700141718269139601e4832400b8006002c079800f1cb64542007c003000a002c079806b0396003a035c003001603cc88482d3046208f400090010ba633d2005c0052212020c0059001047a2d92005c003000a138c26e813b0282272c857908b21c603bc04c806b0ad6002c45a84cd22e5002e8b5906522e2365c00581f11471020e884808322a2021c14d88e304620002043c9cb047a4002041c005010641944e580e1032220c40004083800609a488484dd00f24004120819122ea000430782bf0062022a03cc005027605044ca88bf215e422c87182c109723162039c0030d9e16c405040699b822c5c244806909ea05147ac4069800a1abc6e08b17091236146aa8ce3176e16dc07684971582477c412881d0f8a21142b38537038201a47ab844d1dcd01a600186d5187e4bac6218b411cd6373a032c00516c500f60038d85000a32fc6b681eb181500160018311000600f42718005184100f6001807300aa138c3578065000a48946b6400580e6015400287bb0f86468c3d68eab00f23614605833b0a7a284c6384005800601cc034871f01060cec0db807900061394034800500ca00f40e58c30807b283401e408380ca4d047ae8bca80e7000c0418073068201a4002871f036e0216530803d807a2ada041c065022601cc1a08079800601a402a8d790e3e074460540738006015403480650e3e01e4039811301060cec0db8c0b007a35e2039c00309c601cc02a86af000a01943518a6114862a6424b82ed11a22aea041c00300aa138c357800500ca28649b8838480f3019402a820101d20014521407380d2001455b40698006001403280550f620d3c47485ef00d2138c3578d6d155a36bc43b818280d3000c034834f00f201ca03dc877030101e60329075010a081c6154073800601542ae86af11d217bc1a780651b0a35cc36e807a80d3000c47485ef069e1ec402a80690d5e001403280730dba01e46b9807b840e19bc2d3407980aa01a435780650226125c558887711262aea039c00500ca01546c28113158101b629a85390382028a01bc8771e69001602b800709120012003c4e300050016001800500ae015400383cf0b720294039400780060d0c38f8393000a015c30c80de800b000c03d807306861c7c1c98037071a00141438007031e064c0a381bd142a0cdc24d400580e601ec02b8005091201540368079079e037a036c00300e601541a1871f071a01ec0368057000a122401b88e303ea08d436780b901bd01ee00183430e3e0e4c03982df00ae0e340a089cb00e201ac0cf81ad065a062a039c00309c6004c00183430e3e070a036c00300321c7c1a1838d023e281c0a3406b93962cba032c00309ca000c1888065069e072c5d540658006138c5ce831100aa0f3c032890d091245aa032c05501f614fa02bc4e50005015626e800280a7041c59540418432084c12a901a806b000c36086051cfd00ce116822b01820542018c00304b24a34079833880573ff4883823d2299009e39f861a803f203c58d81ae8007007c26b800309b6007a001c1790006055407f80d701f204540394003811a04d4088802702b21a8c019817b0dde486c3e291f501f201cc176800311e20482001c12700060562013c143006605ec0154003a326000a00fc035004e09a405481210a421a8404680f90dba0104018800501ae007c07f40418082056201ac0a902421484046802b81f21b74041806c804f056401a802702f602340ab8eff0056035a01ac08d004e))) (q (ReplayFast.packedGroup 6 0x2602a85ad001a007c36e800f016e019404880a3014a0bb435c819d0b0e00243e4400f80aa16b4006801f00261ae40078b87175e14645bd8a730021004e02a85ad001a007c61b8c31021e302c35a82f317fa00462908d56801f007c002800f0126004497b823f15bd004600f80031c91003e02a80070d5d0036002800f00220154006801f0dba024405680130146001c07f86af0031004e02b8204802301540078005001a007c36e80911886080c3e280d50d5e095c05a400f8022166400f8353142e015400f8353000e003c06e4011803e0d4c002801100ae089a008c055003e0d4c6158c0b1f0a001c317808f01b900360328d0f003d00160038055002205dc3578005001a2d4c048801b1856008c0098ae1080a005c4b4402380aa30dc0488b530b5a007c36e863d01fe280c1a28c31021e1a4c17986b500fa14ec0368bca803701540068b530d5e007c36e89530be5003602a801102ee0014357801f0dba1ae4006801b06a6008c5c38ba516f60eec014402384c2007a00dc0550d5e007c36e8065015a006c2f9400d80aa1abc00f86dd001a019400c80ff18c6028c32b822b043e000c8a0401981da2c3403c400d80aa00440bb80050b5a1abc00f8019175e39540658773175603fc006401986a6024c0c6862f0a6a14e406b85bf0b8a06ac0e0804b0d261a242c9806d01a2019c0578bb900a2128a002c01f173a0374610806f05da00144b48207165636bc07f8bc304961722008c055003e00646b68b9d01ba30840378aad05da044c4b480bb00222cac12580ff1b5d00660128055009e007c00c802304c22982011c023003d008631e80e0803f015402b800700d1007606c835305da1f244548b9523c242f475a81a5055611a436c825c80230d4c7ae80bb0f76484c8d187c70fca42f475a8b9506f20dec0018469055e06cc06c823100220c0c3284017802e18d4568401b816a18dc056401980aa013c0328091198a02ca00bc109012100561038adf00060bb46218207031a1eec040889908d21f1c0d482af01b24784008823912ce1942007c08f181500362be806480070b4400185c70a31002624b87a48007087c001800d0011000e00180098c860292001c35300060bb44b4400385da190c326864f0b8e087c052835315b61f243e59213258e1f9c8f5837903f207ec11e823f00920b64169818d06a6027c0d480bb000618f4007831503be0cf414e82a5032e49c41c48015065a002404590ca802b3f7c0459132801f3244310831e801b0bb41a986b5061a02ac3e44001828a0002005c087000100160408d1715be22640d4804280070b5c00180071655000e16b826115c100060078057001a002c002860f0006000413580148003015c007800b000a183c00180cd000203dc00680070e7e2754098810300ba16cc48f400580ae0034003800f0009002e006800700aa015c0078001006a005c2f393b30ebe04c400583d50081005e000800700ae003c00b81310e7e005402b8001002e04c400780f900aa00342e8891e802f003c02a800d00ae00d400383d51c7e008200ac05701bd0036000800d0596033a006c00700aa015c0078001002a02f400b85db061600344ea80c10e7e00c406f400d801a0174060835c802f000409b800700ae003c00b8027035d005e0008015017a020c37f86f100aa015c007802d003200bc0818105104e01742c783d501c6007c04e401580660002007c13b0001000e07b8007000203e407a813113aa040c0d780df019a03aa000c057002a0004003800f0006005c01a400f80aa35b43578b9d1842003c6d7401580ae00040038489002a015400581070d5e2ff40be8d23001e350c0018017859a034a00ac0550d5e00d4244800b020e2ff46a1817d1a46003e43b80151885000e07982590069000602b8003001e001c244800b002e00044298e5b1bfe011401580c901d1000e02a8007001e015c0a080030162039c116800b0002005e00b8d49043e2ff200bc1070495000e4e5819509d601c400e800301861cfc01d815d02be002c4d48d970035000e038804d003213ac26589cb00c2065400b8003018a00dc1a280e5033d00de13184890016014c05f8b028007065403f80c70922002c001819f068a0cfc0298b03017e0b1c00dc05901b5000e38381c101ca000c0fb401781f6023420a818b00bd003e02a800f002e02f4077858f01e600d437d86f100c6073c0a34017809e001c00d800100b6092c00b8141010a044c83e81c720ea024200bc01b000e003c02b80f7028e0014066803700e6028406f85af01ea005a01bca3f11c2008648f80f501bd006e02b822b0112006a00bc80f123e033413d400f800e1abc00b8057004200fc01b80b7001e00f40238a9515361b740c3403780d60bb483a8037023101ae5ce806b00f621dc25d881b23464ab40e580a880f7293c0f580a680d7072c5d6403f8d5e00fc114806b173a291c04b81c7138e042a035c07b1855008e0e3817e8043015c00b8007021a006c000860f004200fc011822910ee0a0c8b7889b0469008610f80f1037e14f401080a903d62942010c18d0171006e116822b0162006c810401780ae00840358017001e2e9443b820322de0a0c1ea88e1028d005e003802100d6005c10181150506376a00bc6af008e005c08b81191b9e02b40f58c2a804302f400386af0106) (q (ReplayFast.packedGroup 4 0x145a9801f00ca0d4c5c380010006026c5bd400580aa0004001801f000a02dc00a8c0a800b00140048007184100260008003003e0054003806e800b007c00080030dba001400a84970c4a02d2002c0010006007c4a9808e8003393402a80070d5e00142d6800103f2007c36e874d23da47ac032857d0ee5001602a8b53000207e4048801f15c20b5c6d58bcb18161b745f58bfd178e01dc2908a610f8a0cfc17f82eb00e9000e02a85ad000207e400f86dd000a2d4c0488c0b18562ff4290802118621ad40018c1f17960cf461b82f3077a00e45e3816514c1001600081f9003e00140bb8009174a02b48f588990102484c00e40098002007c31e8c63041a0084003800900ca2eac02d835300063adc2e488ab0cee0bd43fc85d716b608142de811b0361002601080550d5e16b400081f9003e1b748f587bb0f8a1f1c377800901290016002800d000e008400081f9003e02b407e8080801b015400081f9000a47ac3dd87c7009e19c400480b3022600040fc91eb0f761f1c004801f0dba025414c400985da007c0498adb1c91001602a804f0ce2007c35c85ad00ca2e941a980211756000c72a8d568003000400280570405000602a800d000a002405e800f020203fc04680571cfe4de4000928f0e31003e003801f174a30ac0568bd90319) (ReplayFast.packedGroup 0 0x580050002001c5ce400180aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39106 : (runProg 6 (evenMask 217) (s39106,get4 s39106 0) p39106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h35 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s39106 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z6843 u28 28),(R u1 Z4 1)⟩,⟨(R u20 Z875 20),Z4667,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u108 Z1858 108),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u20 Z2682 20),Z5960,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R Z7079 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),Z4996,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),(R (R Z5569 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2951 121),Z6168,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4254 u90 90) u91 91),Z7513,(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5264 u102 102) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,Z5691,Z2334,Z2334⟩,⟨(R u126 Z3204 126),Z6404,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,Z4430,Z7809,Z663⟩,⟨Z1637,(R Z5375 u90 90),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z6662,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,Z6877,(R u65 Z25 65)⟩,⟨Z928,(R Z4716 u117 117),Z928,Z928⟩,⟨Z1894,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1894,Z1894⟩,⟨Z2732,(R Z5991 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R Z298 u102 102),Z3878,Z7210,(R Z298 u102 102)⟩,⟨Z1126,(R Z5032 u117 117),Z1126,Z1126⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5592,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6232,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4296 u90 90),Z7587,(R u76 Z479 76)⟩,⟨(R Z1470 u30 30),Z5290,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2365 62),(R (R Z5713 u102 102) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3306 126),Z6452,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,Z4490,Z705,Z705⟩,⟨(R u1 Z1677 1),(R (R Z5402 u90 90) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2572,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2572,Z2572⟩,⟨Z3519,Z6722,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z6900,(R u1 Z41 1)⟩,⟨(R u20 Z986 20),(R Z4933 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1935,(R (R Z5508 u91 91) u127 127),Z1935,Z1935⟩,⟨Z2825,Z6029,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4064 u91 91),Z7308,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2177 108),(R Z5616 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3046 121),(R Z6300 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4338 u91 91),Z7632,(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1541 126),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,(R (R Z5739 u102 102) u117 117),Z2409,Z2409⟩,⟨Z3351,Z6516,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4540 u102 102) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,(R Z5423 u91 91),Z1735,Z1735⟩,⟨Z2610,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2610,Z2610⟩,⟨Z3568,Z6771,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R Z6993 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5532 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6080,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R (R Z7424 u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5219 u56 56) u91 91) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5650 u56 56) u120 120),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6352,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z631,Z4374,(R Z7736 u28 28),Z631⟩,⟨Z1578,(R (R Z5348 u90 90) u117 117),Z1578,Z1578⟩,⟨Z2458,(R (R Z5765 u56 56) u120 120),Z2458,Z2458⟩,⟨Z3390,(R Z6568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z828 1),Z4624,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2648,Z5878,Z2648,Z2648⟩,⟨Z3613,Z6810,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,Z6848,(R u1 Z12 1)⟩,⟨Z882,(R (R Z4683 u56 56) u120 120),Z882,Z882⟩,⟨(R u108 Z1862 108),(R (R Z5469 u91 91) u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2700,(R Z5970 u80 80),Z2700,Z2700⟩⟩,⟨⟨Z265,Z3860,Z7104,Z265⟩,⟨Z1106,(R Z5006 u102 102),Z1106,Z1106⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5576 u127 127),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u121 Z2955 121),Z6184,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4266 u90 90),(R Z7526 u28 28),(R u65 Z431 65)⟩,⟨Z1358,Z5269,Z1358,Z1358⟩,⟨Z2344,(R Z5697 u127 127),Z2344,Z2344⟩,⟨(R u126 Z3208 126),(R Z6410 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z677 u30 30),Z4452,Z7834,(R Z677 u30 30)⟩,⟨(R Z1653 u80 80),(R Z5380 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2522 57),Z5817,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3458,Z6678,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z6886 u80 80),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z4722 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1919 u102 102),(R (R Z5495 u91 91) u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2741,Z5998,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3882,Z7224,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1132 7),Z5037,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5598 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6245,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u43 Z506 43),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7592 u28 28),(R u43 Z506 43)⟩,⟨Z1484,(R Z5294 u117 117),Z1484,Z1484⟩,⟨(R u126 Z2377 126),(R Z5725 u102 102),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4504 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5407 u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2584,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2584,Z2584⟩,⟨Z3528,Z6740,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z6920,(R u1 Z45 1)⟩,⟨Z1023,(R (R Z4941 u90 90) u102 102),Z1023,Z1023⟩,⟨Z1942,Z5513,Z1942,Z1942⟩,⟨Z2839,Z6036,Z2839,Z2839⟩⟩,⟨⟨Z334,(R Z4080 u102 102),Z7329,Z334⟩,⟨(R u71 Z1171 71),(R Z5198 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 (R u35 Z2204 35) 43),(R (R Z5629 u56 56) u120 120),(R u43 (R u35 Z2204 35) 43),(R u43 (R u35 Z2204 35) 43)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6312 u28 28) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4346 u91 91),(R Z7650 u28 28),Z599⟩,⟨Z1554,(R (R Z5317 u90 90) u91 91),Z1554,Z1554⟩,⟨(R u43 Z2418 43),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3359,Z6532,Z3359,Z3359⟩⟩,⟨⟨(R Z779 u12 12),Z4559,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,(R (R Z5427 u91 91) u117 117),Z1753,Z1753⟩,⟨(R u35 Z2619 35),(R Z5858 u117 117),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3574,(R Z6790 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3818,Z7011,(R u20 Z160 20)⟩,⟨Z1076,Z4971,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R (R Z5538 u102 102) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6100,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4192 u90 90),(R Z7466 u80 80),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5227,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,(R Z5656 u102 102),Z2295,Z2295⟩,⟨(R u62 Z3181 62),(R Z6362 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z641,Z4392,(R Z7742 u28 28),Z641⟩,⟨(R Z1600 u91 91),(R Z5356 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5769,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3417,Z6582,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4639 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1822 35),(R Z5447 u91 91),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2663 u99 99),Z5898,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3617,Z6816,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z6854,(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4699 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z5482 u91 91),Z1871,Z1871⟩,⟨(R Z2716 u84 84),Z5977,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z270,Z3864,Z7164,Z270⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨(R Z2081 u120 120),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2960 121),(R Z6196 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z450,(R (R Z4272 u90 90) u102 102),Z7559,Z450⟩,⟨(R u76 Z1439 76),(R (R Z5274 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2348,(R (R Z5704 u117 117) u127 127),Z2348,Z2348⟩,⟨Z3229,Z6418,Z3229,Z3229⟩⟩,⟨⟨Z695,(R Z4466 u127 127),Z695,Z695⟩,⟨(R Z1657 u80 80),(R (R Z5393 u90 90) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2541 121),Z5821,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,Z6686,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z6890,(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1923 u117 117),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2777 62),Z6011,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),Z3886,(R Z7254 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,(R Z5603 u102 102),Z2141,Z2141⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6260,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4311 u90 90) u127 127),Z7602,(R (R Z545 u91 91) u107 107)⟩,⟨Z1495,(R (R Z5300 u56 56) u120 120),Z1495,Z1495⟩,⟨(R u126 Z2390 126),(R Z5730 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,Z6492,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),(R Z4515 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1718,(R (R Z5413 u90 90) u117 117),Z1718,Z1718⟩,⟨Z2589,(R Z5842 u127 127),Z2589,Z2589⟩,⟨Z3534,Z6756,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z6934 u80 80),(R u65 Z65 65)⟩,⟨Z1041,(R Z4947 u90 90),Z1041,Z1041⟩,⟨Z1949,(R Z5517 u117 117),Z1949,Z1949⟩,⟨(R Z2848 u56 56),Z6048,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4092,Z7338,(R u7 Z338 7)⟩,⟨Z1177,(R (R Z5204 u90 90) u117 117),Z1177,Z1177⟩,⟨(R (R u43 Z2212 43) u44 44),(R Z5637 u127 127),(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨(R u108 Z3107 108),(R Z6328 u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z615,(R (R Z4355 u91 91) u117 117),(R Z7692 u28 28),Z615⟩,⟨Z1559,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1559,Z1559⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3376,(R Z6538 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z783 u12 12),(R Z4574 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1760 u102 102),(R Z5431 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u35 Z2629 35),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3591,Z6797,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3824,Z7045,(R Z190 u84 84)⟩,⟨Z1083,Z4979,Z1083,Z1083⟩,⟨(R u71 Z2018 71),(R (R Z5548 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z6120,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4216,(R Z7491 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R Z5236 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2308,(R (R Z5669 u56 56) u120 120),Z2308,Z2308⟩,⟨(R u126 Z3195 126),Z6380,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z649,(R Z4406 u117 117),(R Z7754 u28 28),Z649⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5363 u90 90) u102 102),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2482,(R Z5775 u117 117),Z2482,Z2482⟩,⟨Z3427,Z6600,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z853 65),(R Z4646 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R (R Z5454 u91 91) u102 102),Z1830,Z1830⟩,⟨Z2668,Z5910,Z2668,Z2668⟩,⟨Z3633,Z6824,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z6860,(R u65 Z21 65)⟩,⟨Z917,(R Z4707 u127 127),Z917,Z917⟩,⟨Z1879,(R Z5486 u91 91),Z1879,Z1879⟩,⟨Z2723,Z5984,Z2723,Z2723⟩⟩,⟨⟨Z294,Z3874,Z7175,Z294⟩,⟨Z1121,(R (R Z5018 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6214,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4284 u90 90),Z7575,(R Z462 u12 12)⟩,⟨Z1459,Z5286,Z1459,Z1459⟩,⟨(R u62 Z2358 62),(R Z5709 u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3233 u64 64),Z6440,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z701 u80 80),Z4483,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5397 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z5827 u127 127),Z2560,Z2560⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,Z6895,(R u1 Z37 1)⟩,⟨(R u20 Z977 20),(R Z4921 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1928,(R (R Z5504 u91 91) u117 117),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6022,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3963 u56 56) u120 120),(R Z7294 u80 80),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5050 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z5609,Z2161,Z2161⟩,⟨(R u57 Z3031 57),Z6284,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4327 u91 91) u102 102),Z7622,(R u76 Z580 76)⟩,⟨Z1499,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1499,Z1499⟩,⟨Z2404,(R (R Z5734 u102 102) u117 117),Z2404,Z2404⟩,⟨Z3331,Z6502,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z745 71),(R Z4527 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5417 u90 90) u127 127),Z1726,Z1726⟩,⟨Z2602,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2602,Z2602⟩,⟨Z3551,Z6765,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,Z6966,(R u65 Z69 65)⟩,⟨Z1049,(R Z4959 u91 91),Z1049,Z1049⟩,⟨(R u35 (R u7 Z1984 7) 35),Z5524,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6058,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4108 u117 117),(R Z7406 u80 80),(R u7 Z342 7)⟩,⟨(R u20 Z1199 20),(R (R Z5211 u91 91) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 Z2282 108),(R (R Z5644 u56 56) u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3119,(R Z6340 u80 80),Z3119,Z3119⟩⟩,⟨⟨Z623,(R Z4362 u91 91),Z7710,Z623⟩,⟨Z1568,(R (R Z5336 u90 90) u117 117),Z1568,Z1568⟩,⟨(R (R Z2452 u107 107) u127 127),Z5761,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3384,(R Z6552 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4580 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),(R Z5436 u91 91),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2640,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2640,Z2640⟩,⟨Z3596,Z6806,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,Z7059,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R (R Z4988 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2030,(R Z5562 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6148,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4240 u117 117),Z7500,(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R Z5254 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2318,Z5685,Z2318,Z2318⟩,⟨(R u126 Z3200 126),Z6392,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z653,Z4416,(R Z7766 u28 28),Z653⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5369 u90 90) u102 102) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),(R (R Z5780 u56 56) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3445,Z6622,Z3445,Z3445⟩⟩,⟨⟨Z864,Z4656,Z864,Z864⟩,⟨(R Z1844 u44 44),(R (R Z5459 u91 91) u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u20 Z2675 20),Z5942,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3645,Z6834,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z6845 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z877 20),(R Z4670 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 Z1859 108),(R Z5465 u91 91),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u20 Z2686 20),Z5962,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,Z7090,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z4999 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2054 u56 56),(R Z5571 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2952 121),Z6172,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4255 u90 90) u91 91),Z7517,(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5265 u56 56) u102 102) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,Z5693,Z2336,Z2336⟩,⟨(R u126 Z3205 126),Z6406,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z665,Z4440,Z7810,Z665⟩,⟨Z1641,(R Z5376 u90 90),Z1641,Z1641⟩,⟨(R u57 Z2515 57),(R (R Z5786 u56 56) u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3454,Z6664,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,Z6881,(R u65 Z26 65)⟩,⟨(R Z943 u3 3),(R (R Z4718 u117 117) u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1895,(R Z5492 u91 91),Z1895,Z1895⟩,⟨Z2735,(R Z5992 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R Z7217 u28 28),(R u7 Z304 7)⟩,⟨Z1127,(R (R Z5033 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5594 u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6236 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,(R (R Z4300 u90 90) u117 117),(R Z7588 u28 28),Z484⟩,⟨(R Z1471 u30 30),(R Z5291 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2367 62),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6456 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4494,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2576,(R Z5833 u117 117),Z2576,Z2576⟩,⟨Z3521,Z6723,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z6901,(R u1 Z42 1)⟩,⟨(R u20 Z989 20),(R (R Z4934 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1936,Z5509,Z1936,Z1936⟩,⟨Z2836,Z6030,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),Z4075,Z7309,(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5193 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z5625,Z2187,Z2187⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6304 u80 80),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4340 u91 91),(R Z7633 u28 28),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u126 Z1542 126),(R (R Z5314 u90 90) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2411,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2411,Z2411⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4542 u56 56) u102 102) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1741,(R Z5424 u91 91),Z1741,Z1741⟩,⟨Z2611,(R Z5852 u127 127),Z2611,Z2611⟩,⟨Z3569,Z6774,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R Z6995 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4965 u91 91) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1993 7),(R Z5534 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z6083,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4118 u127 127),(R (R Z7448 u28 28) u80 80),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6356,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z632,Z4375,(R Z7738 u28 28),Z632⟩,⟨Z1579,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1579,Z1579⟩,⟨Z2463,Z5766,Z2463,Z2463⟩,⟨Z3412,Z6570,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z830 1),Z4632,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R Z5441 u91 91),Z1818,Z1818⟩,⟨(R Z2660 u99 99),Z5886,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3614,Z6812,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,Z6850,(R u1 Z14 1)⟩,⟨Z897,(R (R Z4684 u56 56) u120 120),Z897,Z897⟩,⟨Z1863,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1863,Z1863⟩,⟨Z2706,(R Z5972 u80 80),Z2706,Z2706⟩⟩,⟨⟨Z267,Z3861,(R Z7132 u28 28),Z267⟩,⟨Z1108,(R (R Z5008 u102 102) u117 117),Z1108,Z1108⟩,⟨(R Z2078 u102 102),(R Z5577 u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2956 121),Z6188,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4267 u90 90),(R Z7529 u28 28),Z436⟩,⟨Z1359,Z5271,Z1359,Z1359⟩,⟨Z2345,(R (R Z5699 u56 56) u120 120),Z2345,Z2345⟩,⟨(R u126 Z3209 126),(R Z6411 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z683,(R (R Z4459 u56 56) u120 120),Z7840,Z683⟩,⟨Z1654,(R (R Z5381 u90 90) u127 127),Z1654,Z1654⟩,⟨(R u57 Z2524 57),Z5818,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3469,Z6680,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z6887,(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4723 u56 56) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2744,Z6000,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z318 71),Z3883,(R Z7249 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5038 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5600 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨(R u43 Z509 43),(R Z4306 u90 90),(R Z7594 u28 28),(R u43 Z509 43)⟩,⟨Z1485,(R (R Z5295 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R Z5726 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3320,Z6476,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z5837 u127 127),Z2585,Z2585⟩,⟨Z3530,Z6743,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z6921,(R u65 Z62 65)⟩,⟨Z1025,(R Z4942 u90 90),Z1025,Z1025⟩,⟨Z1945,Z5514,Z1945,Z1945⟩,⟨Z2840,Z6040,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z335 7),Z4082,Z7330,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5200 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 (R u35 Z2206 35) 43),(R Z5631 u127 127),(R u43 (R u35 Z2206 35) 43),(R u43 (R u35 Z2206 35) 43)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6316 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z605,(R Z4350 u91 91),Z7665,Z605⟩,⟨Z1555,(R (R Z5319 u90 90) u91 91),Z1555,Z1555⟩,⟨Z2425,(R (R Z5746 u102 102) u127 127),Z2425,Z2425⟩,⟨Z3372,(R Z6533 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),Z4564,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1754,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1754,Z1754⟩,⟨Z2620,(R (R Z5859 u117 117) u127 127),Z2620,Z2620⟩,⟨Z3575,Z6793,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3820,Z7014,(R (R Z163 u3 3) u12 12)⟩,⟨Z1077,(R Z4975 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2007 71),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),Z6104,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4206,(R Z7481 u80 80),(R Z386 u80 80)⟩,⟨Z1235,(R Z5231 u117 117),Z1235,Z1235⟩,⟨Z2296,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2296,Z2296⟩,⟨(R u62 Z3182 62),(R Z6364 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z644,Z4399,(R Z7743 u28 28),Z644⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5357 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2478 u64 64),(R Z5770 u117 117),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3422,Z6584,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4640 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 Z1824 35),(R (R Z5450 u91 91) u117 117),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2664 u99 99),Z5899,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3619,Z6817,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3690,Z6855,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z913 u84 84),(R (R Z4700 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1873,(R Z5483 u91 91),Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u120 120),Z5978,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z271,Z3866,Z7165,Z271⟩,⟨Z1115,Z5015,Z1115,Z1115⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5582 u117 117),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u121 Z2961 121),Z6200,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,(R Z4274 u90 90),(R Z7568 u28 28),Z459⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5275,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2351 62),(R (R Z5705 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3230,Z6428,Z3230,Z3230⟩⟩,⟨⟨Z696,(R Z4467 u127 127),Z696,Z696⟩,⟨(R Z1658 u80 80),(R (R (R Z5394 u56 56) u90 90) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2542 121),(R Z5822 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3475,Z6688,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z6891 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,(R Z5501 u91 91),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6012,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3911 u90 90),(R Z7255 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5046 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R (R Z5604 u102 102) u117 117),Z2145,Z2145⟩,⟨(R u57 Z3022 57),Z6264,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4314 u91 91),Z7603,(R u76 Z574 76)⟩,⟨Z1496,Z5301,Z1496,Z1496⟩,⟨(R u126 Z2393 126),(R (R Z5731 u102 102) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3325,(R Z6494 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z723 7),(R Z4516 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1720,Z1720⟩,⟨Z2590,(R Z5843 u117 117),Z2590,Z2590⟩,⟨Z3545,Z6758,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R Z6937 u80 80),(R u65 Z66 65)⟩,⟨Z1044,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1044,Z1044⟩,⟨Z1950,(R (R Z5518 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2850 u56 56),Z6050,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4094,(R Z7359 u28 28),(R u7 Z339 7)⟩,⟨Z1182,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1182,Z1182⟩,⟨(R u108 Z2279 108),(R (R Z5640 u56 56) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u108 Z3114 108),(R Z6330 u80 80),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z618,(R (R Z4356 u91 91) u117 117),(R Z7695 u28 28),Z618⟩,⟨Z1560,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1560,Z1560⟩,⟨(R Z2449 u107 107),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3378,(R Z6548 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z784 u12 12),(R Z4575 u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1761 u102 102),(R (R Z5432 u91 91) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u35 Z2630 35),(R (R Z5866 u56 56) u120 120),(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3593,Z6798,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3825,Z7048,Z194⟩,⟨Z1086,Z4983,Z1086,Z1086⟩,⟨(R u71 Z2019 71),(R Z5550 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6124,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4234,Z7492,(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5241,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z5670,Z2310,Z2310⟩,⟨(R u126 Z3197 126),Z6382,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z650,(R Z4408 u117 117),(R Z7760 u28 28),Z650⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5365 u90 90) u102 102),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u108 Z2485 108),(R (R Z5776 u56 56) u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3428,Z6610,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z854 65),(R Z4647 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R (R Z5456 u91 91) u102 102),Z1831,Z1831⟩,⟨Z2669,Z5918,Z2669,Z2669⟩,⟨Z3635,(R Z6829 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z6861,(R u65 Z22 65)⟩,⟨(R u20 Z919 20),(R Z4708 u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1885,(R (R Z5487 u91 91) u127 127),Z1885,Z1885⟩,⟨Z2725,Z5986,Z2725,Z2725⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z7178 u28 28),(R Z295 u102 102)⟩,⟨Z1123,(R Z5020 u127 127),Z1123,Z1123⟩,⟨(R u57 Z2091 57),(R Z5586 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2965,Z6216,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z467 76),(R Z4286 u90 90),(R Z7578 u28 28),(R u76 Z467 76)⟩,⟨Z1461,Z5287,Z1461,Z1461⟩,⟨(R u62 Z2360 62),(R Z5710 u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3234 u64 64),Z6442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z702 u80 80),Z4486,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5399 u90 90) u117 117),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2563,(R Z5828 u117 117),Z2563,Z2563⟩,⟨Z3505,Z6710,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,Z6896,(R u1 Z38 1)⟩,⟨(R u20 Z980 20),Z4924,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1929,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1929,Z1929⟩,⟨(R u62 Z2792 62),Z6024,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3967,(R Z7295 u80 80),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u44 44),Z5611,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6288,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4330 u91 91),Z7624,(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1530 126),(R Z5308 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u43 Z2406 43),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3333,Z6512,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R Z4528 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z5418 u91 91),Z1729,Z1729⟩,⟨Z2605,(R Z5848 u117 117),Z2605,Z2605⟩,⟨Z3563,Z6766,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R Z6972 u28 28),(R u65 Z70 65)⟩,⟨Z1051,(R Z4960 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5528 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6060,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4111 u56 56) u120 120),(R (R Z7413 u28 28) u80 80),(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),(R Z5215 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z5646 u127 127),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3124,(R Z6344 u80 80),Z3124,Z3124⟩⟩,⟨⟨Z625,(R Z4364 u91 91),Z7725,Z625⟩,⟨Z1569,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1569,Z1569⟩,⟨(R (R Z2453 u107 107) u127 127),Z5762,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3385,(R Z6558 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z4582,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 (R u35 Z1767 35) 43),(R Z5437 u91 91),(R u43 (R u35 Z1767 35) 43),(R u43 (R u35 Z1767 35) 43)⟩,⟨Z2643,(R (R Z5871 u117 117) u127 127),Z2643,Z2643⟩,⟨Z3609,Z6807,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R Z7070 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4990 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2041,(R (R Z5563 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2948 57),Z6150,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4243 u56 56) u120 120),(R Z7502 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5255 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,(R Z5686 u127 127),Z2319,Z2319⟩,⟨(R u126 Z3201 126),Z6394,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,(R Z4418 u127 127),(R Z7768 u28 28),Z654⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u80 80),(R Z5782 u127 127),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3446,Z6624,Z3446,Z3446⟩⟩,⟨⟨(R u20 Z866 20),(R (R Z4662 u56 56) u120 120),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u108 Z1855 108),(R (R (R Z5460 u91 91) u102 102) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u20 Z2676 20),Z5950,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3649,Z6837,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z6846 u28 28),(R u1 Z6 1)⟩,⟨(R u20 Z878 20),(R Z4672 u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1860,(R Z5466 u91 91),Z1860,Z1860⟩,⟨Z2694,Z5964,Z2694,Z2694⟩⟩,⟨⟨Z247,Z3858,(R Z7097 u28 28),Z247⟩,⟨Z1103,(R Z5002 u102 102),Z1103,Z1103⟩,⟨(R Z2055 u56 56),(R Z5573 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2953 121),(R Z6176 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4259 u90 90),Z7520,(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5266 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,(R (R Z5695 u56 56) u120 120),Z2339,Z2339⟩,⟨(R u126 Z3206 126),Z6408,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z667,Z4442,Z7815,Z667⟩,⟨Z1643,(R (R Z5378 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u57 Z2516 57),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3455,Z6668,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,Z6884,(R u65 Z27 65)⟩,⟨Z956,(R (R Z4719 u117 117) u127 127),Z956,Z956⟩,⟨Z1897,(R (R Z5493 u91 91) u127 127),Z1897,Z1897⟩,⟨Z2738,Z5994,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z305 7),Z3880,Z7218,(R u7 Z305 7)⟩,⟨Z1128,(R Z5035 u127 127),Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R (R Z5595 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6240,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7589 u28 28),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),Z5292,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2368 62),(R Z5715 u102 102),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3317,Z6460,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z710 7),(R Z4498 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R (R Z5834 u117 117) u127 127),Z2581,Z2581⟩,⟨Z3522,Z6726,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6918,(R u1 Z43 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4936 u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1937,(R Z5510 u102 102),Z1937,Z1937⟩,⟨Z2837,Z6031,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),Z4076,Z7320,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 (R u35 Z2200 35) 43),Z5627,(R u43 (R u35 Z2200 35) 43),(R u43 (R u35 Z2200 35) 43)⟩,⟨Z3071,(R Z6308 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4342 u91 91),(R Z7643 u28 28),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1546 126),(R (R Z5315 u90 90) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2413 43),(R Z5741 u102 102),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3353,Z6526,Z3353,Z3353⟩⟩,⟨⟨Z768,(R (R (R Z4543 u56 56) u102 102) u120 120),Z768,Z768⟩,⟨Z1746,(R Z5425 u91 91),Z1746,Z1746⟩,⟨Z2612,(R (R Z5854 u56 56) u120 120),Z2612,Z2612⟩,⟨Z3570,(R Z6785 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3808,(R Z6996 u28 28),Z141⟩,⟨(R Z1074 u117 117),Z4966,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5535 u102 102),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u57 Z2936 57),Z6084,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4119 u127 127),(R (R Z7451 u28 28) u80 80),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5221 u91 91) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5652 u127 127),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6358,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z635,Z4383,(R Z7739 u28 28),Z635⟩,⟨Z1581,(R (R Z5352 u90 90) u102 102),Z1581,Z1581⟩,⟨Z2469,(R Z5767 u127 127),Z2469,Z2469⟩,⟨Z3413,Z6572,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4635 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u35 Z1819 35),(R (R Z5442 u91 91) u127 127),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2661,Z5890,Z2661,Z2661⟩,⟨Z3615,Z6813,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z6851,(R u1 Z15 1)⟩,⟨Z909,(R Z4690 u127 127),Z909,Z909⟩,⟨(R u108 Z1864 108),(R (R Z5472 u91 91) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5974,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z3862,(R Z7135 u28 28),Z268⟩,⟨Z1110,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1110,Z1110⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5578 u56 56) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u121 Z2957 121),Z6192,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,(R Z4268 u90 90),Z7537,Z440⟩,⟨(R Z1363 u28 28),Z5272,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2346,Z2346⟩,⟨(R u126 Z3210 126),(R Z6412 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z684,Z4462,Z7846,Z684⟩,⟨(R Z1655 u80 80),(R Z5390 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2525 57),(R Z5819 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3470,Z6682,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z6888,(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4724 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5498 u91 91) u127 127),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2745,Z6008,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z319 71),Z3884,(R Z7251 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z5601 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),Z6252,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4308 u90 90),(R Z7595 u28 28),(R u43 Z512 43)⟩,⟨Z1487,(R Z5297 u127 127),Z1487,Z1487⟩,⟨(R u126 Z2384 126),(R (R Z5728 u102 102) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,Z6484,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R Z4510 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5411 u90 90) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,(R Z5839 u117 117),Z2586,Z2586⟩,⟨Z3531,Z6745,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z6922 u28 28),(R u65 Z63 65)⟩,⟨Z1032,(R Z4945 u90 90),Z1032,Z1032⟩,⟨Z1946,Z5515,Z1946,Z1946⟩,⟨Z2842,(R Z6044 u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z336 7),Z4083,Z7332,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5201 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 (R u35 Z2207 35) 43),(R Z5634 u117 117),(R u43 (R u35 Z2207 35) 43),(R u43 (R u35 Z2207 35) 43)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6318 u80 80),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z606,(R Z4352 u91 91),(R Z7688 u28 28),Z606⟩,⟨Z1557,(R (R Z5320 u90 90) u91 91),Z1557,Z1557⟩,⟨Z2429,(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),Z2429,Z2429⟩,⟨Z3373,(R Z6534 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z781 u12 12),Z4566,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1758,(R Z5429 u91 91),Z1758,Z1758⟩,⟨(R u35 Z2623 35),(R (R Z5860 u56 56) u120 120),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3579,Z6795,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3821,Z7029,(R u76 Z178 76)⟩,⟨Z1079,(R (R Z4976 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5541 u102 102) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6108,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4208,Z7489,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5232 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,(R Z5661 u102 102),Z2299,Z2299⟩,⟨(R u62 Z3191 62),Z6368,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z646,Z4402,(R Z7745 u28 28),Z646⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5360 u56 56) u90 90) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5771 u56 56) u120 120),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3424,Z6592,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),Z4643,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 Z1825 35),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2665 u99 99),Z5902,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3620,Z6820,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6857,(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4704,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1876,(R (R Z5484 u91 91) u117 117),Z1876,Z1876⟩,⟨(R (R Z2718 u84 84) u120 120),Z5980,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z287,Z3868,Z7170,Z287⟩,⟨Z1118,Z5016,Z1118,Z1118⟩,⟨Z2083,(R (R Z5583 u117 117) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6204,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z460,(R Z4275 u90 90),Z7569,Z460⟩,⟨Z1447,(R Z5276 u127 127),Z1447,Z1447⟩,⟨(R u62 Z2354 62),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3231,Z6430,Z3231,Z3231⟩⟩,⟨⟨(R Z699 u80 80),Z4474,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1659,(R Z5395 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z5824 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3500,Z6702,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z6892,Z35⟩,⟨(R u20 Z974 20),(R Z4730 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1926,(R (R Z5502 u91 91) u127 127),Z1926,Z1926⟩,⟨(R u62 Z2781 62),Z6018,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3915 u91 91),Z7267,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5047 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u44 44),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3029 57),Z6272,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4316 u91 91),Z7607,(R u76 Z575 76)⟩,⟨Z1497,(R Z5302 u127 127),Z1497,Z1497⟩,⟨Z2401,(R Z5732 u102 102),Z2401,Z2401⟩,⟨Z3326,(R Z6496 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),(R Z4523 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1723,Z1723⟩,⟨Z2598,(R (R Z5844 u56 56) u120 120),Z2598,Z2598⟩,⟨Z3547,Z6759,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R Z6949 u28 28),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z4955 u91 91) u102 102),Z1046,Z1046⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨Z2851,Z6052,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z340 7),Z4095,Z7365,(R u7 Z340 7)⟩,⟨(R u20 Z1187 20),(R Z5206 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 Z2280 108),(R Z5642 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3116 108),(R Z6332 u80 80),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z620,(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7696 u28 28),Z620⟩,⟨Z1564,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1564,Z1564⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3380,(R Z6550 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z811,(R Z4576 u117 117),Z811,Z811⟩,⟨Z1762,(R Z5433 u91 91),Z1762,Z1762⟩,⟨(R u35 Z2632 35),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3594,Z6801,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7055,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z4986,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5559,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6128,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4236,Z7496,(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R Z5243 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R Z5683 u117 117),Z2313,Z2313⟩,⟨(R u126 Z3198 126),Z6384,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z651,(R (R Z4411 u56 56) u120 120),(R Z7761 u28 28),Z651⟩,⟨Z1606,(R (R Z5366 u90 90) u102 102),Z1606,Z1606⟩,⟨Z2488,Z5777,Z2488,Z2488⟩,⟨Z3441,Z6618,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z856 65),(R Z4648 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R (R Z5457 u91 91) u102 102),Z1834,Z1834⟩,⟨(R u20 Z2670 20),Z5930,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3642,Z6830,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z6875,(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1888,(R Z5488 u91 91),Z1888,Z1888⟩,⟨Z2729,Z5988,Z2729,Z2729⟩⟩,⟨⟨(R Z296 u102 102),Z3876,(R Z7199 u80 80),(R Z296 u102 102)⟩,⟨Z1124,Z5029,Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R Z5587 u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6224,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,(R Z4291 u90 90),Z7583,Z473⟩,⟨Z1464,(R Z5288 u117 117),Z1464,Z1464⟩,⟨(R u62 Z2362 62),(R Z5711 u102 102),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3302 126),Z6444,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z703,Z4487,Z703,Z703⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨Z2566,(R (R Z5829 u56 56) u120 120),Z2566,Z2566⟩,⟨Z3512,Z6712,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,Z6898,(R u1 Z39 1)⟩,⟨(R u20 Z982 20),Z4929,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1930,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1930,Z1930⟩,⟨(R u126 Z2816 126),Z6026,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4060 u90 90),(R Z7298 u80 80),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5053 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2164 108),(R Z5613 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3033 57),Z6292,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4331 u91 91),Z7625,(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 Z1535 126),(R (R Z5309 u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2407 43),(R Z5736 u102 102),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3339,Z6514,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R Z4531 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z5419 u91 91),Z1732,Z1732⟩,⟨Z2607,(R (R Z5849 u117 117) u127 127),Z2607,Z2607⟩,⟨Z3564,Z6768,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z6977,(R u65 Z71 65)⟩,⟨Z1054,(R Z4961 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R (R Z5529 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6064 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4112 u56 56) u120 120),(R Z7418 u80 80),(R u7 Z344 7)⟩,⟨Z1210,(R Z5216 u91 91),Z1210,Z1210⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6348 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z628,(R (R Z4366 u91 91) u127 127),(R Z7733 u28 28),Z628⟩,⟨Z1574,(R Z5346 u90 90),Z1574,Z1574⟩,⟨Z2454,Z5763,Z2454,Z2454⟩,⟨Z3386,(R Z6560 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),(R Z4586 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u43 (R u35 Z1770 35) 43),(R Z5438 u91 91),(R u43 (R u35 Z1770 35) 43),(R u43 (R u35 Z1770 35) 43)⟩,⟨Z2644,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2644,Z2644⟩,⟨Z3610,(R Z6808 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,(R (R Z7072 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4991 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2045,(R Z5565 u127 127),Z2045,Z2045⟩,⟨(R u121 Z2949 121),Z6152,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4244 u56 56) u120 120),Z7503,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5258 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z5687,Z2320,Z2320⟩,⟨(R u126 Z3202 126),Z6398,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z656,(R Z4420 u127 127),Z7803,Z656⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5371 u90 90) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2507,Z2507⟩,⟨Z3447,Z6628,Z3447,Z3447⟩⟩,⟨⟨Z869,(R (R Z4663 u56 56) u120 120),Z869,Z869⟩,⟨Z1856,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1856,Z1856⟩,⟨Z2680,Z5954,Z2680,Z2680⟩,⟨Z3651,(R Z6839 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z6847 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z879 20),Z4676,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u108 Z1861 108),(R Z5467 u91 91),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2695,Z5968,Z2695,Z2695⟩⟩,⟨⟨Z263,Z3859,Z7102,Z263⟩,⟨Z1105,(R Z5005 u102 102),Z1105,Z1105⟩,⟨Z2061,(R (R Z5574 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2954 121),Z6180,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4263 u90 90),(R Z7522 u28 28),(R u65 Z430 65)⟩,⟨Z1352,(R (R Z5267 u102 102) u127 127),Z1352,Z1352⟩,⟨Z2342,Z5696,Z2342,Z2342⟩,⟨(R u126 Z3207 126),(R Z6409 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z676 u30 30),Z4450,Z7817,(R Z676 u30 30)⟩,⟨Z1650,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1650,Z1650⟩,⟨(R u57 Z2518 57),(R Z5788 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,Z6672,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z6885,(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4720 u117 117) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1908,(R Z5494 u91 91),Z1908,Z1908⟩,⟨Z2740,Z5996,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z309 7),Z3881,Z7222,(R u7 Z309 7)⟩,⟨Z1129,Z5036,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z5597 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7591 u28 28),Z493⟩,⟨Z1475,Z5293,Z1475,Z1475⟩,⟨Z2370,(R (R Z5716 u102 102) u127 127),Z2370,Z2370⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4502 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R Z5406 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R (R Z5835 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3524,Z6731,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z6919,(R u1 Z44 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z4937 u90 90) u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1940,Z5511,Z1940,Z1940⟩,⟨Z2838,Z6032,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),(R Z4079 u102 102),(R Z7322 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5197 u90 90) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2202 43),(R Z5628 u117 117),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6310 u28 28) u80 80),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4343 u91 91),(R Z7646 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨Z1553,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1553,Z1553⟩,⟨Z2417,(R (R Z5742 u102 102) u127 127),Z2417,Z2417⟩,⟨Z3355,Z6528,Z3355,Z3355⟩⟩,⟨⟨Z774,Z4558,Z774,Z774⟩,⟨Z1752,(R Z5426 u91 91),Z1752,Z1752⟩,⟨Z2613,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2613,Z2613⟩,⟨Z3572,(R Z6788 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3809,(R Z6999 u28 28),(R u20 Z157 20)⟩,⟨(R Z1075 u117 117),(R Z4968 u102 102),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5537 u102 102),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u57 Z2938 57),Z6092,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4120 u127 127),(R Z7463 u80 80),(R u71 Z367 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5222,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R Z2289 u107 107) 108),(R Z5653 u102 102),(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6360,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z637,Z4390,(R Z7740 u28 28),Z637⟩,⟨Z1582,(R Z5353 u90 90),Z1582,Z1582⟩,⟨(R (R Z2475 u44 44) u64 64),Z5768,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3415,Z6580,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R Z4636 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1821 35),(R (R Z5443 u91 91) u102 102),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2662 u99 99),(R Z5894 u80 80),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3616,Z6815,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z6853,(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4696 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u99 99),(R Z5481 u91 91),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2715 u84 84) u120 120),Z5976,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z3863,Z7147,Z269⟩,⟨Z1112,(R (R Z5011 u102 102) u127 127),Z1112,Z1112⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5580 u127 127),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2958 121),(R Z6194 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z446,(R (R Z4271 u90 90) u102 102),Z7544,Z446⟩,⟨(R Z1364 u28 28),(R Z5273 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,(R Z5703 u117 117),Z2347,Z2347⟩,⟨Z3228,Z6416,Z3228,Z3228⟩⟩,⟨⟨Z687,Z4464,Z7848,Z687⟩,⟨(R Z1656 u80 80),(R Z5391 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2535 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,Z6684,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z6889,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5499 u91 91) u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2772,Z6010,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),Z3885,(R Z7252 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5043 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5602 u102 102),Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R Z6256 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4310 u90 90) u127 127),(R Z7596 u28 28),(R (R Z514 u3 3) u12 12)⟩,⟨Z1490,(R Z5299 u117 117),Z1490,Z1490⟩,⟨(R u126 Z2386 126),(R (R (R Z5729 u56 56) u102 102) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,Z6488,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),(R Z4511 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1712,Z1712⟩,⟨Z2587,(R (R Z5840 u56 56) u120 120),Z2587,Z2587⟩,⟨Z3533,Z6755,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,Z6923,(R u65 Z64 65)⟩,⟨Z1038,(R Z4946 u90 90),Z1038,Z1038⟩,⟨Z1948,Z5516,Z1948,Z1948⟩,⟨Z2843,Z6046,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),Z4084,(R Z7333 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5202 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 (R u35 Z2209 35) 43),(R (R Z5635 u56 56) u120 120),(R u43 (R u35 Z2209 35) 43),(R u43 (R u35 Z2209 35) 43)⟩,⟨(R u108 Z3105 108),(R Z6320 u80 80),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z609,(R (R Z4354 u91 91) u117 117),(R Z7689 u28 28),Z609⟩,⟨Z1558,(R (R Z5321 u90 90) u91 91),Z1558,Z1558⟩,⟨Z2431,(R (R Z5748 u102 102) u117 117),Z2431,Z2431⟩,⟨Z3375,(R Z6536 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z782,Z4570,Z782,Z782⟩,⟨(R Z1759 u102 102),(R (R Z5430 u91 91) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u35 Z2625 35),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3589,(R Z6796 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3823,Z7037,(R u76 Z185 76)⟩,⟨Z1082,(R Z4978 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5547 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),(R Z6112 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4212 u102 102),Z7490,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5234 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,Z5665,Z2304,Z2304⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6370,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z647,Z4404,(R Z7746 u28 28),Z647⟩,⟨(R Z1603 u127 127),(R Z5361 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u108 Z2481 108),Z5772,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3425,Z6596,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z1828 35),(R (R Z5453 u91 91) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2666,Z5906,Z2666,Z2666⟩,⟨Z3632,Z6821,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z6858,(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4706 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1877,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1877,Z1877⟩,⟨Z2722,Z5982,Z2722,Z2722⟩⟩,⟨⟨Z290,Z3873,(R Z7173 u80 80),Z290⟩,⟨Z1119,(R Z5017 u117 117),Z1119,Z1119⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5584 u56 56) u120 120),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z2963 121),Z6212,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4276 u90 90),Z7572,(R Z461 u12 12)⟩,⟨Z1458,Z5285,Z1458,Z1458⟩,⟨(R u62 Z2356 62),(R Z5707 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3232 u64 64),Z6432,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z700 u80 80),Z4476,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5396 u90 90) u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u121 Z2548 121),(R (R Z5825 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,Z6704,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z6893,(R u1 Z36 1)⟩,⟨(R u20 Z976 20),(R Z4732 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1927,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z1927,Z1927⟩,⟨(R u62 Z2789 62),Z6020,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z325 71),Z3919,Z7285,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),(R (R Z5607 u102 102) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6276,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4322 u91 91),Z7609,(R u108 (R u76 Z576 76) 108)⟩,⟨Z1498,(R (R Z5304 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u43 Z2402 43),(R Z5733 u102 102),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3328,Z6500,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),(R Z4524 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1724,Z1724⟩,⟨Z2599,(R Z5846 u127 127),Z2599,Z2599⟩,⟨Z3550,Z6761,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R Z6961 u28 28),(R u65 Z68 65)⟩,⟨Z1047,(R Z4956 u91 91),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z5520 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6056,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4096,Z7383,(R u7 Z341 7)⟩,⟨(R u20 Z1193 20),(R (R Z5207 u90 90) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5643 u117 117),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u108 Z3117 108),(R Z6338 u80 80),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z621,(R (R (R Z4360 u56 56) u91 91) u120 120),Z7707,Z621⟩,⟨Z1566,(R Z5327 u90 90),Z1566,Z1566⟩,⟨(R Z2451 u127 127),(R (R Z5752 u102 102) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3382,(R Z6551 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4578 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),(R Z5435 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2635,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2635,Z2635⟩,⟨Z3595,Z6804,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7056,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1089,(R Z4987 u117 117),Z1089,Z1089⟩,⟨(R Z2024 u99 99),Z5561,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2946 57),Z6136,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4239 u117 117),Z7499,(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),(R (R Z5244 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2316,(R (R Z5684 u56 56) u120 120),Z2316,Z2316⟩,⟨(R u126 Z3199 126),Z6390,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z652,(R (R Z4412 u56 56) u120 120),(R Z7762 u28 28),Z652⟩,⟨Z1614,(R (R Z5367 u90 90) u102 102),Z1614,Z1614⟩,⟨(R u108 Z2491 108),(R Z5778 u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3443,Z6620,Z3443,Z3443⟩⟩,⟨⟨Z859,Z4654,Z859,Z859⟩,⟨Z1837,(R (R Z5458 u91 91) u102 102),Z1837,Z1837⟩,⟨Z2674,Z5934,Z2674,Z2674⟩,⟨Z3644,Z6831,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z6876,(R u65 Z24 65)⟩,⟨(R u20 Z926 20),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,(R (R Z5490 u91 91) u117 117),Z1893,Z1893⟩,⟨Z2731,(R Z5990 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u102 102),Z3877,Z7203,(R Z297 u102 102)⟩,⟨Z1125,Z5031,Z1125,Z1125⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5588,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6228,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4294 u90 90),Z7586,(R u76 Z477 76)⟩,⟨(R Z1469 u30 30),(R (R Z5289 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),(R Z5712 u102 102),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3303 126),Z6448,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4488,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u35 (R u1 Z1675 1) 35),(R Z5401 u90 90),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨Z2570,(R Z5831 u127 127),Z2570,Z2570⟩,⟨Z3517,Z6713,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z6899,(R u1 Z40 1)⟩,⟨(R u20 Z983 20),Z4931,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1931,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1931,Z1931⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),Z6028,(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4062 u91 91),Z7307,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2173 108),(R (R Z5614 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6296 u80 80),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4332 u91 91),Z7630,(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),(R (R Z5310 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2408 43),(R (R Z5737 u102 102) u127 127),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3341,Z6515,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4539 u102 102) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R (R Z5420 u91 91) u102 102),Z1734,Z1734⟩,⟨Z2608,(R (R Z5850 u56 56) u120 120),Z2608,Z2608⟩,⟨Z3566,Z6770,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R Z6982 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R (R Z4962 u91 91) u117 117),Z1070,Z1070⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5531 u127 127),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6068,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4114,(R Z7420 u80 80),(R u71 Z361 71)⟩,⟨Z1222,(R (R Z5218 u91 91) u117 117),Z1222,Z1222⟩,⟨(R u108 Z2285 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6350,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z629,Z4372,(R Z7735 u28 28),Z629⟩,⟨Z1577,(R Z5347 u90 90),Z1577,Z1577⟩,⟨Z2456,(R Z5764 u117 117),Z2456,Z2456⟩,⟨Z3388,(R Z6562 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z827 1),(R Z4587 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u43 (R u35 Z1773 35) 43),(R (R Z5439 u91 91) u117 117),(R u43 (R u35 Z1773 35) 43),(R u43 (R u35 Z1773 35) 43)⟩,⟨Z2646,Z5875,Z2646,Z2646⟩,⟨Z3611,Z6809,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R Z7073 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),Z4995,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2052,(R Z5568 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2950 121),Z6160,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R Z7512 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5262 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,(R (R Z5690 u56 56) u120 120),Z2332,Z2332⟩,⟨(R u126 Z3203 126),Z6400,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,Z4422,Z7806,Z657⟩,⟨Z1633,(R (R (R Z5372 u90 90) u102 102) u127 127),Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z5784 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,Z6656,Z3451,Z3451⟩⟩,⟨⟨Z873,(R (R Z4664 u56 56) u120 120),Z873,Z873⟩,⟨Z1857,(R (R Z5462 u91 91) u102 102),Z1857,Z1857⟩,⟨(R u20 Z2681 20),Z5956,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3656,(R Z6840 u28 28),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39106 ok39106)
